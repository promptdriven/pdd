//! Issue #3987 real-binary CLI integration tests:
//! Invokes the built `pdd` binary against a loopback stub HTTP runtime that unpacks uploaded
//! `source.tar` archives and enforces hosted `unchecked-criteria` admission.

use serde_json::{json, Value};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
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

fn create_echo_split_repo(root: &Path) {
    init_git(root);
    write_file(
        root,
        "prompts/echo.prompt.md",
        "# Echo label\n\nThe operation `echo` accepts an input object with a required string field `label`.\nReturn an object with a string field `label` equal to the input label.\nThe operation does not change the world.\n",
    );
    write_file(
        root,
        "user_stories/echo.md",
        "# Echo a label\n\nAs a caller, I want to receive the label I supplied.\n\n## Acceptance criteria\n\n1. When the label is red, return red as the label.\n2. When the label is blue, return blue as the label.\n",
    );
    write_file(
        root,
        "tests/echo.red.json",
        r#"{
  "entry_path": "prompts/echo.prompt.md",
  "initial_world": {},
  "steps": [{
    "id": "red",
    "op": "echo",
    "input": {"label": "red"},
    "checks": {"1": [["result", "/label", "=", "red"]]}
  }]
}
"#,
    );
    write_file(
        root,
        "tests/echo.blue.json",
        r#"{
  "entry_path": "prompts/echo.prompt.md",
  "initial_world": {},
  "steps": [{
    "id": "blue",
    "op": "echo",
    "input": {"label": "blue"},
    "checks": {"2": [["result", "/label", "=", "blue"]]}
  }]
}
"#,
    );
    commit_all(root);
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn unpack_tar(tar: &[u8]) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut offset = 0usize;
    let mut pending_pax: Option<String> = None;
    while offset + 512 <= tar.len() {
        let header = &tar[offset..offset + 512];
        if header.iter().all(|&b| b == 0) {
            break;
        }
        let name_end = header[..100].iter().position(|&b| b == 0).unwrap_or(100);
        let raw_name = String::from_utf8_lossy(&header[..name_end]).to_string();
        let size_str = String::from_utf8_lossy(&header[124..136]);
        let size = usize::from_str_radix(size_str.trim_matches(|c: char| c == '\0' || c == ' '), 8)
            .unwrap_or(0);
        let typeflag = header[156];
        offset += 512;
        if offset + size > tar.len() {
            break;
        }
        let data = tar[offset..offset + size].to_vec();
        let pad = (512 - (size % 512)) % 512;
        offset += size + pad;

        if typeflag == b'x' {
            let text = String::from_utf8_lossy(&data);
            for line in text.lines() {
                if let Some((_, rest)) = line.split_once(" path=") {
                    pending_pax = Some(rest.to_string());
                }
            }
            continue;
        }
        let name = pending_pax.take().unwrap_or(raw_name);
        out.insert(name, data);
    }
    out
}

fn parse_multipart_parts(content_type: &str, body: &[u8]) -> (Value, Option<Vec<u8>>) {
    if let Ok(v) = serde_json::from_slice::<Value>(body) {
        return (v, None);
    }
    let Some(boundary) = content_type
        .split(';')
        .find_map(|part| part.trim().strip_prefix("boundary="))
    else {
        return (Value::Null, None);
    };
    let boundary = boundary.trim_matches('"');
    let delim = format!("--{boundary}").into_bytes();
    let mut pos = 0usize;
    let mut req_json = Value::Null;
    let mut tar_bytes = None;

    while let Some(idx) = find_bytes(&body[pos..], &delim) {
        let start = pos + idx + delim.len();
        if body[start..].starts_with(b"--") {
            break;
        }
        let part_start = if body[start..].starts_with(b"\r\n") {
            start + 2
        } else {
            start
        };
        let Some(next_rel) = find_bytes(&body[part_start..], &delim) else {
            break;
        };
        let mut part_end = part_start + next_rel;
        if part_end >= 2 && &body[part_end - 2..part_end] == b"\r\n" {
            part_end -= 2;
        }
        let part = &body[part_start..part_end];
        if let Some(hdr_end) = find_bytes(part, b"\r\n\r\n") {
            let headers = String::from_utf8_lossy(&part[..hdr_end]);
            let payload = &part[hdr_end + 4..];
            if headers.contains("name=\"request\"") {
                req_json = serde_json::from_slice(payload).unwrap_or(Value::Null);
            } else if headers.contains("name=\"source\"") {
                tar_bytes = Some(payload.to_vec());
            }
        }
        pos = part_start + next_rel;
    }
    (req_json, tar_bytes)
}

fn read_http_request(stream: &mut TcpStream) -> Option<(String, String, String, Vec<u8>)> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    let header_end = loop {
        let n = stream.read(&mut chunk).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&chunk[..n]);
        if let Some(pos) = find_bytes(&buf, b"\r\n\r\n") {
            break pos + 4;
        }
    };
    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = head.split("\r\n");
    let req_line = lines.next()?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next()?.to_string();
    let target = parts.next()?.to_string();
    let mut content_len = 0usize;
    let mut content_type = String::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            } else if k.trim().eq_ignore_ascii_case("content-type") {
                content_type = v.trim().to_string();
            }
        }
    }
    let mut body = buf[header_end..].to_vec();
    while body.len() < content_len {
        let n = stream.read(&mut chunk).ok()?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&chunk[..n]);
    }
    body.truncate(content_len);
    Some((method, target, content_type, body))
}

fn validate_hosted_admission(doc: &Value) -> Result<Vec<(String, bool)>, String> {
    let criteria = doc
        .get("criteria")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing criteria".to_string())?;
    let mut exact = HashSet::new();
    for step in doc
        .get("steps")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        for chk in step
            .get("checks")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            if let (Some(cid), Some(op)) = (
                chk.get("criterion_id").and_then(Value::as_str),
                chk.get("op").and_then(Value::as_str),
            ) {
                if op != "exists" && op != "contains" {
                    exact.insert(cid.to_string());
                }
            }
        }
    }
    let exempt: HashSet<String> = doc
        .get("check_exemptions")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|item| {
            item.get("criterion_id")
                .and_then(Value::as_str)
                .map(String::from)
        })
        .collect();

    let mut out = Vec::new();
    for c in criteria {
        let cid = c.get("id").and_then(Value::as_str).unwrap_or("");
        if exact.contains(cid) {
            out.push((cid.to_string(), false));
        } else if exempt.contains(cid) {
            out.push((cid.to_string(), true));
        } else {
            return Err(format!("Criterion {cid} has no check and no exemption."));
        }
    }
    Ok(out)
}

#[derive(Clone)]
struct SeenReq {
    method: String,
    path: String,
    json: Value,
    tar_files: BTreeMap<String, String>,
}

fn start_stub_server() -> (String, Arc<Mutex<Vec<SeenReq>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_bg = Arc::clone(&seen);

    thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let seen = Arc::clone(&seen_bg);
            thread::spawn(move || {
                let Some((method, target, ct, body)) = read_http_request(&mut stream) else {
                    return;
                };
                let (req_json, tar_opt) = parse_multipart_parts(&ct, &body);
                let tar_files: BTreeMap<String, String> = tar_opt
                    .as_deref()
                    .map(unpack_tar)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|(k, v)| (k, String::from_utf8_lossy(&v).into_owned()))
                    .collect();
                seen.lock().unwrap().push(SeenReq {
                    method: method.clone(),
                    path: target.clone(),
                    json: req_json.clone(),
                    tar_files: tar_files.clone(),
                });
                let rid = req_json
                    .get("requestId")
                    .and_then(Value::as_str)
                    .unwrap_or("22222222-2222-4222-8222-222222222222")
                    .to_string();

                let (status, reply) = match (method.as_str(), target.as_str()) {
                    ("GET", "/v1/capacity") => (
                        "200 OK",
                        json!({
                            "ok": true,
                            "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                            "features": ["lint-tests"]
                        }),
                    ),
                    ("POST", "/v1/lint") => {
                        let tests: Vec<String> = req_json
                            .get("tests")
                            .and_then(Value::as_array)
                            .map(|a| {
                                a.iter()
                                    .filter_map(Value::as_str)
                                    .map(String::from)
                                    .collect()
                            })
                            .unwrap_or_default();
                        let mut refusal: Option<(String, String)> = None;
                        for tp in &tests {
                            if let Some(raw) = tar_files.get(tp) {
                                if let Ok(doc) = serde_json::from_str::<Value>(raw) {
                                    if let Err(msg) = validate_hosted_admission(&doc) {
                                        refusal = Some((tp.clone(), msg));
                                        break;
                                    }
                                }
                            }
                        }
                        if let Some((tp, msg)) = refusal {
                            (
                                "200 OK",
                                json!({
                                    "id": rid,
                                    "requestId": rid,
                                    "command": "lint",
                                    "state": "refused",
                                    "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                                    "result": {
                                        "problems_complete": true,
                                        "capabilities_complete": true,
                                        "refusals": [{
                                            "code": "unchecked-criteria",
                                            "file": tp,
                                            "message": msg
                                        }]
                                    },
                                    "usage": {"calls": 0, "accounting_complete": true}
                                }),
                            )
                        } else {
                            (
                                "200 OK",
                                json!({
                                    "id": rid,
                                    "requestId": rid,
                                    "command": "lint",
                                    "state": "passed",
                                    "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                                    "result": {
                                        "problems_complete": true,
                                        "capabilities_complete": true
                                    },
                                    "usage": {"calls": 0, "accounting_complete": true}
                                }),
                            )
                        }
                    }
                    ("POST", "/v1/check") => {
                        let scenario = req_json
                            .get("scenario")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let doc_opt = tar_files
                            .get(scenario)
                            .and_then(|s| serde_json::from_str::<Value>(s).ok());
                        match doc_opt
                            .as_ref()
                            .map(validate_hosted_admission)
                            .unwrap_or_else(|| Err("scenario missing from tar".to_string()))
                        {
                            Err(msg) => (
                                "200 OK",
                                json!({
                                    "id": rid,
                                    "requestId": rid,
                                    "command": "check",
                                    "state": "refused",
                                    "reason_code": "unchecked-criteria",
                                    "reason": msg,
                                    "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                                    "requested_model": "test-model",
                                    "result": {
                                        "refusals": [{"code": "unchecked-criteria", "message": msg}]
                                    },
                                    "usage": {"calls": 0, "accounting_complete": true}
                                }),
                            ),
                            Ok(summary) => {
                                let criterion_results: Vec<Value> = summary
                                    .iter()
                                    .map(|(cid, ex)| {
                                        json!({
                                            "criterion_id": cid,
                                            "status": if *ex { "exempt" } else { "passed" }
                                        })
                                    })
                                    .collect();
                                let checks: Vec<Value> = summary
                                    .iter()
                                    .filter(|(_, ex)| !*ex)
                                    .map(|(cid, _)| {
                                        json!({
                                            "criterion_id": cid,
                                            "step_id": "s1",
                                            "target": "result",
                                            "path": "/label",
                                            "op": "equals",
                                            "passed": true
                                        })
                                    })
                                    .collect();
                                (
                                    "200 OK",
                                    json!({
                                        "id": rid,
                                        "requestId": rid,
                                        "command": "check",
                                        "state": "passed",
                                        "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                                        "requested_model": "test-model",
                                        "result": {
                                            "passed": true,
                                            "checks": checks,
                                            "failed_checks": [],
                                            "report": {
                                                "criterion_results": criterion_results
                                            }
                                        },
                                        "usage": {"calls": 1, "accounting_complete": true}
                                    }),
                                )
                            }
                        }
                    }
                    _ => ("404 Not Found", json!({})),
                };

                let body_str = reply.to_string();
                let resp = format!(
                    "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body_str}",
                    body_str.len()
                );
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            });
        }
    });
    (origin, seen)
}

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
        "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_fake_token_3987; exit 0; fi\nif [ \"$1\" = api ]; then echo '{\"login\":\"octo\",\"id\":4242}'; exit 0; fi\nexit 0\n",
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

fn run_pdd(cwd: &Path, sb: &Sandbox, origin: &str, args: &[&str]) -> (i32, String, String) {
    let path = format!(
        "{}:{}",
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", &sb.home)
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", origin)
        .env("PATH", path)
        .env_remove("CI")
        .output()
        .expect("spawn pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn cached_pass_count(repo: &Path) -> usize {
    let dir = repo.join(".pdd/cache/test");
    fs::read_dir(dir)
        .map(|rd| {
            rd.filter_map(Result::ok)
                .filter(|e| {
                    let name = e.file_name();
                    let name_str = name.to_string_lossy();
                    name_str.ends_with(".json") && name_str != "last-failed.json"
                })
                .count()
        })
        .unwrap_or(0)
}

#[test]
fn cli_split_story_remote_lint_targeted_check_and_uncovered_criteria_e2e() {
    let repo_dir = tempdir().unwrap();
    create_echo_split_repo(repo_dir.path());
    let sb = sandbox();
    let (origin, seen) = start_stub_server();

    // 1. `pdd lint --remote --timeout 2 tests/echo.red.json tests/echo.blue.json` -> exit 0
    let (code, stdout, stderr) = run_pdd(
        repo_dir.path(),
        &sb,
        &origin,
        &[
            "lint",
            "--remote",
            "--timeout",
            "2",
            "tests/echo.red.json",
            "tests/echo.blue.json",
        ],
    );
    assert_eq!(
        code, 0,
        "complete split Story remote lint must exit 0\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stdout.contains("Lint: 2 of 2 tests pass. 0 AI calls."),
        "unexpected lint stdout: {stdout}"
    );
    {
        let calls = seen.lock().unwrap();
        let lint_req = calls
            .iter()
            .find(|c| c.method == "POST" && c.path == "/v1/lint")
            .expect("POST /v1/lint");
        let red: Value = serde_json::from_str(&lint_req.tar_files["tests/echo.red.json"]).unwrap();
        let blue: Value =
            serde_json::from_str(&lint_req.tar_files["tests/echo.blue.json"]).unwrap();
        assert_eq!(
            red["check_exemptions"][0]["reason"], "out-of-scope",
            "uploaded red scenario must include generated check_exemptions"
        );
        assert_eq!(
            blue["check_exemptions"][0]["reason"], "out-of-scope",
            "uploaded blue scenario must include generated check_exemptions"
        );
    }

    // 2. Targeted `pdd test tests/echo.red.json --fresh --max-calls 10 --timeout 2 --json` -> exit 0
    seen.lock().unwrap().clear();
    let (code, stdout, stderr) = run_pdd(
        repo_dir.path(),
        &sb,
        &origin,
        &[
            "test",
            "tests/echo.red.json",
            "--fresh",
            "--max-calls",
            "10",
            "--timeout",
            "2",
            "--json",
        ],
    );
    assert_eq!(
        code, 0,
        "targeted single-file split Story check must exit 0\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stderr.contains("full-Story pass cache not updated"),
        "expected targeted slice cache note in stderr: {stderr}"
    );
    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON stdout");
    assert_eq!(parsed["exit_code"], 0);
    assert_eq!(parsed["rows"].as_array().unwrap().len(), 1);
    assert_eq!(parsed["rows"][0]["test"], "tests/echo.red.json");
    assert_eq!(parsed["rows"][0]["state"], "passed");
    assert_eq!(
        cached_pass_count(repo_dir.path()),
        0,
        "targeted slice must not write full-Story pass cache"
    );
    {
        let calls = seen.lock().unwrap();
        let check_targets: Vec<&str> = calls
            .iter()
            .filter(|c| c.method == "POST" && c.path == "/v1/check")
            .filter_map(|c| c.json["scenario"].as_str())
            .collect();
        assert_eq!(check_targets, vec!["tests/echo.red.json"]);
    }

    // 3. Complete Story `pdd test tests/echo.red.json tests/echo.blue.json` -> exit 0 and populates cache.
    seen.lock().unwrap().clear();
    let (code, stdout, stderr) = run_pdd(
        repo_dir.path(),
        &sb,
        &origin,
        &[
            "test",
            "tests/echo.red.json",
            "tests/echo.blue.json",
            "--max-calls",
            "10",
            "--timeout",
            "2",
        ],
    );
    assert_eq!(
        code, 0,
        "complete split Story check must exit 0\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert_eq!(
        cached_pass_count(repo_dir.path()),
        2,
        "complete split Story check must populate full-Story pass cache"
    );

    // 4. Add a genuinely uncovered 3rd criterion -> remote lint and targeted test must fail (exit 5).
    write_file(
        repo_dir.path(),
        "user_stories/echo.md",
        "# Echo a label\n\nAs a caller, I want to receive the label I supplied.\n\n## Acceptance criteria\n\n1. When the label is red, return red as the label.\n2. When the label is blue, return blue as the label.\n3. When the label is green, return green as the label.\n",
    );
    let (code, stdout, stderr) = run_pdd(
        repo_dir.path(),
        &sb,
        &origin,
        &[
            "lint",
            "--remote",
            "--timeout",
            "2",
            "tests/echo.red.json",
            "tests/echo.blue.json",
        ],
    );
    assert_eq!(
        code, 5,
        "genuinely uncovered criterion must fail remote lint with exit 5\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stdout.contains("criteria not checked. The Story is not a full pass."),
        "expected criteria-not-checked summary in stdout: {stdout}"
    );

    let (code, stdout, stderr) = run_pdd(
        repo_dir.path(),
        &sb,
        &origin,
        &[
            "test",
            "tests/echo.red.json",
            "--fresh",
            "--max-calls",
            "10",
            "--timeout",
            "2",
        ],
    );
    assert_eq!(
        code, 5,
        "genuinely uncovered criterion must prevent targeted slice pass\nstdout: {stdout}\nstderr: {stderr}"
    );
}

#[test]
fn cli_refuses_user_authored_check_exemptions_before_network() {
    let repo_dir = tempdir().unwrap();
    init_git(repo_dir.path());
    write_file(
        repo_dir.path(),
        "prompts/echo.prompt.md",
        "# Echo\nReturn the label.\n",
    );
    write_file(
        repo_dir.path(),
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n\n1. Return red.\n2. Return blue.\n",
    );
    write_file(
        repo_dir.path(),
        "tests/echo.json",
        r#"{
  "entry_path": "prompts/echo.prompt.md",
  "initial_world": {},
  "check_exemptions": [{"criterion_id": "2", "reason": "manual"}],
  "steps": [{"id": "red", "op": "echo", "input": {"label": "red"}, "checks": {"1": [["result", "/label", "=", "red"]]}}]
}
"#,
    );
    commit_all(repo_dir.path());

    let sb = sandbox();
    let (origin, seen) = start_stub_server();
    let (code, stdout, stderr) = run_pdd(
        repo_dir.path(),
        &sb,
        &origin,
        &["lint", "--remote", "--timeout", "2", "tests/echo.json"],
    );
    assert_eq!(
        code, 4,
        "user-authored check_exemptions must fail with exit 4\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stderr.contains("Remove criteria_scope and check_exemptions"),
        "expected pdd-partial-test diagnostic on stderr: {stderr}"
    );
    assert!(
        seen.lock().unwrap().is_empty(),
        "must refuse locally before making any network request"
    );
}

//! Real-binary CLI regression tests for split-Story `check_exemptions`,
//! Story-level reconciliation, targeted slice vs full-Story cache semantics,
//! and local user-authored exemption refusal (#3987).

use pdd_core::discovery::preflight::is_exact_check_obj;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;

const PDD_BIN: &str = env!("CARGO_BIN_EXE_pdd");

fn write_file(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, content).unwrap();
}

fn init_echo_split_repo(root: &Path, extra_criterion: Option<&str>) {
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["config", "user.email", "test@example.com"],
        &["config", "user.name", "Test"],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }
    write_file(
        root,
        "prompts/echo.prompt.md",
        "# Echo label\n\n`echo` accepts `{label}` and returns `{label}`.\n",
    );
    let mut story = String::from(
        "# Echo a label\n\n## Acceptance criteria\n\n1. When the label is red, return red.\n2. When the label is blue, return blue.\n",
    );
    if let Some(c) = extra_criterion {
        story.push_str(&format!("3. {c}\n"));
    }
    write_file(root, "user_stories/echo.md", &story);
    write_file(
        root,
        "tests/echo.red.json",
        r#"{"entry_path":"prompts/echo.prompt.md","initial_world":{},"steps":[{"id":"red","op":"echo","input":{"label":"red"},"checks":{"1":[["result","/label","=","red"]]}}]}"#,
    );
    write_file(
        root,
        "tests/echo.blue.json",
        r#"{"entry_path":"prompts/echo.prompt.md","initial_world":{},"steps":[{"id":"blue","op":"echo","input":{"label":"blue"},"checks":{"2":[["result","/label","=","blue"]]}}]}"#,
    );
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }
}

fn unpack_tar(tar: &[u8]) -> BTreeMap<String, Vec<u8>> {
    let mut files = BTreeMap::new();
    let mut off = 0usize;
    while off + 512 <= tar.len() {
        let hdr = &tar[off..off + 512];
        if hdr.iter().all(|&b| b == 0) {
            break;
        }
        let name = std::str::from_utf8(&hdr[..100])
            .unwrap_or("")
            .trim_end_matches('\0');
        let prefix = std::str::from_utf8(&hdr[345..500])
            .unwrap_or("")
            .trim_end_matches('\0');
        let full = if prefix.is_empty() {
            name.to_string()
        } else {
            format!("{prefix}/{name}")
        };
        let size = usize::from_str_radix(
            std::str::from_utf8(&hdr[124..136])
                .unwrap_or("0")
                .trim_matches(|c| c == '\0' || c == ' '),
            8,
        )
        .unwrap_or(0);
        let start = off + 512;
        if hdr[156] == b'0' || hdr[156] == 0 {
            if let Some(data) = tar.get(start..start + size) {
                files.insert(full, data.to_vec());
            }
        }
        off = start + size.div_ceil(512) * 512;
    }
    files
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn parse_multipart(ct: &str, body: &[u8]) -> (Value, Option<Vec<u8>>) {
    let boundary = ct
        .split(';')
        .find_map(|p| p.trim().strip_prefix("boundary="))
        .unwrap_or("")
        .trim_matches('"');
    let delim = format!("--{boundary}").into_bytes();
    let (mut req, mut archive) = (Value::Null, None);
    let mut pos = 0usize;
    while let Some(rel) = find_bytes(&body[pos..], &delim) {
        pos += rel + delim.len();
        if body[pos..].starts_with(b"--") {
            break;
        }
        if body[pos..].starts_with(b"\r\n") {
            pos += 2;
        }
        let Some(hend) = find_bytes(&body[pos..], b"\r\n\r\n") else {
            break;
        };
        let hdr = String::from_utf8_lossy(&body[pos..pos + hend]).to_string();
        let dstart = pos + hend + 4;
        let next = find_bytes(&body[dstart..], &delim).unwrap_or(body.len() - dstart);
        let data = body[dstart..dstart + next]
            .strip_suffix(b"\r\n")
            .unwrap_or(&body[dstart..dstart + next]);
        if hdr.contains("name=\"request\"") {
            req = serde_json::from_slice(data).unwrap_or(Value::Null);
        } else if hdr.contains("name=\"source\"") {
            archive = Some(data.to_vec());
        }
        pos = dstart + next;
    }
    (req, archive)
}

fn read_http(stream: &mut TcpStream) -> Option<(String, String, String, String, Vec<u8>)> {
    let mut buf = Vec::new();
    let mut tmp = [0u8; 4096];
    let hend = loop {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(p) = find_bytes(&buf, b"\r\n\r\n") {
            break p;
        }
    };
    let head = String::from_utf8_lossy(&buf[..hend]).to_string();
    let mut lines = head.lines();
    let first: Vec<&str> = lines.next()?.split_whitespace().collect();
    let (method, path) = (first.first()?.to_string(), first.get(1)?.to_string());
    let (mut ct, mut req_hdr, mut clen) = (String::new(), String::new(), 0usize);
    for l in lines {
        if let Some((k, v)) = l.split_once(':') {
            if k.eq_ignore_ascii_case("content-type") {
                ct = v.trim().to_string();
            } else if k.eq_ignore_ascii_case("x-request-id") {
                req_hdr = v.trim().to_string();
            } else if k.eq_ignore_ascii_case("content-length") {
                clen = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = buf[hend + 4..].to_vec();
    while body.len() < clen {
        let n = stream.read(&mut tmp).ok()?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&tmp[..n]);
    }
    body.truncate(clen);
    Some((method, path, ct, req_hdr, body))
}

fn validate_admission(doc: &Value) -> Result<Vec<(String, bool)>, String> {
    let criteria = doc
        .get("criteria")
        .and_then(Value::as_array)
        .ok_or("missing criteria")?;
    let mut exact = std::collections::HashSet::new();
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
            if let Some(obj) = chk.as_object() {
                if is_exact_check_obj(obj) {
                    if let Some(cid) = obj.get("criterion_id").and_then(Value::as_str) {
                        exact.insert(cid.to_string());
                    }
                }
            }
        }
    }
    let exempted: std::collections::HashSet<&str> = doc
        .get("check_exemptions")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|e| e.get("criterion_id").and_then(Value::as_str))
        .collect();
    let mut out = Vec::new();
    for c in criteria {
        let id = c.get("id").and_then(Value::as_str).unwrap_or("");
        let has_exact = exact.contains(id);
        if !has_exact && !exempted.contains(id) {
            return Err(format!("Criterion {id} has no check and no exemption."));
        }
        out.push((id.to_string(), has_exact));
    }
    Ok(out)
}

#[derive(Debug, Clone)]
struct RecordedRequest {
    method: String,
    path: String,
    scenario: Option<String>,
    archive_test_paths: Vec<String>,
}

fn start_stub_server(fail_test: Option<&str>) -> (String, Arc<Mutex<Vec<RecordedRequest>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_bg = Arc::clone(&seen);
    let fail_target = fail_test.map(String::from);

    thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let mut s = stream;
            let Some((method, path, ct, req_hdr, body)) = read_http(&mut s) else {
                continue;
            };
            let send = |s: &mut TcpStream, status: &str, v: &Value| {
                let bytes = serde_json::to_vec(v).unwrap();
                let resp = format!(
                    "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    bytes.len()
                );
                let _ = s.write_all(resp.as_bytes());
                let _ = s.write_all(&bytes);
            };
            if method == "GET" && (path == "/v1/version" || path == "/v1/capacity") {
                seen_bg.lock().unwrap().push(RecordedRequest {
                    method: method.clone(),
                    path: path.clone(),
                    scenario: None,
                    archive_test_paths: Vec::new(),
                });
                send(
                    &mut s,
                    "200 OK",
                    &json!({ "ok": true, "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", "capabilities": {}, "features": ["lint-tests"] }),
                );
                continue;
            }
            if method == "POST" && path == "/v1/lint" {
                let (req, arch) = parse_multipart(&ct, &body);
                let files = arch.map(|a| unpack_tar(&a)).unwrap_or_default();
                let mut archive_test_paths: Vec<String> = files
                    .keys()
                    .filter(|p| p.starts_with("tests/") && p.ends_with(".json"))
                    .cloned()
                    .collect();
                archive_test_paths.sort();
                seen_bg.lock().unwrap().push(RecordedRequest {
                    method: method.clone(),
                    path: path.clone(),
                    scenario: None,
                    archive_test_paths,
                });
                let mut targets: Vec<String> = req
                    .get("tests")
                    .and_then(Value::as_array)
                    .map(|a| {
                        a.iter()
                            .filter_map(Value::as_str)
                            .map(String::from)
                            .collect()
                    })
                    .unwrap_or_default();
                if targets.is_empty() {
                    targets = files
                        .keys()
                        .filter(|p| p.starts_with("tests/") && p.ends_with(".json"))
                        .cloned()
                        .collect();
                }
                let mut problems = Vec::new();
                if targets.is_empty() {
                    problems.push(json!({ "code": "missing-test", "severity": "error", "path": "", "message": "No tests in archive." }));
                }
                for t in &targets {
                    match files.get(t).and_then(|b| serde_json::from_slice::<Value>(b).ok()) {
                        Some(doc) => {
                            if let Err(msg) = validate_admission(&doc) {
                                problems.push(json!({ "code": "unchecked-criteria", "severity": "error", "path": t, "message": msg }));
                            }
                        }
                        None => problems.push(json!({ "code": "missing-test", "severity": "error", "path": t, "message": "Missing test in archive." })),
                    }
                }
                let rid = req
                    .get("requestId")
                    .or_else(|| req.get("request_id"))
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .or((!req_hdr.is_empty()).then_some(req_hdr.as_str()))
                    .unwrap_or("lint-req-1");
                let payload = if problems.is_empty() {
                    json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "lint",
                        "state": "passed",
                        "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                        "result": { "problems_complete": true, "capabilities_complete": true, "problems": [] },
                        "usage": { "calls": 0, "accounting_complete": true }
                    })
                } else {
                    json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "lint",
                        "state": "refused",
                        "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                        "reason": { "code": "unchecked-criteria", "message": "Scenario has unchecked criteria without check_exemptions." },
                        "result": { "problems_complete": true, "capabilities_complete": true, "problems": problems },
                        "usage": { "calls": 0, "accounting_complete": true }
                    })
                };
                send(&mut s, "200 OK", &payload);
                continue;
            }
            if method == "POST" && path == "/v1/check" {
                let (req, arch) = parse_multipart(&ct, &body);
                let files = arch.map(|a| unpack_tar(&a)).unwrap_or_default();
                let t = req
                    .get("scenario")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                let mut archive_test_paths: Vec<String> = files
                    .keys()
                    .filter(|p| p.starts_with("tests/") && p.ends_with(".json"))
                    .cloned()
                    .collect();
                archive_test_paths.sort();
                seen_bg.lock().unwrap().push(RecordedRequest {
                    method: method.clone(),
                    path: path.clone(),
                    scenario: (!t.is_empty()).then_some(t.clone()),
                    archive_test_paths,
                });
                let req_id = req
                    .get("requestId")
                    .or_else(|| req.get("request_id"))
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .or((!req_hdr.is_empty()).then_some(req_hdr.as_str()))
                    .unwrap_or("req-1")
                    .to_string();
                let outcome = match files
                    .get(&t)
                    .and_then(|b| serde_json::from_slice::<Value>(b).ok())
                {
                    Some(doc) => match validate_admission(&doc) {
                        Ok(crit) => {
                            let is_fail = fail_target.as_deref() == Some(t.as_str());
                            let crits: Vec<Value> = crit
                                .iter()
                                .map(|(id, has_exact)| {
                                    let st = if !*has_exact {
                                        "exempt"
                                    } else if is_fail {
                                        "failed"
                                    } else {
                                        "passed"
                                    };
                                    json!({ "criterion_id": id, "status": st })
                                })
                                .collect();
                            let checks: Vec<Value> = crit
                                .iter()
                                .filter(|(_, ex)| *ex)
                                .map(|(id, _)| {
                                    json!({
                                        "criterion_id": id,
                                        "step_id": "s1",
                                        "target": "result",
                                        "path": "/label",
                                        "op": "equals",
                                        "passed": !is_fail
                                    })
                                })
                                .collect();
                            let fchecks: Vec<Value> = if is_fail { checks.clone() } else { vec![] };
                            json!({
                                "id": req_id,
                                "requestId": req_id,
                                "command": "check",
                                "state": if is_fail { "failed" } else { "passed" },
                                "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                                "requested_model": "gpt-5",
                                "usage": { "calls": 1, "accounting_complete": true },
                                "result": {
                                    "passed": !is_fail,
                                    "checks": checks,
                                    "failed_checks": fchecks,
                                    "report": { "criterion_results": crits }
                                }
                            })
                        }
                        Err(msg) => json!({
                            "id": req_id,
                            "requestId": req_id,
                            "command": "check",
                            "state": "refused",
                            "reason_code": "unchecked-criteria",
                            "reason": msg,
                            "engine_sha": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                            "requested_model": "gpt-5",
                            "result": { "refusals": [{ "code": "unchecked-criteria", "message": msg }] },
                            "usage": { "calls": 0, "accounting_complete": true }
                        }),
                    },
                    None => json!({
                        "id": req_id,
                        "requestId": req_id,
                        "command": "check",
                        "state": "refused",
                        "reason_code": "missing-test",
                        "reason": "Missing test in archive.",
                        "usage": { "calls": 0, "accounting_complete": true }
                    }),
                };
                send(&mut s, "200 OK", &outcome);
                continue;
            }
            seen_bg.lock().unwrap().push(RecordedRequest {
                method: method.clone(),
                path: path.clone(),
                scenario: None,
                archive_test_paths: Vec::new(),
            });
            send(
                &mut s,
                "404 Not Found",
                &json!({ "error": "unknown route" }),
            );
        }
    });
    (format!("http://{addr}"), seen)
}

struct Sandbox {
    _tmp: tempfile::TempDir,
    home: PathBuf,
    state: PathBuf,
    bin: PathBuf,
}

fn sandbox() -> Sandbox {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&bin).unwrap();
    let gh = bin.join("gh");
    fs::write(&gh, "#!/bin/sh\nif [ \"$1\" = \"auth\" ] && [ \"$2\" = \"token\" ]; then echo gho_stub; exit 0; fi\nexit 0\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    }
    Sandbox {
        _tmp: tmp,
        home,
        state,
        bin,
    }
}

fn run_pdd(cwd: &Path, sb: &Sandbox, origin: &str, args: &[&str]) -> (i32, String, String) {
    let path_env = format!(
        "{}:{}",
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(PDD_BIN)
        .args(args)
        .current_dir(cwd)
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .env("HOME", &sb.home)
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", origin)
        .env("PATH", path_env)
        .output()
        .expect("run pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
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
fn cli_split_story_remote_lint_targeted_check_cache_and_uncovered_summary_e2e() {
    let sb = sandbox();
    let repo = tempfile::tempdir().unwrap();
    init_echo_split_repo(repo.path(), None);
    let (origin, seen) = start_stub_server(None);

    // 1. Complete split Story `pdd lint --remote` exits 0.
    let (code, out, err) = run_pdd(
        repo.path(),
        &sb,
        &origin,
        &[
            "lint",
            "--remote",
            "tests/echo.red.json",
            "tests/echo.blue.json",
        ],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    assert!(out.contains("Lint: 2 of 2 tests pass."), "{out}");

    // 2. Targeted single-scenario `pdd test` dispatches 1 check, exits 0, does not write cache.
    seen.lock().unwrap().clear();
    let (code, out, err) = run_pdd(
        repo.path(),
        &sb,
        &origin,
        &["test", "tests/echo.red.json", "--fresh"],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    assert!(
        err.contains("Targeted scenario slice passed (tests/echo.red.json)"),
        "{err}"
    );
    let check_reqs: Vec<RecordedRequest> = seen
        .lock()
        .unwrap()
        .iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/check")
        .cloned()
        .collect();
    assert_eq!(
        check_reqs.len(),
        1,
        "expected 1 /v1/check request: {check_reqs:?}"
    );
    assert_eq!(
        check_reqs[0].scenario.as_deref(),
        Some("tests/echo.red.json"),
        "targeted check must request exact target scenario"
    );
    assert_eq!(
        check_reqs[0].archive_test_paths,
        vec!["tests/echo.red.json".to_string()],
        "targeted upload archive must include ONLY the targeted scenario, never unselected sibling"
    );
    assert_eq!(cached_pass_count(repo.path()), 0);

    // 3. Complete split Story `pdd test` exits 0, writes cache for both, and rerun hits cache.
    seen.lock().unwrap().clear();
    let (code, out, err) = run_pdd(
        repo.path(),
        &sb,
        &origin,
        &["test", "tests/echo.red.json", "tests/echo.blue.json"],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    assert_eq!(cached_pass_count(repo.path()), 2);
    seen.lock().unwrap().clear();
    let (code, out, err) = run_pdd(
        repo.path(),
        &sb,
        &origin,
        &["test", "tests/echo.red.json", "tests/echo.blue.json"],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    assert_eq!(
        seen.lock()
            .unwrap()
            .iter()
            .filter(|r| r.method == "POST" && r.path == "/v1/check")
            .count(),
        0,
        "cached rerun must send 0 checks"
    );

    // 4. Uncovered third criterion: exits 5 and counts missing criterion ONCE ("1 criterion not checked")
    //    while still listing per-file omissions!
    let repo_gap = tempfile::tempdir().unwrap();
    init_echo_split_repo(
        repo_gap.path(),
        Some("When the label is green, return green."),
    );
    let (code, out, err) = run_pdd(
        repo_gap.path(),
        &sb,
        &origin,
        &[
            "lint",
            "--remote",
            "tests/echo.red.json",
            "tests/echo.blue.json",
        ],
    );
    assert_eq!(code, 5, "stdout={out}\nstderr={err}");
    assert!(
        out.contains("1 criterion not checked."),
        "summary must count missing Story criterion once, not per sibling row: stdout={out}\nstderr={err}"
    );
    assert!(
        err.contains("tests/echo.red.json") && err.contains("tests/echo.blue.json"),
        "{err}"
    );

    // 5. Failed sibling exits 1 and writes zero pass-cache entries.
    let repo_fail = tempfile::tempdir().unwrap();
    init_echo_split_repo(repo_fail.path(), None);
    let (origin_fail, _) = start_stub_server(Some("tests/echo.blue.json"));
    let (code, out, err) = run_pdd(
        repo_fail.path(),
        &sb,
        &origin_fail,
        &["test", "tests/echo.red.json", "tests/echo.blue.json"],
    );
    assert_eq!(code, 1, "stdout={out}\nstderr={err}");
    assert_eq!(cached_pass_count(repo_fail.path()), 0);
}

#[test]
fn cli_refuses_user_authored_check_exemptions_before_network() {
    let sb = sandbox();
    let repo = tempfile::tempdir().unwrap();
    init_echo_split_repo(repo.path(), None);
    write_file(
        repo.path(),
        "tests/echo.red.json",
        &serde_json::to_string_pretty(&json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/echo.md",
            "criteria": [
                { "id": "ac-1", "text": "When the label is red, return red." },
                { "id": "ac-2", "text": "When the label is blue, return blue." }
            ],
            "check_exemptions": [{ "criterion_id": "ac-2", "reason": "out-of-scope" }],
            "initial_world": {},
            "steps": [{
                "step_id": "red",
                "entry_path": "prompts/echo.prompt.md",
                "operation": "echo",
                "input": { "label": "red" },
                "checks": [{ "criterion_id": "ac-1", "target": "result", "path": "/label", "op": "equals", "value": "red" }]
            }]
        }))
        .unwrap(),
    );
    let (origin, seen) = start_stub_server(None);
    let (code, out, err) = run_pdd(
        repo.path(),
        &sb,
        &origin,
        &["lint", "--remote", "tests/echo.red.json"],
    );
    assert_eq!(code, 4, "stdout={out}\nstderr={err}");
    let captured_reqs = seen.lock().unwrap().clone();
    assert!(
        captured_reqs.is_empty(),
        "must refuse locally before ANY network traffic (including /v1/version and /v1/capacity): {captured_reqs:?}"
    );
}

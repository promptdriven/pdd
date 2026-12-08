//! Issue #3987 regression tests:
//! - Capture-time criterion-plan normalization emits generated `check_exemptions` for split Story
//!   scenario files without marking committed files dirty.
//! - Hosted `/v1/lint` and `/v1/check` accept split sibling files when generated exemptions cover
//!   omitted criteria, while local Story-level reconciliation enforces full Story coverage.
//! - Targeted `pdd test tests/<slice>.json` dispatches only the requested file and promotes it
//!   without reading or polluting the full-Story pass cache.
//! - Genuinely uncovered criteria fail closed (exit 5 `criteria-not-checked`) on both full and
//!   targeted runs, and user-authored `check_exemptions`/`criteria_scope` are refused (exit 4).

use pdd_runtime::check::{run_check, CheckOptions};
use pdd_runtime::client::archive::{capture_source, CaptureSourceOptions};
use pdd_runtime::client::state::{load_batch, load_repo_state};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

fn git(dir: &Path, args: &[&str]) {
    let st = Command::new("git")
        .args(args)
        .current_dir(dir)
        .status()
        .expect("git");
    assert!(st.success(), "git {args:?}");
}

fn init_git(dir: &Path) {
    fs::create_dir_all(dir).unwrap();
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

fn create_echo_split_repo(root: &Path, extra_criterion: Option<&str>) {
    init_git(root);
    write_file(
        root,
        "prompts/echo.prompt.md",
        "# Echo label\n\nThe operation `echo` accepts an input object with a required string field `label`.\nReturn an object with a string field `label` equal to the input label.\nThe operation does not change the world.\n",
    );
    let mut story = String::from(
        "# Echo a label\n\nAs a caller, I want to receive the label I supplied.\n\n## Acceptance criteria\n\n1. When the label is red, return red as the label.\n2. When the label is blue, return blue as the label.\n",
    );
    if let Some(extra) = extra_criterion {
        story.push_str(&format!("3. {extra}\n"));
    }
    write_file(root, "user_stories/echo.md", &story);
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

fn make_env(state_dir: &Path, bin_dir: &Path, origin: &str) -> BTreeMap<String, String> {
    fs::create_dir_all(bin_dir).unwrap();
    let gh = bin_dir.join("gh");
    fs::write(
        &gh,
        "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_test_token_3987; exit 0; fi\nif [ \"$1\" = api ]; then echo '{\"login\":\"octo\",\"id\":123}'; exit 0; fi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();

    let mut env = BTreeMap::new();
    let orig_path = std::env::var("PATH").unwrap_or_default();
    env.insert(
        "PATH".to_string(),
        format!("{}:{orig_path}", bin_dir.display()),
    );
    env.insert("PDD_RUNTIME_URL".to_string(), origin.to_string());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    );
    env
}

/// Extract files from a POSIX ustar TAR archive (handling simple entries & PAX path headers).
fn unpack_tar(tar: &[u8]) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut offset = 0usize;
    let mut pending_pax_path: Option<String> = None;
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
                    pending_pax_path = Some(rest.to_string());
                }
            }
            continue;
        }
        let final_name = pending_pax_path.take().unwrap_or(raw_name);
        out.insert(final_name, data);
    }
    out
}

fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// Parse multipart/form-data parts into `(request_json, tar_bytes)`.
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

/// Hosted admission rule matching `prompt-runtime`: every criterion in `doc.criteria`
/// must either have an exact check in `doc.steps[*].checks` or an entry in `doc.check_exemptions`.
fn validate_hosted_scenario_admission(doc: &Value) -> Result<Vec<(String, bool)>, String> {
    let criteria = doc
        .get("criteria")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing criteria".to_string())?;
    let mut exact_checked = HashSet::new();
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
                    exact_checked.insert(cid.to_string());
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

    let mut summary = Vec::new();
    for c in criteria {
        let cid = c.get("id").and_then(Value::as_str).unwrap_or("");
        if exact_checked.contains(cid) {
            summary.push((cid.to_string(), false));
        } else if exempt.contains(cid) {
            summary.push((cid.to_string(), true));
        } else {
            return Err(format!("Criterion {cid} has no check and no exemption."));
        }
    }
    Ok(summary)
}

#[derive(Debug, Clone)]
struct RecordedCall {
    method: String,
    path: String,
    request: Value,
    tar_files: BTreeMap<String, String>,
}

fn start_strict_hosted_stub(
    fail_scenarios: HashSet<String>,
) -> (String, Arc<Mutex<Vec<RecordedCall>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let recorded = Arc::new(Mutex::new(Vec::new()));
    let rec_bg = Arc::clone(&recorded);
    let fail_set = Arc::new(fail_scenarios);

    thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let rec = Arc::clone(&rec_bg);
            let fail_set = Arc::clone(&fail_set);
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

                rec.lock().unwrap().push(RecordedCall {
                    method: method.clone(),
                    path: target.clone(),
                    request: req_json.clone(),
                    tar_files: tar_files.clone(),
                });

                let rid = req_json
                    .get("requestId")
                    .and_then(Value::as_str)
                    .unwrap_or("11111111-1111-4111-8111-111111111111")
                    .to_string();

                let (status, reply) = match (method.as_str(), target.as_str()) {
                    ("GET", "/v1/capacity") => (
                        "200 OK",
                        json!({
                            "ok": true,
                            "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                            "features": ["lint-tests"]
                        }),
                    ),
                    ("POST", "/v1/lint") => {
                        let tests: Vec<String> = req_json
                            .get("tests")
                            .and_then(Value::as_array)
                            .map(|arr| {
                                arr.iter()
                                    .filter_map(Value::as_str)
                                    .map(String::from)
                                    .collect()
                            })
                            .unwrap_or_else(|| {
                                tar_files
                                    .keys()
                                    .filter(|k| k.starts_with("tests/") && k.ends_with(".json"))
                                    .cloned()
                                    .collect()
                            });
                        let mut refusal_msg: Option<(String, String)> = None;
                        for tp in &tests {
                            if let Some(raw) = tar_files.get(tp) {
                                if let Ok(doc) = serde_json::from_str::<Value>(raw) {
                                    if let Err(msg) = validate_hosted_scenario_admission(&doc) {
                                        refusal_msg = Some((tp.clone(), msg));
                                        break;
                                    }
                                }
                            }
                        }
                        if let Some((tp, msg)) = refusal_msg {
                            (
                                "200 OK",
                                json!({
                                    "id": rid,
                                    "requestId": rid,
                                    "command": "lint",
                                    "state": "refused",
                                    "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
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
                                    "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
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
                            .map(validate_hosted_scenario_admission)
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
                                    "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                                    "requested_model": "test-model",
                                    "result": {
                                        "refusals": [{ "code": "unchecked-criteria", "message": msg }]
                                    },
                                    "usage": {"calls": 0, "accounting_complete": true}
                                }),
                            ),
                            Ok(summary) => {
                                let should_fail = fail_set.contains(scenario);
                                let criterion_results: Vec<Value> = summary
                                    .iter()
                                    .map(|(cid, is_exempt)| {
                                        let st = if *is_exempt {
                                            "exempt"
                                        } else if should_fail {
                                            "failed"
                                        } else {
                                            "passed"
                                        };
                                        json!({ "criterion_id": cid, "status": st })
                                    })
                                    .collect();
                                let checks: Vec<Value> = summary
                                    .iter()
                                    .filter(|(_, is_exempt)| !*is_exempt)
                                    .map(|(cid, _)| {
                                        json!({
                                            "criterion_id": cid,
                                            "step_id": "s1",
                                            "target": "result",
                                            "path": "/label",
                                            "op": "equals",
                                            "passed": !should_fail
                                        })
                                    })
                                    .collect();
                                let failed_checks: Vec<Value> = if should_fail {
                                    checks.clone()
                                } else {
                                    Vec::new()
                                };
                                let state = if should_fail { "failed" } else { "passed" };
                                (
                                    "200 OK",
                                    json!({
                                        "id": rid,
                                        "requestId": rid,
                                        "command": "check",
                                        "state": state,
                                        "engine_sha": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                                        "requested_model": "test-model",
                                        "result": {
                                            "passed": !should_fail,
                                            "checks": checks,
                                            "failed_checks": failed_checks,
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
    (origin, recorded)
}

#[test]
fn capture_source_generates_check_exemptions_for_split_story_without_dirtying_git() {
    let tmp = tempdir().unwrap();
    create_echo_split_repo(tmp.path(), None);

    let captured = capture_source(tmp.path(), &CaptureSourceOptions::default()).unwrap();
    assert!(
        !captured.source_dirty() && captured.dirty_files().is_empty(),
        "generated check_exemptions must not mark committed split scenarios dirty: {:?}",
        captured.dirty_files()
    );

    let tar_files = unpack_tar(captured.tar_bytes());
    let red_doc: Value = serde_json::from_slice(&tar_files["tests/echo.red.json"]).unwrap();
    let blue_doc: Value = serde_json::from_slice(&tar_files["tests/echo.blue.json"]).unwrap();

    let red_criteria = red_doc["criteria"].as_array().unwrap();
    assert_eq!(red_criteria.len(), 2);
    let ac1_id = red_criteria[0]["id"].as_str().unwrap();
    let ac2_id = red_criteria[1]["id"].as_str().unwrap();

    let red_ex = red_doc["check_exemptions"]
        .as_array()
        .expect("echo.red.json must carry generated check_exemptions for AC2");
    assert_eq!(red_ex.len(), 1);
    assert_eq!(red_ex[0]["criterion_id"], ac2_id);
    assert_eq!(red_ex[0]["reason"], "out-of-scope");
    assert_eq!(red_ex[0]["detail"], "no check is assigned");

    let blue_ex = blue_doc["check_exemptions"]
        .as_array()
        .expect("echo.blue.json must carry generated check_exemptions for AC1");
    assert_eq!(blue_ex.len(), 1);
    assert_eq!(blue_ex[0]["criterion_id"], ac1_id);
    assert_eq!(blue_ex[0]["reason"], "out-of-scope");
    assert_eq!(blue_ex[0]["detail"], "no check is assigned");

    // Criterion plans are also recorded for local Story-level reconciliation.
    assert_eq!(captured.criterion_plans()["tests/echo.red.json"].checked, 1);
    assert_eq!(
        captured.criterion_plans()["tests/echo.red.json"]
            .not_checked
            .len(),
        1
    );
    assert_eq!(
        captured.criterion_plans()["tests/echo.blue.json"].checked,
        1
    );
    assert_eq!(
        captured.criterion_plans()["tests/echo.blue.json"]
            .not_checked
            .len(),
        1
    );

    // Single-file complete Story must NOT emit check_exemptions.
    let single = tempdir().unwrap();
    init_git(single.path());
    write_file(
        single.path(),
        "prompts/echo.prompt.md",
        "# Echo\nReturn the label.\n",
    );
    write_file(
        single.path(),
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n\n1. Return red.\n",
    );
    write_file(
        single.path(),
        "tests/echo.json",
        r#"{
  "entry_path": "prompts/echo.prompt.md",
  "initial_world": {},
  "steps": [{"id": "red", "op": "echo", "input": {"label": "red"}, "checks": {"1": [["result", "/label", "=", "red"]]}}]
}
"#,
    );
    commit_all(single.path());
    let single_cap = capture_source(single.path(), &CaptureSourceOptions::default()).unwrap();
    let single_tar = unpack_tar(single_cap.tar_bytes());
    let single_doc: Value = serde_json::from_slice(&single_tar["tests/echo.json"]).unwrap();
    assert!(
        single_doc.get("check_exemptions").is_none(),
        "complete single-file Story must not add check_exemptions"
    );
}

#[test]
fn capture_source_refuses_user_authored_exemptions_and_skips_zero_exact_checks() {
    // 1. User-authored non-empty check_exemptions must be refused with exit 4 pdd-partial-test.
    let tmp = tempdir().unwrap();
    init_git(tmp.path());
    write_file(
        tmp.path(),
        "prompts/echo.prompt.md",
        "# Echo\nReturn the label.\n",
    );
    write_file(
        tmp.path(),
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n\n1. Return red.\n2. Return blue.\n",
    );
    write_file(
        tmp.path(),
        "tests/echo.json",
        r#"{
  "entry_path": "prompts/echo.prompt.md",
  "initial_world": {},
  "check_exemptions": [{"criterion_id": "2", "reason": "manual"}],
  "steps": [{"id": "red", "op": "echo", "input": {"label": "red"}, "checks": {"1": [["result", "/label", "=", "red"]]}}]
}
"#,
    );
    commit_all(tmp.path());

    let err = capture_source(tmp.path(), &CaptureSourceOptions::default())
        .expect_err("user-authored check_exemptions must be refused");
    assert_eq!(err.exit_code(), 4);
    assert_eq!(err.code(), "pdd-partial-test");

    // 2. Scenario with only an inexact `exists` check (0 exact checks) must NOT receive
    // generated check_exemptions so hosted/local validation still rejects it.
    let inexact = tempdir().unwrap();
    init_git(inexact.path());
    write_file(
        inexact.path(),
        "prompts/echo.prompt.md",
        "# Echo\nReturn the label.\n",
    );
    write_file(
        inexact.path(),
        "user_stories/echo.md",
        "# Echo\n\n## Acceptance criteria\n\n1. Return red.\n2. Return blue.\n",
    );
    write_file(
        inexact.path(),
        "tests/echo.json",
        r#"{
  "entry_path": "prompts/echo.prompt.md",
  "initial_world": {},
  "steps": [{"id": "red", "op": "echo", "input": {"label": "red"}, "checks": {"1": [["result", "/label", "exists"]]}}]
}
"#,
    );
    commit_all(inexact.path());
    let cap = capture_source(inexact.path(), &CaptureSourceOptions::default()).unwrap();
    let tar_files = unpack_tar(cap.tar_bytes());
    let doc: Value = serde_json::from_slice(&tar_files["tests/echo.json"]).unwrap();
    assert!(
        doc.get("check_exemptions").is_none(),
        "0-exact-check scenario must not receive generated check_exemptions"
    );
    assert_eq!(cap.criterion_plans()["tests/echo.json"].checked, 0);
}

#[test]
fn remote_lint_split_story_passes_when_complete_and_fails_when_uncovered() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let state = tmp.path().join("state");
    let bin = tmp.path().join("bin");
    create_echo_split_repo(&repo, None);

    let (origin, recorded) = start_strict_hosted_stub(HashSet::new());
    let env = make_env(&state, &bin, &origin);
    let lint_opts = CheckOptions {
        lint_only: true,
        remote: true,
        ..CheckOptions::default()
    };

    // 1. Complete split Story selection -> exit 0 (server accepted generated check_exemptions,
    //    local Story reconciliation confirmed AC1 + AC2 covered).
    let code_all = run_check(
        &repo,
        &[
            "tests/echo.red.json".to_string(),
            "tests/echo.blue.json".to_string(),
        ],
        &lint_opts,
        &env,
    );
    assert_eq!(code_all, 0, "complete split Story remote lint must pass");

    // Verify uploaded TAR actually carried generated check_exemptions on both files.
    let lint_calls: Vec<RecordedCall> = recorded
        .lock()
        .unwrap()
        .iter()
        .filter(|c| c.method == "POST" && c.path == "/v1/lint")
        .cloned()
        .collect();
    assert_eq!(lint_calls.len(), 1);
    let red_uploaded: Value =
        serde_json::from_str(&lint_calls[0].tar_files["tests/echo.red.json"]).unwrap();
    let blue_uploaded: Value =
        serde_json::from_str(&lint_calls[0].tar_files["tests/echo.blue.json"]).unwrap();
    assert!(red_uploaded["check_exemptions"].is_array());
    assert!(blue_uploaded["check_exemptions"].is_array());

    // 2. Single-file remote lint of a 2-file Story -> exit 5 (not a full Story pass).
    let code_one = run_check(
        &repo,
        &["tests/echo.red.json".to_string()],
        &lint_opts,
        &env,
    );
    assert_eq!(
        code_one, 5,
        "single-file remote lint of a split Story must not claim a full Story pass"
    );

    // 3. Add a 3rd genuinely uncovered criterion -> even full sibling selection must fail (exit 5).
    write_file(
        &repo,
        "user_stories/echo.md",
        "# Echo a label\n\nAs a caller, I want to receive the label I supplied.\n\n## Acceptance criteria\n\n1. When the label is red, return red as the label.\n2. When the label is blue, return blue as the label.\n3. When the label is green, return green as the label.\n",
    );
    let code_uncovered = run_check(
        &repo,
        &[
            "tests/echo.red.json".to_string(),
            "tests/echo.blue.json".to_string(),
        ],
        &lint_opts,
        &env,
    );
    assert_eq!(
        code_uncovered, 5,
        "genuinely uncovered AC3 must prevent a full Story remote lint pass"
    );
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
fn check_split_story_targeted_slice_full_pass_uncovered_and_cache_distinction() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let state = tmp.path().join("state");
    let bin = tmp.path().join("bin");
    create_echo_split_repo(&repo, None);

    let (origin, recorded) = start_strict_hosted_stub(HashSet::new());
    let env = make_env(&state, &bin, &origin);
    let check_opts = CheckOptions::default();

    // 1. Targeted single-file `pdd test tests/echo.red.json`:
    //    - dispatches ONLY tests/echo.red.json (not echo.blue.json)
    //    - passes with exit 0 as a targeted slice
    //    - does NOT write .pdd/cache/test/stories.json
    let code_targeted = run_check(
        &repo,
        &["tests/echo.red.json".to_string()],
        &check_opts,
        &env,
    );
    assert_eq!(
        code_targeted, 0,
        "targeted single-file check on split Story with sibling coverage must pass"
    );
    let check_calls_1: Vec<String> = recorded
        .lock()
        .unwrap()
        .iter()
        .filter(|c| c.method == "POST" && c.path == "/v1/check")
        .filter_map(|c| c.request["scenario"].as_str().map(String::from))
        .collect();
    assert_eq!(check_calls_1, vec!["tests/echo.red.json"]);

    let repo_state = load_repo_state(&state, &fs::canonicalize(&repo).unwrap());
    let batch1 = load_batch(&state, repo_state.last_batch.as_deref().unwrap()).unwrap();
    assert_eq!(batch1.rows.len(), 1);
    assert_eq!(batch1.rows[0].state, "passed");
    assert_eq!(batch1.rows[0].targeted_scenario, Some(true));
    assert!(
        batch1.rows[0]
            .sibling_covered_criteria
            .as_ref()
            .is_some_and(|v| v.len() == 1),
        "targeted slice row must record sibling_covered_criteria"
    );
    assert_eq!(
        cached_pass_count(&repo),
        0,
        "targeted single-file slice must NOT write full-Story pass cache"
    );

    // 2. Complete Story selection `pdd test tests/echo.red.json tests/echo.blue.json`:
    //    - dispatches BOTH files (no false cache hit from targeted slice)
    //    - reconciles full Story pass (targeted_scenario = None)
    //    - writes full-Story pass cache
    recorded.lock().unwrap().clear();
    let code_full = run_check(
        &repo,
        &[
            "tests/echo.red.json".to_string(),
            "tests/echo.blue.json".to_string(),
        ],
        &check_opts,
        &env,
    );
    assert_eq!(code_full, 0, "complete split Story check must pass");
    let mut check_calls_2: Vec<String> = recorded
        .lock()
        .unwrap()
        .iter()
        .filter(|c| c.method == "POST" && c.path == "/v1/check")
        .filter_map(|c| c.request["scenario"].as_str().map(String::from))
        .collect();
    check_calls_2.sort();
    assert_eq!(
        check_calls_2,
        vec!["tests/echo.blue.json", "tests/echo.red.json"]
    );
    let repo_state2 = load_repo_state(&state, &fs::canonicalize(&repo).unwrap());
    let batch2 = load_batch(&state, repo_state2.last_batch.as_deref().unwrap()).unwrap();
    assert_eq!(batch2.rows.len(), 2);
    assert!(batch2
        .rows
        .iter()
        .all(|r| r.state == "passed" && r.targeted_scenario.is_none()));
    assert_eq!(
        cached_pass_count(&repo),
        2,
        "complete split Story pass must write full-Story pass cache for both sibling files"
    );

    // 3. Re-running full Story hits pass cache (0 /v1/check dispatches).
    recorded.lock().unwrap().clear();
    let code_cached = run_check(
        &repo,
        &[
            "tests/echo.red.json".to_string(),
            "tests/echo.blue.json".to_string(),
        ],
        &check_opts,
        &env,
    );
    assert_eq!(code_cached, 0);
    let check_calls_3 = recorded
        .lock()
        .unwrap()
        .iter()
        .filter(|c| c.method == "POST" && c.path == "/v1/check")
        .count();
    assert_eq!(
        check_calls_3, 0,
        "second full Story run should reuse full-Story pass cache"
    );

    // 4. Targeted slice after full cache still dispatches the targeted file (never conflates
    //    targeted slice semantics with full-Story cache).
    recorded.lock().unwrap().clear();
    let code_targeted_again = run_check(
        &repo,
        &["tests/echo.red.json".to_string()],
        &check_opts,
        &env,
    );
    assert_eq!(code_targeted_again, 0);
    let check_calls_4: Vec<String> = recorded
        .lock()
        .unwrap()
        .iter()
        .filter(|c| c.method == "POST" && c.path == "/v1/check")
        .filter_map(|c| c.request["scenario"].as_str().map(String::from))
        .collect();
    assert_eq!(check_calls_4, vec!["tests/echo.red.json"]);

    // 5. Genuinely uncovered criterion 3 prevents BOTH targeted promotion and full Story pass.
    write_file(
        &repo,
        "user_stories/echo.md",
        "# Echo a label\n\nAs a caller, I want to receive the label I supplied.\n\n## Acceptance criteria\n\n1. When the label is red, return red as the label.\n2. When the label is blue, return blue as the label.\n3. When the label is green, return green as the label.\n",
    );
    let code_targeted_uncovered = run_check(
        &repo,
        &["tests/echo.red.json".to_string()],
        &check_opts,
        &env,
    );
    assert_eq!(
        code_targeted_uncovered, 5,
        "targeted slice must NOT pass when Story has a genuinely uncovered criterion"
    );
    let code_full_uncovered = run_check(
        &repo,
        &[
            "tests/echo.red.json".to_string(),
            "tests/echo.blue.json".to_string(),
        ],
        &check_opts,
        &env,
    );
    assert_eq!(
        code_full_uncovered, 5,
        "full Story must NOT pass when Story has a genuinely uncovered criterion"
    );
}

#[test]
fn check_split_story_failed_sibling_exits_1_and_does_not_cache_passing_sibling() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let state = tmp.path().join("state");
    let bin = tmp.path().join("bin");
    create_echo_split_repo(&repo, None);

    let mut failing = HashSet::new();
    failing.insert("tests/echo.blue.json".to_string());
    let (origin, _recorded) = start_strict_hosted_stub(failing);
    let env = make_env(&state, &bin, &origin);

    let code = run_check(&repo, &[], &CheckOptions::default(), &env);
    assert_eq!(code, 1, "failed sibling must fail the Story with exit 1");

    let repo_state = load_repo_state(&state, &fs::canonicalize(&repo).unwrap());
    let batch = load_batch(&state, repo_state.last_batch.as_deref().unwrap()).unwrap();
    let by_test: HashMap<&str, &str> = batch
        .rows
        .iter()
        .map(|r| (r.test.as_str(), r.state.as_str()))
        .collect();
    assert_eq!(by_test.get("tests/echo.red.json"), Some(&"passed"));
    assert_eq!(by_test.get("tests/echo.blue.json"), Some(&"failed"));
    assert_eq!(
        cached_pass_count(&repo),
        0,
        "passing sibling must not be cached as a full Story pass when its companion sibling failed"
    );
}

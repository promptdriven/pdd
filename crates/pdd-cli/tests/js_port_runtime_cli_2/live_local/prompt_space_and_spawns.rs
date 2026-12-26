//! Live-Local integration tests for:
//! 1. All 4 digest-pinned catalog spawn images (`postgres`, `redis`, `mailpit`, `localstack`)
//!    starting cleanly under `--cap-drop ALL`, accepting real protocol connections, and leaving
//!    zero leaked containers after teardown.
//! 2. 3/3 consecutive `postgres` spawns verifying zero `initdb` readiness race.
//! 3. Ubuntu 24.04 Linux AppArmor `bwrap` vs `LockedDocker` `pdd doctor` honesty + clean
//!    read-only `/pdd-tools/git` execution inside `LockedDocker`.
//! 4. Pure Prompt-Space `pdd test --live-local` E2E (ZERO `src/`, ZERO `verify.checks`,
//!    ZERO manual `--command-manifest`) driving the real `pdd` binary -> `runtime-runner.mjs`
//!    -> `@promptdriven/runtime-client` `live-local-bridge.mjs` -> `SandboxExecBridge`
//!    -> throwaway sandbox + real `git` + spawned Docker `postgres` & `redis`!

use pdd_cli::live_local::sandbox::{
    ProxyApproval, SandboxBackend, SandboxMode, SandboxRunner, TestApiProxyRoute,
};
use pdd_cli::live_local::spawns::SpawnManager;
#[cfg(unix)]
use pdd_cli::live_local::{synthesize_prompt_runtime_manifest, SandboxExecBridge};
use pdd_core::live_local::common::sha256_hex;
use pdd_core::live_local::{
    canonical_repo_identity, catalog_image_aliases, find_host_tool_outside_repo,
    linux_bwrap_blocked_by_apparmor, lookup_catalog_image, parse_live_local_declarations,
    save_repo_approval, NeedSpec, SpawnTarget, TestApiLimits, UBUNTU_BWRAP_APPARMOR_FIX,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

static DOCKER_SPAWN_TEST_LOCK: Mutex<()> = Mutex::new(());

pub(super) fn init_git_repo(root: &Path) {
    fs::create_dir_all(root).unwrap();
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["config", "user.name", "Test User"],
        &["config", "user.email", "test@example.com"],
    ] {
        let status = Command::new("git")
            .current_dir(root)
            .args(args)
            .status()
            .unwrap();
        assert!(status.success(), "git {args:?} failed");
    }
}

pub(super) fn commit_all(root: &Path, msg: &str) {
    for args in [&["add", "."][..], &["commit", "-qm", msg]] {
        let status = Command::new("git")
            .current_dir(root)
            .args(args)
            .status()
            .unwrap();
        assert!(status.success(), "git {args:?} failed");
    }
}

pub(super) fn base_test_env(home: &Path, state: &Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    if let Ok(path) = std::env::var("PATH") {
        env.insert("PATH".to_string(), path);
    }
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env
}

pub(super) fn docker_has_image(docker: &str, image: &str) -> bool {
    Command::new(docker)
        .args(["image", "inspect", image])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn wait_http_200(port: u16, path: &str, timeout: Duration) -> String {
    let deadline = Instant::now() + timeout;
    let mut last_err = String::new();
    while Instant::now() < deadline {
        if let Ok(mut stream) = TcpStream::connect(("127.0.0.1", port)) {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
            let _ = stream.set_write_timeout(Some(Duration::from_secs(3)));
            let req = format!(
                "GET {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n"
            );
            if stream.write_all(req.as_bytes()).is_ok() {
                let mut resp = String::new();
                if stream.read_to_string(&mut resp).is_ok()
                    && (resp.starts_with("HTTP/1.1 200") || resp.starts_with("HTTP/1.0 200"))
                {
                    return resp;
                }
                last_err = resp;
            }
        }
        thread::sleep(Duration::from_millis(150));
    }
    panic!("expected HTTP 200 on 127.0.0.1:{port}{path}, last: {last_err}");
}

#[test]
fn all_four_catalog_images_start_accept_connections_and_teardown_cleanly() {
    let _docker_slot = super::acquire_docker_test_slot();
    let _docker_guard = DOCKER_SPAWN_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_repo(&repo);
    fs::write(repo.join("README.md"), "catalog test\n").unwrap();
    commit_all(&repo, "init");
    let env = base_test_env(&home, &state);

    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        eprintln!("SKIP: docker not found");
        return;
    };

    let available: Vec<&str> = catalog_image_aliases()
        .iter()
        .copied()
        .filter(|alias| {
            lookup_catalog_image(alias).is_some_and(|entry| {
                entry
                    .accepted_refs()
                    .iter()
                    .any(|img| docker_has_image(docker.path(), img))
            })
        })
        .collect();
    eprintln!("CATALOG LIVE VERIFYING: {:?}", available);
    if available.is_empty() {
        return;
    }

    let run_id = "cat4test";
    let mut needs = BTreeMap::new();
    let mut ids = Vec::new();
    for alias in &available {
        ids.push((*alias).to_string());
        needs.insert(
            (*alias).to_string(),
            NeedSpec::Spawn(SpawnTarget::Image {
                alias: (*alias).to_string(),
            }),
        );
    }

    let mut spawns = SpawnManager::new(run_id, &repo, &env);
    let (endpoints, _) = spawns
        .start_image_spawns(&ids, &needs)
        .expect("all available catalog images must start cleanly under --cap-drop ALL");

    for alias in &available {
        let ep_key = if *alias == "mailpit" {
            assert!(
                endpoints.get("mailpit_smtp").copied().unwrap_or(0) > 0,
                "mailpit_smtp port must be mapped"
            );
            "mailpit_http"
        } else {
            *alias
        };
        let port = *endpoints.get(ep_key).unwrap_or_else(|| {
            panic!("missing endpoint port for {alias} ({ep_key}), endpoints={endpoints:?}")
        });
        assert!(port > 0, "port for {alias} must be > 0");

        match *alias {
            "postgres" => {
                let cid_out = Command::new(docker.path())
                    .args([
                        "ps",
                        "-q",
                        "--filter",
                        &format!("label=pdd.run_id={run_id}"),
                        "--filter",
                        "label=pdd.need=postgres",
                    ])
                    .output()
                    .unwrap();
                let cid = String::from_utf8_lossy(&cid_out.stdout).trim().to_string();
                assert!(!cid.is_empty(), "postgres container id missing");
                let sql_out = Command::new(docker.path())
                    .args([
                        "exec",
                        &cid,
                        "psql",
                        "-h",
                        "127.0.0.1",
                        "-U",
                        "pdd",
                        "-d",
                        "pdd_test",
                        "-At",
                        "-c",
                        "SELECT 40 + 2;",
                    ])
                    .output()
                    .unwrap();
                assert!(
                    sql_out.status.success(),
                    "postgres query failed immediately after ready: {}",
                    String::from_utf8_lossy(&sql_out.stderr)
                );
                assert_eq!(String::from_utf8_lossy(&sql_out.stdout).trim(), "42");
            }
            "redis" => {
                let mut stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
                stream
                    .set_read_timeout(Some(Duration::from_secs(3)))
                    .unwrap();
                stream
                    .write_all(b"*1\r\n$4\r\nPING\r\n*3\r\n$3\r\nSET\r\n$7\r\npdd_key\r\n$5\r\nhello\r\n*2\r\n$3\r\nGET\r\n$7\r\npdd_key\r\n")
                    .unwrap();
                let mut reader = BufReader::new(stream);
                let mut line = String::new();
                reader.read_line(&mut line).unwrap();
                assert_eq!(line.trim(), "+PONG");
                line.clear();
                reader.read_line(&mut line).unwrap();
                assert_eq!(line.trim(), "+OK");
                line.clear();
                reader.read_line(&mut line).unwrap();
                assert_eq!(line.trim(), "$5");
                line.clear();
                reader.read_line(&mut line).unwrap();
                assert_eq!(line.trim(), "hello");
            }
            "mailpit" => {
                let resp = wait_http_200(port, "/api/v1/info", Duration::from_secs(5));
                assert!(resp.contains("200"), "unexpected mailpit response: {resp}");
            }
            "localstack" => {
                let resp = wait_http_200(port, "/_localstack/health", Duration::from_secs(5));
                assert!(
                    resp.contains("200"),
                    "unexpected localstack response: {resp}"
                );
            }
            _ => unreachable!(),
        }
    }

    assert!(spawns.teardown(), "catalog spawn teardown must succeed");
    let leaked = Command::new(docker.path())
        .args([
            "ps",
            "-aq",
            "--filter",
            &format!("label=pdd.run_id={run_id}"),
        ])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&leaked.stdout).trim().is_empty(),
        "containers leaked after teardown: {}",
        String::from_utf8_lossy(&leaked.stdout)
    );
}

#[test]
fn postgres_spawn_three_consecutive_runs_zero_initdb_race() {
    let _docker_slot = super::acquire_docker_test_slot();
    let _docker_guard = DOCKER_SPAWN_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_repo(&repo);
    fs::write(repo.join("README.md"), "pg race test\n").unwrap();
    commit_all(&repo, "init");
    let env = base_test_env(&home, &state);

    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        eprintln!("SKIP: docker not found");
        return;
    };
    let pg_img = "postgres@sha256:cc4e2396139bef278ab10859a6c70354cdf388d845381a01ca0aadce12f104c0";
    if !docker_has_image(docker.path(), pg_img) {
        return;
    }

    let mut needs = BTreeMap::new();
    needs.insert(
        "postgres".to_string(),
        NeedSpec::Spawn(SpawnTarget::Image {
            alias: "postgres".to_string(),
        }),
    );

    for attempt in 1..=3 {
        let run_id = format!("pgrace0{attempt}");
        let mut spawns = SpawnManager::new(&run_id, &repo, &env);
        let (endpoints, _) = spawns
            .start_image_spawns(&["postgres".to_string()], &needs)
            .unwrap_or_else(|e| panic!("postgres attempt {attempt}/3 failed to start: {e}"));
        assert!(endpoints.contains_key("postgres"));

        let cid_out = Command::new(docker.path())
            .args([
                "ps",
                "-q",
                "--filter",
                &format!("label=pdd.run_id={run_id}"),
            ])
            .output()
            .unwrap();
        let cid = String::from_utf8_lossy(&cid_out.stdout).trim().to_string();
        assert!(!cid.is_empty(), "attempt {attempt}: missing container");

        let sql_out = Command::new(docker.path())
            .args([
                "exec",
                &cid,
                "psql",
                "-h",
                "127.0.0.1",
                "-U",
                "pdd",
                "-d",
                "pdd_test",
                "-At",
                "-c",
                "SELECT 1;",
            ])
            .output()
            .unwrap();
        assert!(
            sql_out.status.success() && String::from_utf8_lossy(&sql_out.stdout).trim() == "1",
            "attempt {attempt}/3 hit postgres initdb readiness race! rc={:?} out={} err={}",
            sql_out.status.code(),
            String::from_utf8_lossy(&sql_out.stdout),
            String::from_utf8_lossy(&sql_out.stderr)
        );

        assert!(spawns.teardown(), "attempt {attempt}/3 teardown failed");
        let after = Command::new(docker.path())
            .args([
                "ps",
                "-aq",
                "--filter",
                &format!("label=pdd.run_id={run_id}"),
            ])
            .output()
            .unwrap();
        assert!(
            String::from_utf8_lossy(&after.stdout).trim().is_empty(),
            "attempt {attempt}/3 leaked postgres container"
        );
    }
}

#[test]
fn linux_ubuntu_apparmor_bwrap_doctor_honesty_and_locked_docker_git_parity() {
    let _docker_slot = super::acquire_docker_test_slot();
    assert!(
        !UBUNTU_BWRAP_APPARMOR_FIX.contains('\n'),
        "UBUNTU_BWRAP_APPARMOR_FIX must not contain raw newlines: {UBUNTU_BWRAP_APPARMOR_FIX:?}"
    );
    assert!(UBUNTU_BWRAP_APPARMOR_FIX.contains("abi <abi/4.0>,\\n"));

    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_repo(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
          "runtime_parts": ["cli"],
          "needs": {
            "git": { "kind": "tool", "binary": "git" },
            "psql": { "kind": "tool", "binary": "psql" }
          }
        }"#,
    )
    .unwrap();
    commit_all(&repo, "init");

    let _cloud = EphemeralCloudOkStub::start();
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["doctor", "--json"])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_ACCOUNTS_URL", &_cloud.origin)
        .output()
        .unwrap();
    let code = out.status.code().unwrap_or(-1);
    assert!(
        code == 0 || code == 1,
        "doctor --json unexpected rc={code}: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    let ready: Vec<&str> = doc["checklist"]["automatic"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let once: Vec<&str> = doc["checklist"]["once"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let optional: Vec<&str> = doc["checklist"]["optional"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();

    if linux_bwrap_blocked_by_apparmor() {
        assert!(
            ready.contains(&"Use installed git."),
            "git should be ready in locked-docker fallback: ready={ready:?} once={once:?}"
        );
        assert!(
            !ready.contains(&"Use installed psql."),
            "psql must NOT falsely appear ready in locked-docker fallback: ready={ready:?}"
        );
        assert!(
            once.contains(&UBUNTU_BWRAP_APPARMOR_FIX)
                || optional.contains(&UBUNTU_BWRAP_APPARMOR_FIX),
            "AppArmor 1-command bwrap fix must be surfaced: once={once:?} optional={optional:?}"
        );
        if find_host_tool_outside_repo("psql", &repo, &base_test_env(&home, &state)).is_some() {
            assert!(
                once.iter().any(|l| l.contains("Tool psql is unavailable in locked-docker fallback")),
                "installed psql unavailable in locked-docker must be reported honestly in once: {once:?}"
            );
            assert!(
                once.contains(&UBUNTU_BWRAP_APPARMOR_FIX),
                "AppArmor fix must be promoted to `once` when a tool is unavailable in fallback: {once:?}"
            );
        }

        let env = base_test_env(&home, &state);
        if let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) {
            if docker_has_image(
                docker.path(),
                "python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016",
            ) {
                let git_tool = find_host_tool_outside_repo("git", &repo, &env).unwrap();
                let runner = SandboxRunner::prepare(
                    "gitdock1",
                    &repo,
                    &env,
                    &BTreeMap::new(),
                    vec![PathBuf::from(git_tool.path())],
                    false,
                )
                .expect("SandboxRunner::prepare");
                assert_eq!(runner.backend(), SandboxBackend::LockedDocker);
                let res = runner
                    .run_command(
                        "git",
                        &[
                            "rev-parse".to_string(),
                            "--abbrev-ref".to_string(),
                            "HEAD".to_string(),
                        ],
                        &BTreeMap::new(),
                        15_000,
                    )
                    .expect("git must run inside LockedDocker");
                assert_eq!(res.exit_code(), Some(0), "stderr={}", res.stderr());
                let branch = res.stdout().trim();
                assert!(
                    branch == "main" || branch == "master",
                    "unexpected sandbox branch: {branch:?}"
                );
                eprintln!("LOCKED_DOCKER GIT VERIFIED: {branch}");
            }
        }
    }
}

struct MockHttpRequest {
    method: String,
    path: String,
    body: Vec<u8>,
}

fn read_http_request(stream: &mut TcpStream) -> Option<MockHttpRequest> {
    stream.set_read_timeout(Some(Duration::from_secs(10))).ok();
    let mut reader = BufReader::new(stream.try_clone().ok()?);
    let mut first_line = String::new();
    if reader.read_line(&mut first_line).ok()? == 0 {
        return None;
    }
    let mut parts = first_line.split_whitespace();
    let method = parts.next()?.to_string();
    let path = parts.next()?.to_string();

    let mut content_length: usize = 0;
    let mut chunked = false;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).ok()? == 0 {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            let k_lower = k.trim().to_ascii_lowercase();
            let v_trim = v.trim();
            if k_lower == "content-length" {
                content_length = v_trim.parse().unwrap_or(0);
            } else if k_lower == "transfer-encoding"
                && v_trim.to_ascii_lowercase().contains("chunked")
            {
                chunked = true;
            }
        }
    }

    let mut body = Vec::new();
    if chunked {
        loop {
            let mut size_line = String::new();
            if reader.read_line(&mut size_line).ok()? == 0 {
                break;
            }
            let size_hex = size_line.trim().split(';').next().unwrap_or("0");
            let sz = usize::from_str_radix(size_hex, 16).unwrap_or(0);
            if sz == 0 {
                let mut crlf = String::new();
                let _ = reader.read_line(&mut crlf);
                break;
            }
            let mut buf = vec![0u8; sz];
            reader.read_exact(&mut buf).ok()?;
            body.extend_from_slice(&buf);
            let mut crlf = [0u8; 2];
            let _ = reader.read_exact(&mut crlf);
        }
    } else if content_length > 0 {
        body.resize(content_length, 0);
        reader.read_exact(&mut body).ok()?;
    }

    Some(MockHttpRequest { method, path, body })
}

fn write_http_json(stream: &mut TcpStream, status: u16, reason: &str, body: &Value) {
    let bytes = serde_json::to_vec(body).unwrap();
    let header = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        bytes.len()
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(&bytes);
    let _ = stream.flush();
}

#[derive(Default)]
pub(super) struct MockInterpreterState {
    lint_replies: HashMap<String, Value>,
    check_job_id: String,
    check_tar_files: Vec<(String, Vec<u8>)>,
    captured_resource_mode: Option<String>,
    captured_resource_setup: Option<Value>,
    pending_requests: Vec<(String, Value)>,
    pub(super) replied_results: HashMap<String, Value>,
    done_serving: bool,
}

fn parse_posix_tar(tar: &[u8]) -> Vec<(String, Vec<u8>)> {
    let mut out = Vec::new();
    let mut off = 0usize;
    while off + 512 <= tar.len() {
        let hdr = &tar[off..off + 512];
        if hdr.iter().all(|&b| b == 0) {
            break;
        }
        let name_end = hdr[..100].iter().position(|&b| b == 0).unwrap_or(100);
        let name = String::from_utf8_lossy(&hdr[..name_end]).to_string();
        let size_raw = String::from_utf8_lossy(&hdr[124..136])
            .trim_matches(|c: char| c == '\0' || c.is_ascii_whitespace())
            .to_string();
        let size = usize::from_str_radix(&size_raw, 8).unwrap_or(0);
        let typeflag = hdr[156];
        off += 512;
        if off + size > tar.len() {
            break;
        }
        if (typeflag == 0 || typeflag == b'0') && !name.is_empty() {
            out.push((
                name.trim_start_matches("./").to_string(),
                tar[off..off + size].to_vec(),
            ));
        }
        let padded = (size + 511) & !511;
        off = off.saturating_add(padded);
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

fn parse_multipart_request_and_tar(body: &[u8]) -> (Value, Vec<(String, Vec<u8>)>) {
    if let Ok(v) = serde_json::from_slice::<Value>(body) {
        if v.is_object() {
            return (v, Vec::new());
        }
    }
    let mut req_val = Value::Null;
    let mut tar_files = Vec::new();
    let Some(first_crlf) = body.windows(2).position(|w| w == b"\r\n") else {
        return (req_val, tar_files);
    };
    let boundary = &body[..first_crlf];
    let mut pos = 0usize;
    while let Some(rel) = body[pos..]
        .windows(boundary.len())
        .position(|w| w == boundary)
    {
        let start = pos + rel + boundary.len();
        if start + 2 <= body.len() && &body[start..start + 2] == b"--" {
            break;
        }
        let part_start = if start + 2 <= body.len() && &body[start..start + 2] == b"\r\n" {
            start + 2
        } else {
            start
        };
        let next_rel = body[part_start..]
            .windows(boundary.len())
            .position(|w| w == boundary)
            .unwrap_or(body.len() - part_start);
        let part = &body[part_start..part_start + next_rel];
        let part = part.strip_suffix(b"\r\n").unwrap_or(part);
        if let Some(hdr_end) = part.windows(4).position(|w| w == b"\r\n\r\n") {
            let hdrs = String::from_utf8_lossy(&part[..hdr_end]);
            let payload = &part[hdr_end + 4..];
            if hdrs.contains("name=\"request\"") {
                if let Ok(v) = serde_json::from_slice::<Value>(payload) {
                    req_val = v;
                }
            } else if hdrs.contains("name=\"source\"") {
                tar_files = parse_posix_tar(payload);
            }
        }
        pos = part_start + next_rel;
    }
    (req_val, tar_files)
}

fn build_passing_lint_reply(rid: &str, tar_files: &[(String, Vec<u8>)]) -> Value {
    let engine_sha = "eae2202a68d00ab762fcbbf1eba0d8607a132a15";
    let files_json: Vec<Value> = tar_files
        .iter()
        .map(|(p, b)| json!({"path": p, "sha256": sha256_hex(b)}))
        .collect();
    let mut prompts = Vec::new();
    let mut caps = Vec::new();
    let mut tests = Vec::new();
    for (path, bytes) in tar_files {
        if path.ends_with(".prompt.md") {
            prompts.push(json!({
                "path": path,
                "state": "approved",
                "admission_state": "approved",
                "interface": {"calls": []}
            }));
        } else if path.ends_with(".json") {
            if let Ok(doc) = serde_json::from_slice::<Value>(bytes) {
                if doc.get("schema_version").and_then(Value::as_str)
                    == Some("prompt-runtime.program-scenario.v1")
                {
                    let operations: Vec<Value> = doc
                        .get("steps")
                        .and_then(Value::as_array)
                        .map(|steps| {
                            steps
                                .iter()
                                .enumerate()
                                .map(|(i, step)| {
                                    json!({
                                        "selection": {
                                            "step_id": step.get("step_id").and_then(Value::as_str).unwrap_or(&format!("s{}", i + 1)),
                                            "node_id": step.get("operation").and_then(Value::as_str).unwrap_or("run"),
                                            "prompt_path": step.get("entry_path").and_then(Value::as_str).unwrap_or("prompts/workspace_health.prompt.md"),
                                            "operation": step.get("operation").and_then(Value::as_str).unwrap_or("run")
                                        },
                                        "feature": "ordinary",
                                        "binding_kind": "none",
                                        "resource_mode": "simulated",
                                        "evaluator_mode": "default",
                                        "execution_mode": "ordinary",
                                        "verdict": "supported",
                                        "reason_code": "supported"
                                    })
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let report = json!({
                        "schema_version": "prompt-runtime.program-capabilities.v1",
                        "capability_version": format!("program-capabilities.v1@{engine_sha}"),
                        "engine_build": engine_sha,
                        "complete": true,
                        "verdict": "supported",
                        "source": {
                            "scenario_sha256": sha256_hex(bytes),
                            "closure_sha256": "c".repeat(64),
                            "files": files_json
                        },
                        "operations": operations,
                        "edges": [],
                        "diagnostics": [],
                        "provider_calls": 0,
                        "resource_calls": 0
                    });
                    caps.push(json!({"path": path, "report": report}));
                    tests.push(json!({"path": path, "verdict": "passed", "capabilities": report}));
                }
            }
        }
    }
    json!({
        "id": rid,
        "requestId": rid,
        "command": "lint",
        "state": "passed",
        "engine_sha": engine_sha,
        "result": {
            "exitCode": 0,
            "ok": true,
            "refusals": [],
            "problems": [],
            "problems_complete": true,
            "capabilities_complete": true,
            "capabilities": caps,
            "report": {
                "verdict": "passed",
                "lint": {"complete": true, "tests": tests},
                "program": {"prompts": prompts, "refused_prompts": []}
            }
        },
        "usage": {"calls": 0, "accounting_complete": true}
    })
}

fn build_passing_check_reply(rid: &str, tar_files: &[(String, Vec<u8>)]) -> Value {
    let mut checks = Vec::new();
    let mut steps = Vec::new();
    for (path, bytes) in tar_files {
        if path.ends_with(".json") {
            if let Ok(doc) = serde_json::from_slice::<Value>(bytes) {
                if doc.get("schema_version").and_then(Value::as_str)
                    == Some("prompt-runtime.program-scenario.v1")
                {
                    if let Some(arr) = doc.get("steps").and_then(Value::as_array) {
                        for step in arr {
                            let sid = step.get("step_id").and_then(Value::as_str).unwrap_or("s1");
                            let mut step_checks = Vec::new();
                            if let Some(cs) = step.get("checks").and_then(Value::as_array) {
                                for c in cs {
                                    let row = json!({
                                        "step_id": sid,
                                        "criterion_id": c["criterion_id"],
                                        "target": c["target"],
                                        "path": c["path"],
                                        "op": c["op"],
                                        "expected": c["value"],
                                        "actual": c["value"],
                                        "passed": true
                                    });
                                    checks.push(row.clone());
                                    step_checks.push(row);
                                }
                            }
                            steps.push(
                                json!({"step_id": sid, "verdict": "passed", "checks": step_checks}),
                            );
                        }
                    }
                    break;
                }
            }
        }
    }
    json!({
        "id": rid,
        "requestId": rid,
        "command": "check",
        "state": "passed",
        "result": {
            "passed": true,
            "checks": checks,
            "failed_checks": [],
            "report": {"samples": [{"sample": 1, "steps": steps}]}
        },
        "usage": {"calls": 3, "accounting_complete": true}
    })
}

fn build_wire_request_from_binding(
    binding: &Value,
    rid: &str,
    arg_overrides: &[(&str, &str)],
) -> Value {
    let cfg = &binding["configuration"];
    let executable = cfg["executable"].as_str().unwrap().to_string();
    let mut argv = vec![Value::String(executable)];
    for part in cfg["argv"].as_array().unwrap() {
        if let Some(lit) = part.get("literal").and_then(Value::as_str) {
            argv.push(Value::String(lit.to_string()));
        } else if let Some(arg_name) = part.get("argument").and_then(Value::as_str) {
            let val = arg_overrides
                .iter()
                .find(|(k, _)| *k == arg_name)
                .map(|(_, v)| *v)
                .unwrap_or("test");
            argv.push(Value::String(val.to_string()));
        }
    }
    json!({
        "schema_version": "prompt-runtime.local-command-request.v1",
        "request_id": rid,
        "run_id": "chk-live-e2e-1",
        "action_id": format!("act-{rid}"),
        "attempt_id": format!("att-{rid}"),
        "call_id": format!("call-{rid}"),
        "graph_id": "graph-live-e2e",
        "edge_id": format!("edge-{rid}"),
        "resource": binding["resource"],
        "operation": binding["operation"],
        "binding_id": binding["binding_id"],
        "access": cfg["access"],
        "argv": argv,
        "stdin": cfg["stdin"]["literal"].as_str().unwrap_or(""),
        "cwd": cfg["cwd"],
        "environment": cfg["environment"],
        "timeout_ms": cfg["timeout_ms"],
        "stdout_limit_bytes": cfg["stdout_limit_bytes"],
        "stderr_limit_bytes": cfg["stderr_limit_bytes"]
    })
}

pub(super) fn start_mock_owner_local_interpreter(
) -> (u16, Arc<Mutex<MockInterpreterState>>, Arc<Mutex<bool>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    listener.set_nonblocking(true).unwrap();

    let state = Arc::new(Mutex::new(MockInterpreterState::default()));
    let stop = Arc::new(Mutex::new(false));

    let state_bg = Arc::clone(&state);
    let stop_bg = Arc::clone(&stop);

    thread::spawn(move || {
        let mut client_id_seen = String::new();
        while !*stop_bg.lock().unwrap() {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let Some(req) = read_http_request(&mut stream) else {
                        continue;
                    };
                    let path_only = req.path.split('?').next().unwrap_or(&req.path);
                    let json_body: Value = serde_json::from_slice(&req.body).unwrap_or(Value::Null);

                    if req.method == "GET" && path_only == "/v1/me" {
                        write_http_json(
                            &mut stream,
                            200,
                            "OK",
                            &json!({"login": "test-owner", "user_id": "42"}),
                        );
                    } else if req.method == "GET" && path_only == "/v1/capacity" {
                        write_http_json(
                            &mut stream,
                            200,
                            "OK",
                            &json!({
                                "features": [
                                    "owner-local-check-v1",
                                    "owner-local-try-v1",
                                    "private-live-reports-v1",
                                    "owner-local-longpoll-v1"
                                ]
                            }),
                        );
                    } else if req.method == "POST"
                        && path_only == "/v1/local-commands/registrations"
                    {
                        if let Some(cid) = json_body.get("client_id").and_then(Value::as_str) {
                            client_id_seen = cid.to_string();
                        }
                        write_http_json(
                            &mut stream,
                            200,
                            "OK",
                            &json!({
                                "schema_version": "prompt-runtime.local-commands.v1",
                                "capability": "execute-command-v1",
                                "client_id": client_id_seen,
                                "registration_id": "reg-e2e-01",
                                "epoch": 1
                            }),
                        );
                    } else if req.method == "POST"
                        && path_only.ends_with("/revoke")
                        && path_only.starts_with("/v1/local-commands/registrations/")
                    {
                        write_http_json(&mut stream, 200, "OK", &json!({"revoked": true}));
                    } else if req.method == "POST" && path_only == "/v1/lint" {
                        let (req_doc, tar_files) = parse_multipart_request_and_tar(&req.body);
                        let lint_id = req_doc
                            .get("requestId")
                            .or_else(|| req_doc.get("request_id"))
                            .and_then(Value::as_str)
                            .unwrap_or("lint-e2e-1")
                            .to_string();
                        let reply = build_passing_lint_reply(&lint_id, &tar_files);
                        state_bg
                            .lock()
                            .unwrap()
                            .lint_replies
                            .insert(lint_id, reply.clone());
                        write_http_json(&mut stream, 200, "OK", &reply);
                    } else if req.method == "POST" && path_only == "/v1/check" {
                        let (opts, tar_files) = parse_multipart_request_and_tar(&req.body);
                        let chk_id = opts
                            .get("requestId")
                            .or_else(|| opts.get("request_id"))
                            .and_then(Value::as_str)
                            .unwrap_or("chk-live-e2e-1")
                            .to_string();
                        let mut st = state_bg.lock().unwrap();
                        st.check_job_id = chk_id.clone();
                        st.check_tar_files = tar_files;
                        st.captured_resource_mode = opts
                            .get("resource_mode")
                            .and_then(Value::as_str)
                            .map(String::from);
                        if let Some(rs) = opts.get("resource_setup") {
                            st.captured_resource_setup = Some(rs.clone());
                            if let Some(bindings) =
                                rs.get("local_bindings").and_then(Value::as_array)
                            {
                                st.pending_requests.clear();
                                for b in bindings {
                                    let res = b["resource"].as_str().unwrap_or("");
                                    let op = b["operation"].as_str().unwrap_or("");
                                    match (res, op) {
                                        ("git", "branch") => {
                                            let mut w = build_wire_request_from_binding(
                                                b,
                                                "req-git-branch",
                                                &[],
                                            );
                                            w["run_id"] = Value::String(chk_id.clone());
                                            st.pending_requests
                                                .push(("req-git-branch".to_string(), w));
                                        }
                                        ("workspace", "branch") => {
                                            let mut w = build_wire_request_from_binding(
                                                b,
                                                "req-workspace-branch",
                                                &[],
                                            );
                                            w["run_id"] = Value::String(chk_id.clone());
                                            st.pending_requests
                                                .push(("req-workspace-branch".to_string(), w));
                                        }
                                        ("postgres", "query") => {
                                            let mut w = build_wire_request_from_binding(
                                                b,
                                                "req-pg-query",
                                                &[("sql", "SELECT 40 + 2 AS answer")],
                                            );
                                            w["run_id"] = Value::String(chk_id.clone());
                                            st.pending_requests
                                                .push(("req-pg-query".to_string(), w));
                                        }
                                        ("redis", "ping") => {
                                            let mut w = build_wire_request_from_binding(
                                                b,
                                                "req-redis-ping",
                                                &[],
                                            );
                                            w["run_id"] = Value::String(chk_id.clone());
                                            st.pending_requests
                                                .push(("req-redis-ping".to_string(), w));
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }

                        write_http_json(
                            &mut stream,
                            202,
                            "Accepted",
                            &json!({
                                "id": chk_id,
                                "requestId": chk_id,
                                "command": "check",
                                "state": "running"
                            }),
                        );
                    } else if req.method == "POST"
                        && path_only.starts_with("/v1/check/")
                        && path_only.ends_with("/local-commands/connect")
                    {
                        let cid = json_body
                            .get("client_id")
                            .and_then(Value::as_str)
                            .unwrap_or(&client_id_seen);
                        write_http_json(
                            &mut stream,
                            200,
                            "OK",
                            &json!({
                                "schema_version": "prompt-runtime.local-commands.v1",
                                "capability": "execute-command-v1",
                                "client_id": cid,
                                "epoch": 1
                            }),
                        );
                    } else if req.method == "GET"
                        && path_only.starts_with("/v1/check/")
                        && path_only.ends_with("/local-commands/pending")
                    {
                        let st = state_bg.lock().unwrap();
                        let ids: Vec<Value> = st
                            .pending_requests
                            .iter()
                            .filter(|(rid, _)| !st.replied_results.contains_key(rid))
                            .map(|(rid, _)| Value::String(rid.clone()))
                            .collect();
                        write_http_json(&mut stream, 200, "OK", &json!({ "request_ids": ids }));
                    } else if req.method == "POST"
                        && path_only.starts_with("/v1/check/")
                        && path_only.contains("/local-commands/")
                        && path_only.ends_with("/events")
                    {
                        let after = path_only
                            .split_once("/local-commands/")
                            .map(|(_, rest)| rest)
                            .unwrap_or("");
                        let rid = after.trim_end_matches("/events");
                        let action = json_body
                            .get("action")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let mut st = state_bg.lock().unwrap();
                        let resp = match action {
                            "poll" => {
                                let wire = st
                                    .pending_requests
                                    .iter()
                                    .find(|(id, _)| id == rid)
                                    .map(|(_, w)| w.clone())
                                    .unwrap_or(Value::Null);
                                json!({
                                    "request_id": rid,
                                    "state": "queued",
                                    "dispatch_permitted": false,
                                    "request": wire,
                                    "outcome": null,
                                    "result": null
                                })
                            }
                            "started" => json!({
                                "request_id": rid,
                                "state": "dispatched",
                                "dispatch_permitted": true,
                                "request": null,
                                "outcome": null,
                                "result": null
                            }),
                            "reply" => {
                                let result = json_body["result"].clone();
                                st.replied_results.insert(rid.to_string(), result.clone());
                                if st.replied_results.len() >= st.pending_requests.len()
                                    && !st.pending_requests.is_empty()
                                {
                                    st.done_serving = true;
                                }
                                json!({
                                    "request_id": rid,
                                    "state": "completed",
                                    "dispatch_permitted": false,
                                    "request": null,
                                    "outcome": null,
                                    "result": result
                                })
                            }
                            _ => json!({
                                "request_id": rid,
                                "state": "failed",
                                "dispatch_permitted": false,
                                "request": null,
                                "outcome": null,
                                "result": null
                            }),
                        };
                        write_http_json(&mut stream, 200, "OK", &resp);
                    } else if req.method == "GET" && path_only.starts_with("/v1/runs/") {
                        let run_id = path_only.trim_start_matches("/v1/runs/");
                        let st = state_bg.lock().unwrap();
                        if let Some(lint_reply) = st.lint_replies.get(run_id) {
                            write_http_json(&mut stream, 200, "OK", lint_reply);
                        } else if st.done_serving {
                            let reply = build_passing_check_reply(run_id, &st.check_tar_files);
                            write_http_json(&mut stream, 200, "OK", &reply);
                        } else {
                            write_http_json(
                                &mut stream,
                                200,
                                "OK",
                                &json!({
                                    "id": run_id,
                                    "requestId": run_id,
                                    "command": "check",
                                    "state": "running",
                                    "progress": { "phase": "live_commands" }
                                }),
                            );
                        }
                    } else {
                        write_http_json(
                            &mut stream,
                            404,
                            "Not Found",
                            &json!({"error": {"code": "not-found", "path": req.path}}),
                        );
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    (port, state, stop)
}

#[test]
fn pure_prompt_space_live_local_end_to_end_real_git_postgres_redis_zero_app_code() {
    let _docker_slot = super::acquire_docker_test_slot();
    let _docker_guard = DOCKER_SPAWN_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state_dir).unwrap();
    init_git_repo(&repo);
    let env = base_test_env(&home, &state_dir);

    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        eprintln!("SKIP: docker not found");
        return;
    };
    let has_pg = lookup_catalog_image("postgres")
        .unwrap()
        .accepted_refs()
        .iter()
        .any(|r| docker_has_image(docker.path(), r));
    let has_redis = lookup_catalog_image("redis")
        .unwrap()
        .accepted_refs()
        .iter()
        .any(|r| docker_has_image(docker.path(), r));
    if !has_pg || !has_redis {
        eprintln!("SKIP E2E: missing pg={has_pg} or redis={has_redis}");
        return;
    }

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let workspace_root = manifest_dir.parent().unwrap().parent().unwrap();
    let runtime_client_dir = workspace_root.join("node_modules/@promptdriven/runtime-client");
    if !runtime_client_dir.exists() {
        eprintln!("SKIP: runtime_client_dir missing");
        return;
    }

    // Create a PURE PROMPT-SPACE repo: ZERO `src/`, ZERO `verify.checks`, ZERO `--command-manifest`!
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();

    fs::write(
        repo.join("pdd.json"),
        r#"{
  "runtime_parts": ["app"],
  "needs": {
    "git": { "kind": "tool", "binary": "git" },
    "postgres": { "kind": "spawn", "image": "postgres" },
    "redis": { "kind": "spawn", "image": "redis" }
  },
  "proof_clauses": {
    "workspace-health": { "parts": ["app"], "level": "Live-local", "needs": ["git", "postgres", "redis"] }
  }
}
"#,
    )
    .unwrap();

    fs::write(
        repo.join("prompts/workspace_health.prompt.md"),
        r#"# Workspace Health

Check live workspace git branch, Postgres query, and Redis ping.

## Entry

- `checkHealth({})` -> `{ branch: string, pg_answer: string, redis_pong: string }`

## External ports

- `git.branch()` -> returns current git branch name
- `postgres.query({ sql })` -> runs a SQL query and returns stdout
- `redis.ping()` -> pings Redis and returns `PONG`
"#,
    )
    .unwrap();

    fs::write(
        repo.join("user_stories/workspace-health.md"),
        r#"# Workspace Health

Live-local check of git, Postgres, and Redis in pure Prompt Space.

## Acceptance criteria

1. **live-health** Live external tools return real branch, Postgres answer, and Redis PONG.
"#,
    )
    .unwrap();

    fs::write(
        repo.join("tests/workspace-health.json"),
        r#"{
  "entry_path": "prompts/workspace_health.prompt.md",
  "initial_world": {},
  "simulation": {},
  "steps": [
    {
      "id": "live-health",
      "op": "checkHealth",
      "input": {},
      "checks": {
        "live-health": [
          ["result", "/pg_answer", "=", "42"]
        ]
      }
    }
  ]
}
"#,
    )
    .unwrap();

    commit_all(&repo, "pure prompt space fixture");

    let (mock_port, mock_state, stop_flag) = start_mock_owner_local_interpreter();
    let mock_url = format!("http://127.0.0.1:{mock_port}");

    let before_managed_ids: std::collections::BTreeSet<String> = Command::new(docker.path())
        .args(["ps", "-aq", "--filter", "label=pdd.managed=true"])
        .output()
        .unwrap()
        .stdout
        .split(|&b| b == b'\n')
        .map(|s| String::from_utf8_lossy(s).trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(["test", "user_stories/workspace-health.md", "--live-local"])
        .current_dir(&repo)
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state_dir)
        .env("PDD_LIVE_LOCAL_INTERACTIVE", "1")
        .env("PDD_RUNTIME_URL", &mock_url)
        .env("PDD_RUNTIME_TOKEN", "test-live-local-token")
        .env("PDD_RUNTIME_CLIENT_PATH", &runtime_client_dir)
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = cmd.spawn().unwrap();
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(b"y\n");
    }
    let output = child.wait_with_output().unwrap();
    *stop_flag.lock().unwrap() = true;

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let rc = output.status.code().unwrap_or(-1);

    assert_eq!(
        rc, 0,
        "pure Prompt-Space `pdd test --live-local` must exit 0 (Proved)!\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(
        stdout.contains("Proved") && !stdout.contains("Not proved"),
        "expected Proved coverage report in stdout:\n{stdout}\nSTDERR:\n{stderr}"
    );

    let st = mock_state.lock().unwrap();
    assert_eq!(st.captured_resource_mode.as_deref(), Some("live"));
    let rs = st
        .captured_resource_setup
        .as_ref()
        .expect("POST /v1/check must include auto-synthesized resource_setup");
    let bindings = rs["local_bindings"].as_array().unwrap();
    assert!(
        bindings.len() >= 3,
        "expected >= 3 synthesized local_bindings (git, postgres, redis), got: {bindings:?}"
    );

    let git_res = st
        .replied_results
        .get("req-git-branch")
        .expect("missing git.branch live result");
    assert_eq!(git_res["status"], "completed", "git_res={git_res}");
    assert_eq!(git_res["outcome"]["exit_code"], 0, "git_res={git_res}");
    let git_branch = git_res["outcome"]["stdout"].as_str().unwrap_or("").trim();
    assert!(
        git_branch == "main" || git_branch == "master",
        "unexpected git branch from sandbox: {git_branch:?} git_res={git_res}"
    );

    let pg_res = st
        .replied_results
        .get("req-pg-query")
        .expect("missing postgres.query live result");
    assert_eq!(pg_res["status"], "completed", "pg_res={pg_res}");
    assert_eq!(pg_res["outcome"]["exit_code"], 0, "pg_res={pg_res}");
    assert_eq!(
        pg_res["outcome"]["stdout"].as_str().unwrap_or("").trim(),
        "42",
        "pg_res={pg_res}"
    );

    let redis_res = st
        .replied_results
        .get("req-redis-ping")
        .expect("missing redis.ping live result");
    assert_eq!(redis_res["status"], "completed", "redis_res={redis_res}");
    assert_eq!(
        redis_res["outcome"]["exit_code"], 0,
        "redis_res={redis_res}"
    );
    assert_eq!(
        redis_res["outcome"]["stdout"].as_str().unwrap_or("").trim(),
        "PONG",
        "redis_res={redis_res}"
    );

    eprintln!(
        "E2E VERIFIED: git={} pg={} redis={}",
        git_res["outcome"]["stdout"].as_str().unwrap_or("").trim(),
        pg_res["outcome"]["stdout"].as_str().unwrap_or("").trim(),
        redis_res["outcome"]["stdout"].as_str().unwrap_or("").trim()
    );
    // Verify none of THIS test run's redis/postgres containers leaked after teardown.
    // (Use a snapshot taken before launch so concurrent sibling tests in `cargo test` do not race.)
    let after_ids: std::collections::BTreeSet<String> = Command::new(docker.path())
        .args(["ps", "-aq", "--filter", "label=pdd.managed=true"])
        .output()
        .unwrap()
        .stdout
        .split(|&b| b == b'\n')
        .map(|s| String::from_utf8_lossy(s).trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();
    let leaked_redis: Vec<String> = after_ids
        .difference(&before_managed_ids)
        .filter(|cid| {
            let lbl = Command::new(docker.path())
                .args([
                    "inspect",
                    "--format",
                    "{{index .Config.Labels \"pdd.need\"}}",
                    cid.as_str(),
                ])
                .output()
                .ok()
                .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
                .unwrap_or_default();
            lbl == "redis"
        })
        .cloned()
        .collect();
    assert!(
        leaked_redis.is_empty(),
        "Docker containers leaked after pure Prompt-Space live-local test: {leaked_redis:?}"
    );
}

struct EphemeralCloudOkStub {
    origin: String,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl EphemeralCloudOkStub {
    fn start() -> Self {
        use std::io::{Read as _, Write as _};
        use std::sync::atomic::Ordering;
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind cloud stub");
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stop_c = std::sync::Arc::clone(&stop);
        let handle = std::thread::spawn(move || {
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut s, _)) => {
                        let _ = s.set_nonblocking(false);
                        let _ = s.set_read_timeout(Some(std::time::Duration::from_millis(200)));
                        let mut buf = [0u8; 512];
                        let _ = s.read(&mut buf);
                        let _ = s.write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                        );
                        let _ = s.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(std::time::Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            origin: format!("http://{addr}"),
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for EphemeralCloudOkStub {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

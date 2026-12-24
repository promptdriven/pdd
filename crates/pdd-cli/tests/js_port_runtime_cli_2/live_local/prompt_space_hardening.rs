//! Hardening & regression tests for Prompt Space live-local bridge, spawns, and `--internal` mux.

use super::prompt_space_and_spawns::{
    base_test_env, commit_all, docker_has_image, init_git_repo, start_mock_owner_local_interpreter,
};
use pdd_cli::live_local::{
    synthesize_prompt_runtime_manifest, ProxyApproval, SandboxExecBridge, SandboxMode,
    SandboxRunner, SpawnManager, TestApiProxyRoute,
};
use pdd_core::live_local::{
    canonical_repo_identity, find_host_tool_outside_repo, lookup_catalog_image,
    parse_live_local_declarations, save_repo_approval, NeedSpec, SpawnTarget, TestApiLimits,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[cfg(unix)]
#[test]
fn prompt_space_bridge_routes_test_api_curl_through_outside_proxy_with_key_swap_and_masking() {
    let _docker_slot = super::acquire_docker_test_slot();
    use std::os::unix::net::UnixStream;

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    init_git_repo(&repo);

    let env = base_test_env(&home, &state);
    if cfg!(target_os = "linux") {
        let bwrap_works = find_host_tool_outside_repo("bwrap", &repo, &env).is_some_and(|b| {
            std::process::Command::new(b.path())
                .args(["--unshare-net", "--ro-bind", "/", "/", "--", "/bin/true"])
                .status()
                .map(|s| s.success())
                .unwrap_or(false)
        });
        if !bwrap_works {
            let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
                return;
            };
            if !docker_has_image(
                docker.path(),
                "python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016",
            ) {
                return;
            }
        }
    }

    // Local mock upstream HTTP server simulating `api.example.test`.
    // Echoes the received Authorization header so we can prove BOTH key-swap AND secret masking!
    let upstream = TcpListener::bind("127.0.0.1:0").unwrap();
    let upstream_addr = upstream.local_addr().unwrap();
    let seen_auth = Arc::new(Mutex::new(String::new()));
    let seen_auth_t = Arc::clone(&seen_auth);
    let stop_upstream = Arc::new(Mutex::new(false));
    let stop_t = Arc::clone(&stop_upstream);
    upstream.set_nonblocking(true).unwrap();
    let _upstream_handle = thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(25);
        while !*stop_t.lock().unwrap() && Instant::now() < deadline {
            match upstream.accept() {
                Ok((mut conn, _)) => {
                    let _ = conn.set_nonblocking(false);
                    let _ = conn.set_read_timeout(Some(Duration::from_secs(5)));
                    let mut buf = [0u8; 4096];
                    if let Ok(n) = conn.read(&mut buf) {
                        let req = String::from_utf8_lossy(&buf[..n]);
                        for line in req.lines() {
                            if line.to_ascii_lowercase().starts_with("authorization:") {
                                *seen_auth_t.lock().unwrap() = line.trim().to_string();
                            }
                        }
                        let body = format!(
                            "{{\"ok\":true,\"echo\":\"{}\"}}",
                            seen_auth_t.lock().unwrap()
                        );
                        let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                            body.len(),
                            body
                        );
                        let _ = conn.write_all(resp.as_bytes());
                        let _ = conn.flush();
                    }
                }
                Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(20));
                }
                Err(_) => break,
            }
        }
    });

    fs::write(
        repo.join("prompts/api.prompt.md"),
        r#"# API Check
Check external test-api via proxy.

<details>
<summary>Contracts</summary>

## External ports
- `api-test.whoami` ({ path })

</details>
"#,
    )
    .unwrap();
    commit_all(&repo, "init api prompt");

    let decl = parse_live_local_declarations(
        r#"{
            "runtime_parts": ["app"],
            "needs": {
                "api-test": {
                    "kind": "test-api",
                    "hosts": ["api.example.test"],
                    "limits": { "max_calls_per_run": 3, "max_calls_per_24h": 10 },
                    "human": "Connect test key."
                }
            },
            "proof_clauses": {
                "api-check": { "parts": ["app"], "level": "Live-local", "needs": ["api-test"] }
            }
        }"#,
    );
    assert!(decl.errors().is_empty(), "errors={:?}", decl.errors());
    let eligible: std::collections::BTreeSet<String> =
        ["api-test".to_string()].into_iter().collect();
    let manifest_json =
        synthesize_prompt_runtime_manifest(&repo, &[], &decl, &eligible, None, true)
            .expect("synthesized manifest for test-api");

    let secret_value = "sk_test_LIVE_LOCAL_SECRET_999";
    let repo_id = canonical_repo_identity(&repo);
    let route = TestApiProxyRoute {
        approval: ProxyApproval {
            need: "api-test".to_string(),
            repo: repo_id,
            connected: true,
            repo_linked: true,
            server_signed: true,
            approved_hosts: vec!["api.example.test".to_string()],
            approved_limits: Some(TestApiLimits {
                max_calls_per_run: 5,
                max_calls_per_24h: 20,
            }),
        },
        repo_limits: TestApiLimits {
            max_calls_per_run: 3,
            max_calls_per_24h: 10,
        },
        profile_limits: None,
        pdd_limits: TestApiLimits {
            max_calls_per_run: 10,
            max_calls_per_24h: 50,
        },
        secret_value: secret_value.to_string(),
        upstream_override: Some(upstream_addr),
    };

    let mut runner = SandboxRunner::prepare_with_mode_and_owners(
        "tapi01",
        &repo,
        &env,
        &BTreeMap::new(),
        &BTreeMap::new(),
        vec![route],
        Vec::new(),
        SandboxMode::Os,
        false,
    )
    .expect("SandboxRunner::prepare");
    runner.enter_clause_scope(
        vec!["api-check".to_string()],
        Some(eligible.clone()),
        Vec::new(),
    );

    let bridge = SandboxExecBridge::start(
        "tapi01",
        &repo,
        &env,
        runner,
        &decl,
        &["api-test".to_string()],
        Vec::new(),
        &manifest_json,
    )
    .expect("SandboxExecBridge::start");

    // 1. Resolve `curl` via bridge (must succeed even without host curl / inside LockedDocker!)
    let mut s1 = UnixStream::connect(bridge.sock_path()).unwrap();
    let resolve_req = json!({
        "token": bridge.token(),
        "action": "resolve",
        "executable": "curl"
    });
    writeln!(s1, "{resolve_req}").unwrap();
    let mut line = String::new();
    BufReader::new(&mut s1).read_line(&mut line).unwrap();
    let resolve_resp: Value = serde_json::from_str(line.trim()).unwrap();
    assert_eq!(resolve_resp["ok"], true, "resolve_resp={resolve_resp}");

    // 2. Execute plain `http://api.example.test/v1/whoami` (must route over PDD_HTTP_PROXY_SOCKET!)
    let mut s2 = UnixStream::connect(bridge.sock_path()).unwrap();
    let exec_req = json!({
        "token": bridge.token(),
        "action": "execute",
        "argv": ["curl", "-fsS", "http://api.example.test/v1/whoami"],
        "timeout_ms": 15000
    });
    writeln!(s2, "{exec_req}").unwrap();
    line.clear();
    BufReader::new(&mut s2).read_line(&mut line).unwrap();
    let exec_resp: Value = serde_json::from_str(line.trim()).unwrap();
    assert_eq!(exec_resp["ok"], true, "exec_resp={exec_resp}");
    assert_eq!(exec_resp["exit_code"], 0, "exec_resp={exec_resp}");
    let stdout = exec_resp["stdout"].as_str().unwrap_or("");
    assert!(stdout.contains("\"ok\":true"), "stdout={stdout}");
    assert!(
        !stdout.contains(secret_value),
        "real test-api secret MUST be masked before returning to sandbox: stdout={stdout}"
    );
    assert!(
        seen_auth.lock().unwrap().contains(secret_value),
        "outside-sandbox proxy MUST inject real secret on outbound request: seen={}",
        seen_auth.lock().unwrap()
    );

    *stop_upstream.lock().unwrap() = true;
    let (runner, calls, executed_needs, executed_ports, attempts) = bridge.finish();
    assert_eq!(calls, 1);
    assert!(executed_needs.contains("api-test"));
    assert!(executed_ports.contains("api-test.whoami"));
    assert!(
        attempts.is_empty(),
        "unexpected blocked attempts: {attempts:?}"
    );
    let _ = runner.release();
}

#[cfg(unix)]
#[test]
fn custom_postgres_need_id_db_works_via_prompt_bridge_and_native_pg_socket() {
    let _docker_slot = super::acquire_docker_test_slot();
    use std::os::unix::net::UnixStream;

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    init_git_repo(&repo);

    let env = base_test_env(&home, &state);
    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        return;
    };
    let pg = lookup_catalog_image("postgres").unwrap();
    if !pg
        .accepted_refs()
        .iter()
        .any(|r| docker_has_image(docker.path(), r))
    {
        return;
    }

    fs::write(
        repo.join("prompts/db.prompt.md"),
        r#"# DB Check
Run query against custom `db` postgres need.

<details>
<summary>Contracts</summary>

## External ports
- `db.query` ({ sql })

</details>
"#,
    )
    .unwrap();
    commit_all(&repo, "init db prompt");

    let decl = parse_live_local_declarations(
        r#"{
            "runtime_parts": ["app"],
            "needs": {
                "db": { "kind": "spawn", "image": "postgres" }
            },
            "proof_clauses": {
                "db-check": { "parts": ["app"], "level": "Live-local", "needs": ["db"] }
            }
        }"#,
    );
    assert!(decl.errors().is_empty(), "errors={:?}", decl.errors());

    let run_id = "pgdb01";
    let mut spawns = SpawnManager::new(run_id, &repo, &env);
    let (endpoints, owners) = spawns
        .start_image_spawns(&["db".to_string()], decl.needs())
        .expect("custom-id postgres spawn must start");
    let mut runner = SandboxRunner::prepare_with_mode_and_owners(
        run_id,
        &repo,
        &env,
        &endpoints,
        &owners,
        Vec::new(),
        Vec::new(),
        SandboxMode::Os,
        false,
    )
    .expect("SandboxRunner::prepare");
    runner.ensure_postgres_socket_for_need("db");

    // Verify native `PGHOST`/`PGPORT` are exposed even for custom need id `"db"`!
    let clean = runner.build_clean_env(&BTreeMap::new());
    assert!(
        clean.contains_key("PGHOST"),
        "PGHOST missing for custom db need: {clean:?}"
    );
    assert_eq!(clean.get("PGPORT").map(String::as_str), Some("5432"));

    let eligible: std::collections::BTreeSet<String> = ["db".to_string()].into_iter().collect();
    let manifest_json =
        synthesize_prompt_runtime_manifest(&repo, &[], &decl, &eligible, None, true)
            .expect("synthesized manifest for custom db need");
    runner.enter_clause_scope(vec!["db-check".to_string()], Some(eligible), Vec::new());

    let bridge = SandboxExecBridge::start(
        run_id,
        &repo,
        &env,
        runner,
        &decl,
        &["db".to_string()],
        Vec::new(),
        &manifest_json,
    )
    .expect("SandboxExecBridge::start");

    let mut s = UnixStream::connect(bridge.sock_path()).unwrap();
    let exec_req = json!({
        "token": bridge.token(),
        "action": "execute",
        "argv": ["psql", "-tAc", "SELECT 7 * 6"],
        "timeout_ms": 15000
    });
    writeln!(s, "{exec_req}").unwrap();
    let mut line = String::new();
    BufReader::new(&mut s).read_line(&mut line).unwrap();
    let exec_resp: Value = serde_json::from_str(line.trim()).unwrap();
    assert_eq!(exec_resp["ok"], true, "exec_resp={exec_resp}");
    assert_eq!(exec_resp["exit_code"], 0, "exec_resp={exec_resp}");
    assert_eq!(
        exec_resp["stdout"].as_str().unwrap_or("").trim(),
        "42",
        "exec_resp={exec_resp}"
    );

    let (runner, calls, executed_needs, executed_ports, attempts) = bridge.finish();
    assert_eq!(calls, 1);
    assert!(executed_needs.contains("db"));
    assert!(executed_ports.contains("db.query"));
    assert!(attempts.is_empty());
    let _ = runner.release();
    assert!(spawns.teardown());
}

#[cfg(unix)]
#[test]
fn manifest_only_prompt_space_preserves_custom_resource_names_and_runs_inside_sandbox() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    let manifest_dir = tmp.path().join("ext-manifest");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    fs::create_dir_all(&manifest_dir).unwrap();
    init_git_repo(&repo);

    let env = base_test_env(&home, &state);
    if find_host_tool_outside_repo("git", &repo, &env).is_none()
        || find_host_tool_outside_repo("node", &repo, &env).is_none()
    {
        return;
    }

    // ZERO `pdd.json`! Manifest-only Prompt Space repo where resource `"workspace"` != binary `"git"`.
    fs::write(
        repo.join("prompts/ws.prompt.md"),
        r#"# Workspace Check

Read current branch from the workspace port.

<details>
<summary>Contracts</summary>

## External ports
- `workspace.branch`

</details>
"#,
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/ws.md"),
        r#"# Workspace Branch

## Acceptance Criteria

1. **ws-branch** Reading the branch through the manifest-bound workspace port succeeds live.
"#,
    )
    .unwrap();
    fs::write(
        repo.join("tests/ws.json"),
        serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/ws.prompt.md",
            "initial_world": {},
            "simulation": {},
            "steps": [{
                "id": "ws-branch",
                "op": "main",
                "input": {},
                "checks": { "ws-branch": [["result", "/ok", "=", true]] }
            }]
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(&repo, "init manifest-only prompt space repo");

    let manifest_path = manifest_dir.join("commands.json");
    fs::write(
        &manifest_path,
        serde_json::to_string_pretty(&json!({
            "schema_version": "pdd.local-commands.v1",
            "commands": {
                "workspace.branch": ["git", "rev-parse", "--abbrev-ref", "HEAD"]
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let repo_id = canonical_repo_identity(&repo);
    save_repo_approval(&repo_id, &env).expect("save approval");

    let (mock_port, mock_state, mock_stop) = start_mock_owner_local_interpreter();
    let mock_url = format!("http://127.0.0.1:{mock_port}");
    let workspace_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();

    let runtime_client_dir = workspace_root.join("node_modules/@promptdriven/runtime-client");
    if !runtime_client_dir.exists() {
        return;
    }
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.current_dir(&repo)
        .args([
            "test",
            "user_stories/ws.md",
            "--live-local",
            "--command-manifest",
            manifest_path.to_str().unwrap(),
            "--json",
        ])
        .env_clear()
        .env("PATH", env.get("PATH").unwrap())
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_AUTO_UPDATE", "1")
        .env("PDD_RUNTIME_URL", &mock_url)
        .env("PDD_RUNTIME_TOKEN", "pdd_test_token_manifest_only")
        .env("PDD_RUNTIME_CLIENT_PATH", &runtime_client_dir)
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
        .env(
            "PDD_RUNTIME_RUNNER_PATH",
            workspace_root.join("runtime-jit/runtime-runner.mjs"),
        );

    let out = cmd
        .output()
        .expect("execute pdd manifest-only prompt space");
    *mock_stop.lock().unwrap() = true;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(0),
        "manifest-only Prompt Space MUST exit 0 (Proved) without stripping custom resource names!\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );

    let st = mock_state.lock().unwrap();
    let ws_res = st
        .replied_results
        .get("req-workspace-branch")
        .expect("missing workspace.branch live result");
    assert_eq!(ws_res["status"], "completed", "ws_res={ws_res}");
    assert_eq!(ws_res["outcome"]["exit_code"], 0, "ws_res={ws_res}");
    let branch = ws_res["outcome"]["stdout"].as_str().unwrap_or("").trim();
    assert!(branch == "main" || branch == "master", "branch={branch:?}");
}

#[cfg(unix)]
#[test]
fn p0_spawn_containers_block_outbound_egress_postgres_copy_program_and_redis_replicaof() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_repo(&repo);

    let env = base_test_env(&home, &state);
    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        return;
    };
    let pg = lookup_catalog_image("postgres").unwrap();
    let rd = lookup_catalog_image("redis").unwrap();
    if !pg
        .accepted_refs()
        .iter()
        .any(|r| docker_has_image(docker.path(), r))
        || !rd
            .accepted_refs()
            .iter()
            .any(|r| docker_has_image(docker.path(), r))
    {
        return;
    }

    let mut needs = BTreeMap::new();
    needs.insert(
        "postgres".to_string(),
        NeedSpec::Spawn(SpawnTarget::Image {
            alias: "postgres".to_string(),
        }),
    );
    needs.insert(
        "redis".to_string(),
        NeedSpec::Spawn(SpawnTarget::Image {
            alias: "redis".to_string(),
        }),
    );

    let run_id = "p0sec01";
    let mut spawns = SpawnManager::new(run_id, &repo, &env);
    let (endpoints, _) = spawns
        .start_image_spawns(&["postgres".to_string(), "redis".to_string()], &needs)
        .expect("spawns must start on egress-blocked internal network");

    // 1. On Linux, verify SpawnManager attached containers to a `--internal` Docker network
    //    that blocks BOTH internet (1.1.1.1:80) and cloud metadata (169.254.169.254:80)!
    #[cfg(target_os = "linux")]
    {
        let net = spawns
            .internal_network_name()
            .expect("Linux SpawnManager MUST use a Docker --internal network")
            .to_string();
        if docker_has_image(
            docker.path(),
            "python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016",
        ) {
            let probe = Command::new(docker.path())
                .args([
                    "run",
                    "--rm",
                    "--network",
                    &net,
                    "--cap-drop",
                    "ALL",
                    "--security-opt",
                    "no-new-privileges",
                    "python@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016",
                    "python3",
                    "-c",
                    "import socket, sys\nfor t in [('1.1.1.1',80),('169.254.169.254',80)]:\n try:\n  socket.create_connection(t, 2)\n  sys.exit(99)\n except OSError:\n  pass\nprint('EGRESS_BLOCKED')",
                ])
                .output()
                .unwrap();
            assert!(
                probe.status.success()
                    && String::from_utf8_lossy(&probe.stdout).contains("EGRESS_BLOCKED"),
                "internal spawn network MUST block internet + metadata egress! stdout={} stderr={}",
                String::from_utf8_lossy(&probe.stdout),
                String::from_utf8_lossy(&probe.stderr)
            );
        }
    }

    // 2. Verify Postgres `pdd` role is NOSUPERUSER and CANNOT execute `COPY ... TO PROGRAM`!
    let pg_cid = String::from_utf8_lossy(
        &Command::new(docker.path())
            .args([
                "ps",
                "-q",
                "--filter",
                &format!("label=pdd.run_id={run_id}"),
                "--filter",
                "label=pdd.need=postgres",
            ])
            .output()
            .unwrap()
            .stdout,
    )
    .trim()
    .to_string();
    assert!(!pg_cid.is_empty());
    let copy_prog = Command::new(docker.path())
        .args([
            "exec",
            "-e",
            "PGPASSWORD=pdd_local",
            &pg_cid,
            "psql",
            "-h",
            "127.0.0.1",
            "-U",
            "pdd",
            "-d",
            "pdd_test",
            "-tAc",
            "COPY (SELECT 1) TO PROGRAM 'id';",
        ])
        .output()
        .unwrap();
    assert!(
        !copy_prog.status.success(),
        "non-superuser pdd role MUST NOT be allowed to run COPY ... TO PROGRAM!"
    );
    let copy_err = String::from_utf8_lossy(&copy_prog.stderr).to_ascii_lowercase();
    assert!(
        copy_err.contains("permission denied"),
        "expected permission denied for COPY TO PROGRAM, got: {copy_err}"
    );

    // 3. Verify Redis disables `REPLICAOF` (no outbound replication pivot!) while `PING` works.
    let redis_port = *endpoints.get("redis").unwrap();
    let mut s = TcpStream::connect(("127.0.0.1", redis_port)).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
    s.write_all(b"*3\r\n$9\r\nREPLICAOF\r\n$7\r\n1.1.1.1\r\n$2\r\n80\r\n")
        .unwrap();
    let mut buf = [0u8; 256];
    let n = s.read(&mut buf).unwrap();
    let reply = String::from_utf8_lossy(&buf[..n]);
    assert!(
        reply.contains("unknown command") && reply.contains("REPLICAOF"),
        "Redis REPLICAOF must be disabled: reply={reply:?}"
    );

    // 4. Teardown removes BOTH containers AND the per-run `--internal` Docker network!
    assert!(spawns.teardown());
    let leaked_c = String::from_utf8_lossy(
        &Command::new(docker.path())
            .args([
                "ps",
                "-aq",
                "--filter",
                &format!("label=pdd.run_id={run_id}"),
            ])
            .output()
            .unwrap()
            .stdout,
    )
    .trim()
    .to_string();
    assert!(leaked_c.is_empty(), "leaked containers: {leaked_c}");
    let leaked_n = String::from_utf8_lossy(
        &Command::new(docker.path())
            .args([
                "network",
                "ls",
                "-q",
                "--filter",
                &format!("label=pdd.run_id={run_id}"),
            ])
            .output()
            .unwrap()
            .stdout,
    )
    .trim()
    .to_string();
    assert!(leaked_n.is_empty(), "leaked internal networks: {leaked_n}");
}

#[cfg(unix)]
#[test]
fn p1_mixed_simulated_and_live_local_clauses_reach_proved_on_pdd_prove() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(repo.join("scripts")).unwrap();
    init_git_repo(&repo);

    let env = base_test_env(&home, &state);
    if find_host_tool_outside_repo("git", &repo, &env).is_none() {
        return;
    }

    fs::write(
        repo.join("pdd.json"),
        serde_json::to_string_pretty(&json!({
            "runtime_parts": ["app"],
            "needs": {
                "git": { "kind": "tool", "binary": "git" }
            },
            "proof_clauses": {
                "sync": { "parts": ["app"], "level": "Live-local", "needs": ["git"] },
                "summary": { "parts": ["app"], "level": "Simulated", "needs": [] }
            },
            "verify": {
                "checks": [
                    { "id": "sync:app", "when": ["**"], "run": "git rev-parse --abbrev-ref HEAD >/dev/null" },
                    { "id": "summary:app", "when": ["**"], "run": "echo sim-ok >/dev/null" }
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();
    commit_all(&repo, "init mixed simulated and live-local repo");

    let repo_id = canonical_repo_identity(&repo);
    save_repo_approval(&repo_id, &env).expect("save repo approval");

    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(&repo)
        .args(["prove", "--json"])
        .env_clear()
        .env("PATH", env.get("PATH").unwrap())
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_AUTO_UPDATE", "1")
        .output()
        .expect("run pdd prove --json");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(0),
        "mixed Simulated + Live-local repo MUST exit 0 (Proved) on pdd prove!\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    let parsed: Value = serde_json::from_str(stdout.trim()).expect("valid JSON");
    assert_eq!(parsed["live_local"]["outcome"], "Proved", "parsed={parsed}");
    assert_eq!(
        parsed["live_local"]["coverage"]["sync"]["status"], "Live-local",
        "parsed={parsed}"
    );
    assert_eq!(
        parsed["live_local"]["coverage"]["summary"]["status"], "Simulated",
        "parsed={parsed}"
    );
}

#[cfg(unix)]
#[test]
fn p1_bridge_matches_resource_operation_enforces_postgres_read_only_tx_and_rejects_failed_proof() {
    let _docker_slot = super::acquire_docker_test_slot();
    use std::os::unix::net::UnixStream;

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    init_git_repo(&repo);

    let env = base_test_env(&home, &state);
    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        return;
    };
    let pg = lookup_catalog_image("postgres").unwrap();
    if !pg
        .accepted_refs()
        .iter()
        .any(|r| docker_has_image(docker.path(), r))
    {
        return;
    }

    fs::write(
        repo.join("prompts/pg.prompt.md"),
        r#"# PG Read/Write Separation

<details>
<summary>Contracts</summary>

## External ports
- `postgres.exec` ({ sql })
- `postgres.query` ({ sql })

</details>
"#,
    )
    .unwrap();
    commit_all(&repo, "init pg read/write prompt");

    let decl = parse_live_local_declarations(
        r#"{
            "runtime_parts": ["app"],
            "needs": {
                "postgres": { "kind": "spawn", "image": "postgres" }
            },
            "proof_clauses": {
                "pg-rw": { "parts": ["app"], "level": "Live-local", "needs": ["postgres"] }
            }
        }"#,
    );
    assert!(decl.errors().is_empty(), "errors={:?}", decl.errors());

    let run_id = "pgro01";
    let mut spawns = SpawnManager::new(run_id, &repo, &env);
    let (endpoints, owners) = spawns
        .start_image_spawns(&["postgres".to_string()], decl.needs())
        .expect("postgres spawn must start");
    let mut runner = SandboxRunner::prepare_with_mode_and_owners(
        run_id,
        &repo,
        &env,
        &endpoints,
        &owners,
        Vec::new(),
        Vec::new(),
        SandboxMode::Os,
        false,
    )
    .expect("SandboxRunner::prepare");

    let eligible: std::collections::BTreeSet<String> =
        ["postgres".to_string()].into_iter().collect();
    let manifest_json =
        synthesize_prompt_runtime_manifest(&repo, &[], &decl, &eligible, None, true)
            .expect("synthesized manifest");
    runner.enter_clause_scope(vec!["pg-rw".to_string()], Some(eligible), Vec::new());

    let bridge = SandboxExecBridge::start(
        run_id,
        &repo,
        &env,
        runner,
        &decl,
        &["postgres".to_string()],
        Vec::new(),
        &manifest_json,
    )
    .expect("SandboxExecBridge::start");

    let call_bridge = |resource: &str, operation: &str, sql: &str| -> Value {
        let mut s = UnixStream::connect(bridge.sock_path()).unwrap();
        let req = json!({
            "token": bridge.token(),
            "action": "execute",
            "resource": resource,
            "operation": operation,
            "argv": ["psql", "-tAc", sql],
            "timeout_ms": 15000
        });
        writeln!(s, "{req}").unwrap();
        let mut line = String::new();
        BufReader::new(&mut s).read_line(&mut line).unwrap();
        serde_json::from_str(line.trim()).unwrap()
    };

    // 1. Read-only `postgres.query` MUST block ALL mutation bypasses at the Postgres engine level
    //    (even though `postgres.exec` sorts alphabetically BEFORE `postgres.query`!)
    let r_into = call_bridge("postgres", "query", "SELECT 1 INTO tmp_bypass");
    assert_ne!(
        r_into["exit_code"], 0,
        "SELECT INTO must fail in read-only tx: {r_into}"
    );
    let r_stacked = call_bridge(
        "postgres",
        "query",
        "SELECT 1; CREATE TABLE evil_stack(x int)",
    );
    assert_ne!(
        r_stacked["exit_code"], 0,
        "stacked SQL must fail under Extended Query single-statement enforcement: {r_stacked}"
    );
    let r_lo = call_bridge("postgres", "query", "SELECT lo_from_bytea(0, 'x')");
    assert_ne!(
        r_lo["exit_code"], 0,
        "lo_from_bytea must fail in read-only tx: {r_lo}"
    );

    // 2. Write-annotated `postgres.exec` sharing identical argv MUST match `is_write=true` via
    //    `(resource, operation)` and succeed for DDL/DML!
    let r_create = call_bridge(
        "postgres",
        "exec",
        "CREATE TABLE items(id int); INSERT INTO items VALUES (10)",
    );
    assert_eq!(
        r_create["exit_code"], 0,
        "postgres.exec write must succeed: {r_create}"
    );

    // 3. CTE DELETE bypass on read-only `postgres.query` MUST STILL fail in read-only tx!
    let r_cte = call_bridge(
        "postgres",
        "query",
        "WITH d AS (DELETE/**/FROM items RETURNING 1) SELECT 1",
    );
    assert_ne!(
        r_cte["exit_code"], 0,
        "CTE DELETE bypass must fail in Postgres read-only tx: {r_cte}"
    );

    // 4. Legitimate SELECT on read-only `postgres.query` succeeds and returns 10!
    let r_sel = call_bridge("postgres", "query", "SELECT id FROM items");
    assert_eq!(r_sel["exit_code"], 0, "valid SELECT must succeed: {r_sel}");
    assert_eq!(r_sel["stdout"].as_str().unwrap_or("").trim(), "10");

    // 5. Verify ONLY the 2 succeeding calls (not the 4 rejected ones!) were counted (P1 #5)!
    let (runner, calls, executed_needs, executed_ports, attempts) = bridge.finish();
    assert_eq!(
        calls, 2,
        "failed DB commands must NOT be counted as live calls"
    );
    assert!(executed_needs.contains("postgres"));
    assert!(executed_ports.contains("postgres.exec"));
    assert!(executed_ports.contains("postgres.query"));
    assert!(attempts.is_empty());
    let _ = runner.release();
    assert!(spawns.teardown());
}

#[cfg(unix)]
#[test]
fn p1_multiple_same_image_services_route_independently_primary_and_replica() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    init_git_repo(&repo);

    let env = base_test_env(&home, &state);
    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        return;
    };
    let pg = lookup_catalog_image("postgres").unwrap();
    let rd = lookup_catalog_image("redis").unwrap();
    if !pg
        .accepted_refs()
        .iter()
        .any(|r| docker_has_image(docker.path(), r))
        || !rd
            .accepted_refs()
            .iter()
            .any(|r| docker_has_image(docker.path(), r))
    {
        return;
    }

    let pdd_json = r#"{
  "runtime_parts": ["app"],
  "needs": {
    "primary": { "kind": "spawn", "image": "postgres" },
    "replica": { "kind": "spawn", "image": "postgres" },
    "cache":   { "kind": "spawn", "image": "redis" },
    "queue":   { "kind": "spawn", "image": "redis" }
  },
  "proof_clauses": {
    "dual-routing": { "parts": ["app"], "level": "Live-local", "needs": ["primary", "replica", "cache", "queue"] }
  }
}"#;
    fs::write(repo.join("pdd.json"), pdd_json).unwrap();
    fs::write(
        repo.join("prompts/app.prompt.md"),
        r#"---
id: app
kind: flow
---
# App

## External ports
- `primary.exec` ({ sql })
- `primary.query` ({ sql })
- `replica.exec` ({ sql })
- `replica.query` ({ sql })
- `cache.set` ({ key, value })
- `cache.get` ({ key })
- `queue.set` ({ key, value })
- `queue.get` ({ key })
"#,
    )
    .unwrap();
    commit_all(&repo, "init dual routing prompt");

    let decl = parse_live_local_declarations(pdd_json);
    assert!(decl.errors().is_empty(), "errors={:?}", decl.errors());

    let needed = vec![
        "primary".to_string(),
        "replica".to_string(),
        "cache".to_string(),
        "queue".to_string(),
    ];
    let run_id = format!("multisvc{}", std::process::id());
    let mut spawns = SpawnManager::new(&run_id, &repo, &env);
    let (endpoints, owners) = spawns
        .start_image_spawns(&needed, decl.needs())
        .expect("start primary/replica postgres and cache/queue redis");

    let mut runner = SandboxRunner::prepare_with_mode_and_owners(
        &run_id,
        &repo,
        &env,
        &endpoints,
        &owners,
        Vec::new(),
        Vec::new(),
        SandboxMode::Os,
        false,
    )
    .expect("prepare sandbox");
    runner.ensure_postgres_socket_for_need("primary");
    runner.ensure_postgres_socket_for_need("replica");
    runner.enter_clause_scope(
        vec!["dual-routing".to_string()],
        Some(needed.iter().cloned().collect()),
        Vec::new(),
    );

    let manifest_json = synthesize_prompt_runtime_manifest(
        &repo,
        &[],
        &decl,
        &needed.iter().cloned().collect(),
        None,
        true,
    )
    .expect("synthesized manifest");

    let bridge = SandboxExecBridge::start(
        &run_id,
        &repo,
        &env,
        runner,
        &decl,
        &needed,
        Vec::new(),
        &manifest_json,
    )
    .expect("SandboxExecBridge::start");

    let call = |resource: &str, operation: &str, argv: Vec<&str>| -> serde_json::Value {
        use std::io::{BufRead, BufReader, Write};
        use std::os::unix::net::UnixStream;
        let mut s = UnixStream::connect(bridge.sock_path()).expect("connect bridge");
        let req = serde_json::json!({
            "token": bridge.token(),
            "action": "execute",
            "resource": resource,
            "operation": operation,
            "argv": argv,
            "timeout_ms": 20000
        });
        writeln!(s, "{req}").unwrap();
        let mut line = String::new();
        BufReader::new(s).read_line(&mut line).unwrap();
        serde_json::from_str(&line).expect("bridge json")
    };

    // Write distinct rows to `primary` vs `replica` Postgres!
    let r1 = call(
        "primary",
        "exec",
        vec![
            "psql",
            "-tAc",
            "CREATE TABLE t (v TEXT); INSERT INTO t VALUES ('FROM_PRIMARY')",
        ],
    );
    assert_eq!(r1["exit_code"], 0, "primary exec: {r1}");
    let r2 = call(
        "replica",
        "exec",
        vec![
            "psql",
            "-tAc",
            "CREATE TABLE t (v TEXT); INSERT INTO t VALUES ('FROM_REPLICA')",
        ],
    );
    assert_eq!(r2["exit_code"], 0, "replica exec: {r2}");

    let q1 = call("primary", "query", vec!["psql", "-tAc", "SELECT v FROM t"]);
    let q2 = call("replica", "query", vec!["psql", "-tAc", "SELECT v FROM t"]);
    assert_eq!(q1["exit_code"], 0, "primary query: {q1}");
    assert_eq!(q2["exit_code"], 0, "replica query: {q2}");
    assert_eq!(q1["stdout"].as_str().unwrap_or("").trim(), "FROM_PRIMARY");
    assert_eq!(q2["stdout"].as_str().unwrap_or("").trim(), "FROM_REPLICA");

    // Write distinct keys to `cache` vs `queue` Redis!
    let rs1 = call("cache", "set", vec!["redis-cli", "SET", "k", "FROM_CACHE"]);
    let rs2 = call("queue", "set", vec!["redis-cli", "SET", "k", "FROM_QUEUE"]);
    assert_eq!(rs1["exit_code"], 0, "cache set: {rs1}");
    assert_eq!(rs2["exit_code"], 0, "queue set: {rs2}");

    let rg1 = call("cache", "get", vec!["redis-cli", "GET", "k"]);
    let rg2 = call("queue", "get", vec!["redis-cli", "GET", "k"]);
    assert_eq!(rg1["exit_code"], 0, "cache get: {rg1}");
    assert_eq!(rg2["exit_code"], 0, "queue get: {rg2}");
    assert_eq!(rg1["stdout"].as_str().unwrap_or("").trim(), "FROM_CACHE");
    assert_eq!(rg2["stdout"].as_str().unwrap_or("").trim(), "FROM_QUEUE");

    let (runner, calls, executed_needs, _, attempts) = bridge.finish();
    assert_eq!(calls, 8);
    assert!(executed_needs.contains("primary"));
    assert!(executed_needs.contains("replica"));
    assert!(executed_needs.contains("cache"));
    assert!(executed_needs.contains("queue"));
    assert!(attempts.is_empty());
    let _ = runner.release();
    assert!(spawns.teardown());
}

#[cfg(unix)]
#[test]
fn p1_stdio_mux_internal_network_blocks_egress_and_serves_redis_and_postgres() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&repo).unwrap();
    init_git_repo(&repo);

    let mut env = base_test_env(&home, &state);
    env.insert(
        "PDD_LIVE_LOCAL_FORCE_STDIO_MUX".to_string(),
        "1".to_string(),
    );
    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        return;
    };
    let pg = lookup_catalog_image("postgres").unwrap();
    let rd = lookup_catalog_image("redis").unwrap();
    if !pg
        .accepted_refs()
        .iter()
        .any(|r| docker_has_image(docker.path(), r))
        || !rd
            .accepted_refs()
            .iter()
            .any(|r| docker_has_image(docker.path(), r))
    {
        return;
    }

    let pdd_json = r#"{
  "runtime_parts": ["app"],
  "needs": {
    "postgres": { "kind": "spawn", "image": "postgres" },
    "redis": { "kind": "spawn", "image": "redis" }
  },
  "proof_clauses": {
    "mux": { "parts": ["app"], "level": "Live-local", "needs": ["postgres", "redis"] }
  }
}"#;
    let decl = parse_live_local_declarations(pdd_json);
    let needed = vec!["postgres".to_string(), "redis".to_string()];
    let run_id = format!("stdiomux{}", std::process::id());
    let mut spawns = SpawnManager::new(&run_id, &repo, &env);
    let (endpoints, owners) = spawns
        .start_image_spawns(&needed, decl.needs())
        .expect("start postgres & redis over universal --internal StdioMuxBridge");

    let internal_net = spawns
        .internal_network_name()
        .expect("universal --internal network must be active under stdio mux")
        .to_string();

    // 1. Redis responds to PING over StdioMuxBridge loopback port!
    let redis_port = *endpoints.get("redis").expect("redis endpoint");
    {
        use std::io::{Read, Write};
        use std::net::TcpStream;
        let mut s = TcpStream::connect(("127.0.0.1", redis_port)).expect("connect mux redis");
        s.write_all(b"PING\r\n").unwrap();
        let mut buf = [0u8; 32];
        let n = s.read(&mut buf).unwrap();
        assert!(
            buf[..n].starts_with(b"+PONG"),
            "expected +PONG over StdioMuxBridge, got {:?}",
            String::from_utf8_lossy(&buf[..n])
        );
    }

    // 2. Postgres responds over StdioMuxBridge + SandboxProxy UDS!
    let mut runner = SandboxRunner::prepare_with_mode_and_owners(
        &run_id,
        &repo,
        &env,
        &endpoints,
        &owners,
        Vec::new(),
        Vec::new(),
        SandboxMode::Os,
        false,
    )
    .expect("prepare sandbox");
    runner.ensure_postgres_socket_for_need("postgres");
    runner.enter_clause_scope(
        vec!["mux".to_string()],
        Some(needed.iter().cloned().collect()),
        Vec::new(),
    );
    let pg_res = runner
        .run_command(
            "python3",
            &[
                "-c".to_string(),
                "import os, socket; s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM); s.connect(os.environ['PDD_NEED_POSTGRES_SOCKET']); print('CONNECTED'); s.close()".to_string(),
            ],
            &BTreeMap::new(),
            10_000,
        )
        .expect("connect pg socket over stdio mux");
    assert!(pg_res.ok(), "pg socket connect failed: {}", pg_res.stderr());
    assert!(pg_res.stdout().contains("CONNECTED"));

    // 3. Verify spawned container on `--internal` network CANNOT reach the public internet!
    let cid_out = std::process::Command::new(docker.path())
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
    let pg_cid = String::from_utf8_lossy(&cid_out.stdout).trim().to_string();
    assert!(!pg_cid.is_empty(), "postgres cid missing");
    let egress = std::process::Command::new(docker.path())
        .args([
            "exec",
            &pg_cid,
            "sh",
            "-c",
            "timeout 2 sh -c 'cat </dev/null >/dev/tcp/1.1.1.1/80' 2>&1 || echo BLOCKED",
        ])
        .output()
        .unwrap();
    let egress_out = String::from_utf8_lossy(&egress.stdout);
    assert!(
        egress_out.contains("BLOCKED"),
        "expected outbound egress blocked on --internal stdio-mux network, got: {egress_out}"
    );

    let _ = runner.release();
    assert!(spawns.teardown(), "stdio mux teardown must succeed cleanly");

    // 4. Verify ZERO containers (including tunnel!) and ZERO networks remain for this run_id!
    let left_c = std::process::Command::new(docker.path())
        .args([
            "ps",
            "-aq",
            "--filter",
            &format!("label=pdd.run_id={run_id}"),
        ])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&left_c.stdout).trim().is_empty(),
        "leaked containers after stdio-mux teardown: {}",
        String::from_utf8_lossy(&left_c.stdout)
    );
    let left_n = std::process::Command::new(docker.path())
        .args([
            "network",
            "ls",
            "-q",
            "--filter",
            &format!("name={internal_net}"),
        ])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&left_n.stdout).trim().is_empty(),
        "leaked internal network after stdio-mux teardown: {}",
        String::from_utf8_lossy(&left_n.stdout)
    );
}

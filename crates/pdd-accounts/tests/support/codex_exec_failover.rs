//! Unit and integration tests for issue #4089:
//! - Non-interactive `pdd codex exec` failure classification (`shared_account_inactive`,
//!   `workspace_routing_failed`, `workspace_out_of_credits`, `quota_exhausted`, `auth_failure`)
//! - Immediate stale `lease.json` eviction and `all_cooling` fail-fast without dead-lease retries
//! - Cloud usage-report depletion on out-of-credits using the exact 5-field wire schema
//! - Bounded failover rotation with `skip_account_ids` and piped stdin replay
//! - Pinned `--account` no-rotation guard and partial-output (`stdout` / `-o`) no-rerun guard

use pdd_accounts::cloud::classify::{classify_codex_exec_failure_stderr, CodexExecFailureKind};
use pdd_accounts::wrappers::codex::shared_codex_runtime_dir_path;
use pdd_accounts::wrappers::codex_exec::{exec_expects_stdin, resolve_codex_exec_output_file};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, Mutex,
};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct RecordedLeaseCall {
    preferred_label: Option<String>,
    skip_ids: Vec<String>,
}

#[derive(Debug, Clone)]
struct RecordedUsageReport {
    account_id: String,
    body: Value,
}

struct MockCloudState {
    accounts: Vec<Value>,
    cooling_ids: BTreeSet<String>,
    force_all_cooling: bool,
    lease_calls: Vec<RecordedLeaseCall>,
    released_leases: Vec<String>,
    usage_reports: Vec<RecordedUsageReport>,
    next_lease_num: usize,
}

struct MockCloudServer {
    origin: String,
    state: Arc<Mutex<MockCloudState>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockCloudServer {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://127.0.0.1:{port}");
        let state = Arc::new(Mutex::new(MockCloudState {
            accounts,
            cooling_ids: BTreeSet::new(),
            force_all_cooling: false,
            lease_calls: Vec::new(),
            released_leases: Vec::new(),
            usage_reports: Vec::new(),
            next_lease_num: 1,
        }));
        let stop = Arc::new(AtomicBool::new(false));
        let st_c = Arc::clone(&state);
        let stop_c = Arc::clone(&stop);
        let orig_c = origin.clone();

        let handle = thread::spawn(move || {
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
                        handle_http(&mut stream, &st_c, &orig_c);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            origin,
            state,
            stop,
            handle: Some(handle),
        }
    }

    fn set_force_all_cooling(&self, value: bool) {
        self.state.lock().unwrap().force_all_cooling = value;
    }

    fn lease_calls(&self) -> Vec<RecordedLeaseCall> {
        self.state.lock().unwrap().lease_calls.clone()
    }

    fn released_leases(&self) -> Vec<String> {
        self.state.lock().unwrap().released_leases.clone()
    }

    fn usage_reports(&self) -> Vec<RecordedUsageReport> {
        self.state.lock().unwrap().usage_reports.clone()
    }

    fn is_cooling(&self, account_id: &str) -> bool {
        self.state.lock().unwrap().cooling_ids.contains(account_id)
    }
}

impl Drop for MockCloudServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn handle_http(
    stream: &mut std::net::TcpStream,
    st_lock: &Arc<Mutex<MockCloudState>>,
    origin: &str,
) {
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut line = String::new();
    if reader.read_line(&mut line).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = line.split_whitespace().collect();
    if parts.len() < 2 {
        return;
    }
    let method = parts[0];
    let path = parts[1];
    let mut clen = 0usize;
    loop {
        let mut h = String::new();
        if reader.read_line(&mut h).unwrap_or(0) == 0 {
            break;
        }
        let t = h.trim();
        if t.is_empty() {
            break;
        }
        if let Some((k, v)) = t.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                clen = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let body = if clen > 0 {
        let mut buf = vec![0u8; clen];
        let _ = reader.read_exact(&mut buf);
        serde_json::from_slice::<Value>(&buf).ok()
    } else {
        None
    };

    let (status, resp_val) = {
        let mut st = st_lock.lock().unwrap();
        let base_path = path.split('?').next().unwrap_or(path);
        if method == "POST" && base_path == "/v1/accounts/lease" {
            let b = body.unwrap_or_else(|| json!({}));
            let preferred = b
                .get("preferred_label")
                .and_then(Value::as_str)
                .map(String::from);
            let skip_ids: Vec<String> = b
                .get("skip_account_ids")
                .and_then(Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect()
                })
                .unwrap_or_default();
            st.lease_calls.push(RecordedLeaseCall {
                preferred_label: preferred.clone(),
                skip_ids: skip_ids.clone(),
            });

            if st.force_all_cooling {
                (
                    200,
                    json!({ "state": "all_cooling", "wake_at": "2030-01-01T12:00:00.000Z" }),
                )
            } else {
                let picked = if let Some(ref pref) = preferred {
                    st.accounts
                        .iter()
                        .find(|a| a.get("label").and_then(Value::as_str) == Some(pref.as_str()))
                } else {
                    st.accounts.iter().find(|a| {
                        let id = a.get("account_id").and_then(Value::as_str).unwrap_or("");
                        !skip_ids.iter().any(|s| s == id) && !st.cooling_ids.contains(id)
                    })
                };
                if let Some(acc) = picked.cloned() {
                    let lid = format!("lse_{}", st.next_lease_num);
                    st.next_lease_num += 1;
                    let label = acc.get("label").and_then(Value::as_str).unwrap_or("acc");
                    (
                        200,
                        json!({
                            "state": "leased",
                            "account": acc,
                            "lease": {
                                "lease_id": lid,
                                "delivery_mode": "gateway_grant",
                                "codex_gateway_token": format!("pddg_{lid}_{label}_cx"),
                                "codex_gateway_url": format!("{origin}/v1/accounts/codex-gateway/{lid}"),
                                "codex_backend_api_url": format!("{origin}/v1/accounts/codex-gateway/backend-api"),
                                "expires_at": "2030-01-01T23:59:59.000Z",
                                "auto_rotate": preferred.is_none(),
                                "plan_type": "team",
                            }
                        }),
                    )
                } else {
                    (
                        200,
                        json!({ "state": "all_cooling", "wake_at": "2030-01-01T12:00:00.000Z" }),
                    )
                }
            }
        } else if method == "POST"
            && base_path.starts_with("/v1/accounts/leases/")
            && base_path.ends_with("/release")
        {
            let lid = base_path
                .trim_start_matches("/v1/accounts/leases/")
                .trim_end_matches("/release")
                .to_string();
            st.released_leases.push(lid);
            (200, json!({ "released": true }))
        } else if method == "POST"
            && base_path.starts_with("/v1/accounts/")
            && base_path.ends_with("/usage-report")
        {
            let acc_id = base_path
                .trim_start_matches("/v1/accounts/")
                .trim_end_matches("/usage-report")
                .to_string();
            let report_body = body.unwrap_or_else(|| json!({}));
            if report_body.get("limit_reached").and_then(Value::as_bool) == Some(true) {
                st.cooling_ids.insert(acc_id.clone());
            }
            st.usage_reports.push(RecordedUsageReport {
                account_id: acc_id,
                body: report_body,
            });
            (200, json!({ "ok": true }))
        } else {
            (404, json!({ "detail": "not found" }))
        }
    };

    let s = serde_json::to_string(&resp_val).unwrap();
    let resp = format!(
        "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{s}",
        s.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

fn write_script(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, content).unwrap();
    #[cfg(unix)]
    fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    p
}

fn setup_env(
    home: &Path,
    state: &Path,
    rt_root: &Path,
    origin: &str,
    fake_codex: &Path,
) -> BTreeMap<String, String> {
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(state).unwrap();
    fs::create_dir_all(rt_root).unwrap();
    #[cfg(unix)]
    fs::set_permissions(rt_root, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(home.join(".codex/config.toml"), "model = \"gpt-5\"\n").unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_CODEX_RUNTIME_ROOT".to_string(),
        rt_root.to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), origin.to_string());
    env.insert("PDD_TOKEN".to_string(), "ghp_test_token_value".to_string());
    env.insert(
        "PDD_CODEX_BIN".to_string(),
        fake_codex.to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );
    env
}

fn seed_cached_shared_lease(
    env: &BTreeMap<String, String>,
    origin: &str,
    lease_id: &str,
    account_id: &str,
    label: &str,
    live_pid: Option<u32>,
) -> PathBuf {
    let shared_dir = shared_codex_runtime_dir_path(env, None, None);
    let pids_dir = shared_dir.join("pids");
    fs::create_dir_all(&pids_dir).unwrap();
    #[cfg(unix)]
    {
        fs::set_permissions(&shared_dir, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&pids_dir, fs::Permissions::from_mode(0o700)).unwrap();
    }
    if let Some(pid) = live_pid {
        fs::write(
            pids_dir.join(pid.to_string()),
            json!({ "pid": pid, "started_at": "2026-01-01T00:00:00.000Z" }).to_string(),
        )
        .unwrap();
    }
    let grant = format!("pddg_{lease_id}_{label}_cx");
    fs::write(
        shared_dir.join("auth.json"),
        json!({ "tokens": { "access_token": grant, "refresh_token": "" } }).to_string(),
    )
    .unwrap();
    fs::write(
        shared_dir.join("lease.json"),
        json!({
            "lease_id": lease_id,
            "account_id": account_id,
            "label": label,
            "backend_api_url": format!("{origin}/v1/accounts/codex-gateway/backend-api"),
            "native_backend_api": true,
            "expires_at": "2030-01-01T23:59:59.000Z",
            "delivery_mode": "gateway_grant",
            "auto_rotate": true,
            "obtained_at": "2026-01-01T00:00:00.000Z",
            "last_heartbeat_at": "2026-01-01T00:00:00.000Z",
        })
        .to_string(),
    )
    .unwrap();
    shared_dir
}

#[test]
fn unit_codex_exec_classifier_and_arg_helpers() {
    let m1 = classify_codex_exec_failure_stderr(
        "HTTP 403 Forbidden: Shared account is not active\nERROR: workspace routing discovery failed\n",
    )
    .expect("should classify shared account inactive");
    assert_eq!(m1.kind, CodexExecFailureKind::SharedAccountInactive);
    assert_eq!(m1.code(), "shared_account_inactive");

    let m2 = classify_codex_exec_failure_stderr(
        "test foo ... FAILED\n\x1b[31mERROR: workspace routing discovery failed\x1b[0m\n",
    )
    .expect("should classify routing discovery failure despite earlier test line");
    assert_eq!(m2.kind, CodexExecFailureKind::WorkspaceRoutingFailed);
    assert_eq!(m2.code(), "workspace_routing_failed");

    let m3 = classify_codex_exec_failure_stderr(
        "ERROR: Your workspace is out of credits. Add credits to continue.\n",
    )
    .expect("should classify workspace out of credits");
    assert_eq!(m3.kind, CodexExecFailureKind::WorkspaceOutOfCredits);
    assert_eq!(m3.code(), "workspace_out_of_credits");
    assert!(m3.kind.should_report_usage());

    let m4 = classify_codex_exec_failure_stderr("ERROR: You hit your usage limit\n")
        .expect("should classify hard quota exhaustion");
    assert_eq!(m4.kind, CodexExecFailureKind::QuotaExhausted);
    assert!(m4.kind.should_report_usage());

    assert!(classify_codex_exec_failure_stderr(
        "HTTP 503 {\n\"error\": {\"code\": \"agy_oauth_invalid_grant\"}\n}"
    )
    .is_none());
    assert_eq!(
        classify_codex_exec_failure_stderr(
            "HTTP 403 {\n\"error\": {\"code\": \"agy_oauth_invalid_grant\"}\n}"
        )
        .unwrap()
        .code(),
        "reauth_required"
    );

    let m5 = classify_codex_exec_failure_stderr("ERROR: token_revoked\n")
        .expect("should classify explicit reauth");
    assert_eq!(m5.kind, CodexExecFailureKind::AuthFailure);
    assert_eq!(m5.code(), "reauth_required");

    // Test-diagnostic single line must not trigger false positives.
    assert!(classify_codex_exec_failure_stderr(
        "assertion failed: expected \"out of credits\" got \"ok\""
    )
    .is_none());

    // Output file and stdin detection helpers.
    let base = Path::new("/tmp/work");
    let args: Vec<String> = ["exec", "-C", "sub", "-o", "reply.md", "hi"]
        .into_iter()
        .map(String::from)
        .collect();
    assert_eq!(
        resolve_codex_exec_output_file(&args, base),
        Some(PathBuf::from("/tmp/work/sub/reply.md"))
    );
    assert!(!exec_expects_stdin(&args));

    let stdin_args: Vec<String> = ["exec", "-m", "gpt-5", "-"]
        .into_iter()
        .map(String::from)
        .collect();
    assert!(exec_expects_stdin(&stdin_args));

    let bare_exec: Vec<String> = ["exec"].into_iter().map(String::from).collect();
    assert!(exec_expects_stdin(&bare_exec));
}

#[test]
fn stale_lease_403_shared_account_inactive_evicts_and_rotates_with_stdin_replay() {
    let server = MockCloudServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_b", "label": "beta", "provider": "codex", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
if grep -q "alpha" "$CODEX_HOME/auth.json" 2>/dev/null; then
  echo "HTTP 403 Forbidden: Shared account is not active" >&2
  echo "ERROR: workspace routing discovery failed" >&2
  exit 1
fi
INPUT=$(cat)
echo "ROTATED_OK:$INPUT"
exit 0
"#,
    );

    let env = setup_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    // Simulate another live process holding a stale lease for alpha.
    let shared_dir = seed_cached_shared_lease(
        &env,
        &server.origin,
        "lse_stale_a",
        "acc_a",
        "alpha",
        Some(std::process::id()),
    );

    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    let mut child = Command::new(pdd_codex_bin)
        .args(["exec", "-"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"review this patch\n")
        .unwrap();
    let out = child.wait_with_output().unwrap();

    assert_eq!(
        out.status.code(),
        Some(0),
        "expected rotation to healthy seat beta to succeed"
    );
    let stdout_str = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout_str.contains("ROTATED_OK:review this patch"),
        "expected piped stdin to be replayed to rotated seat"
    );

    let lease_calls = server.lease_calls();
    assert_eq!(lease_calls.len(), 1, "expected 1 fresh rotation lease call");
    assert!(
        lease_calls[0].skip_ids.contains(&"acc_a".to_string()),
        "expected rotation lease request to skip failed acc_a"
    );
    assert!(
        server
            .released_leases()
            .contains(&"lse_stale_a".to_string()),
        "expected dead cached lease to be released"
    );
    assert!(
        server.usage_reports().is_empty(),
        "shared_account_inactive must not report fake quota exhaustion"
    );

    // Cached lease.json should now hold beta (lse_1), never lse_stale_a.
    let lease_after: Value =
        serde_json::from_str(&fs::read_to_string(shared_dir.join("lease.json")).unwrap()).unwrap();
    assert_eq!(lease_after["account_id"], "acc_b");
    assert_eq!(lease_after["lease_id"], "lse_1");
}

#[test]
fn workspace_routing_failed_evicts_lease_and_subsequent_run_hits_all_cooling_fail_fast() {
    let server = MockCloudServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
    ]);
    server.set_force_all_cooling(true);

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    let counter_file = tmp.path().join("codex-runs.log");

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        &format!(
            r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
echo run >> "{}"
echo "ERROR: workspace routing discovery failed" >&2
exit 1
"#,
            counter_file.display()
        ),
    );

    let env = setup_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    // Keep another live PID registered so release_shared_codex_session alone would NOT unlink lease.json.
    let shared_dir = seed_cached_shared_lease(
        &env,
        &server.origin,
        "lse_dead_routing",
        "acc_a",
        "alpha",
        Some(std::process::id()),
    );

    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    let run1 = Command::new(pdd_codex_bin)
        .args(["exec", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run1.status.code(), Some(1));
    let err1 = String::from_utf8_lossy(&run1.stderr);
    assert!(
        err1.contains("pdd-codex:")
            && err1.contains("all_cooling")
            && err1.contains("workspace_routing_failed"),
        "expected structured all_cooling + workspace_routing_failed error on first run"
    );
    assert!(
        !shared_dir.join("lease.json").exists(),
        "dead cached lease.json must be evicted immediately"
    );
    assert!(
        !shared_dir.join("auth.json").exists(),
        "dead cached auth.json must be evicted immediately"
    );
    assert_eq!(
        fs::read_to_string(&counter_file).unwrap().lines().count(),
        1
    );

    // Second invocation must fail fast via lease_cloud_account without invoking codex at all!
    let run2 = Command::new(pdd_codex_bin)
        .args(["exec", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run2.status.code(), Some(1));
    let err2 = String::from_utf8_lossy(&run2.stderr);
    assert!(
        err2.contains("pdd-codex:")
            && err2.contains("all_cooling")
            && err2.contains("All shared Codex accounts are cooling"),
        "expected immediate all_cooling fail-fast on second run"
    );
    assert_eq!(
        fs::read_to_string(&counter_file).unwrap().lines().count(),
        1,
        "second run must perform zero codex invocations against dead lease"
    );
}

#[test]
fn orphaned_lease_without_live_pids_is_never_reused_and_fails_fast_on_all_cooling() {
    let server = MockCloudServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
    ]);
    server.set_force_all_cooling(true);

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    let counter_file = tmp.path().join("codex-runs.log");

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        &format!(
            r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
echo run >> "{}"
exit 1
"#,
            counter_file.display()
        ),
    );

    let env = setup_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    // No live PID in pids/ -> orphaned lease from a crashed process.
    let shared_dir =
        seed_cached_shared_lease(&env, &server.origin, "lse_orphan", "acc_a", "alpha", None);

    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    let run = Command::new(pdd_codex_bin)
        .args(["exec", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(1));
    let err = String::from_utf8_lossy(&run.stderr);
    assert!(
        err.contains("pdd-codex:") && err.contains("all_cooling"),
        "expected structured all_cooling error for orphaned lease"
    );
    assert!(
        !counter_file.exists(),
        "orphaned lease must never spawn codex when pool is cooling"
    );
    assert!(
        !shared_dir.join("lease.json").exists(),
        "orphaned stale lease.json must be cleaned up on all_cooling"
    );
}

#[test]
fn workspace_out_of_credits_reports_depletion_evicts_and_rotates_or_emits_structured_error() {
    // Part A: Seat A out of credits -> reports depletion -> rotates to ready Seat B -> exit 0.
    let server = MockCloudServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_b", "label": "beta", "provider": "codex", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
if grep -q "alpha" "$CODEX_HOME/auth.json" 2>/dev/null; then
  echo "ERROR: Your workspace is out of credits. Add credits to continue." >&2
  exit 1
fi
echo "SUCCESS_ON_BETA"
exit 0
"#,
    );

    let env = setup_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");

    let run = Command::new(pdd_codex_bin)
        .args(["exec", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&run.stdout).contains("SUCCESS_ON_BETA"));

    {
        let usage_reports = server.usage_reports();
        assert_eq!(usage_reports.len(), 1, "expected 1 usage-report call");
        assert_eq!(usage_reports[0].account_id, "acc_a");
        let rep = usage_reports[0].body.as_object().unwrap();
        assert_eq!(
            rep.len(),
            5,
            "usage-report must match exact 5-field wire schema"
        );
        assert_eq!(rep["five_hour_used_percent"], json!(100));
        assert_eq!(rep["weekly_used_percent"], json!(0));
        assert_eq!(rep["limit_reached"], json!(true));
        assert!(rep["five_hour_reset_at"].is_string());
        assert!(rep["weekly_reset_at"].is_null());

        let lease_calls = server.lease_calls();
        assert_eq!(lease_calls.len(), 2);
        assert!(lease_calls[1].skip_ids.contains(&"acc_a".to_string()));
    }

    // Part B: Only Seat A exists -> out of credits -> reports depletion -> all_cooling structured error.
    let server_single = MockCloudServer::start(vec![
        json!({ "account_id": "acc_only", "label": "alpha", "provider": "codex", "state": "ready" }),
    ]);
    let tmp_b = tempdir().unwrap();
    let env_b = setup_env(
        &tmp_b.path().join("home"),
        &tmp_b.path().join("state"),
        &tmp_b.path().join("rt"),
        &server_single.origin,
        &fake_codex,
    );
    let run_b = Command::new(pdd_codex_bin)
        .args(["exec", "hello"])
        .current_dir(tmp_b.path())
        .env_clear()
        .envs(&env_b)
        .output()
        .unwrap();
    assert_eq!(run_b.status.code(), Some(1));
    let err_b = String::from_utf8_lossy(&run_b.stderr);
    assert!(
        err_b.contains("pdd-codex:")
            && err_b.contains("all_cooling")
            && err_b.contains("workspace_out_of_credits"),
        "expected structured all_cooling + workspace_out_of_credits error when no seat remains"
    );
    let usage_reports_b = server_single.usage_reports();
    assert_eq!(usage_reports_b.len(), 1);
    assert_eq!(usage_reports_b[0].account_id, "acc_only");
    assert!(server_single.is_cooling("acc_only"));
}

#[test]
fn pinned_account_does_not_rotate_but_evicts_reports_and_emits_structured_error() {
    let server = MockCloudServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_b", "label": "beta", "provider": "codex", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
echo "ERROR: Your workspace is out of credits. Add credits to continue." >&2
exit 1
"#,
    );

    let env = setup_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");

    let run = Command::new(pdd_codex_bin)
        .args(["--account", "alpha", "exec", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(1));
    let err = String::from_utf8_lossy(&run.stderr);
    assert!(
        err.contains("pdd-codex:")
            && err.contains("workspace_out_of_credits")
            && err.contains("--account is pinned"),
        "expected structured pinned error without rotation"
    );

    let lease_calls = server.lease_calls();
    assert_eq!(
        lease_calls.len(),
        1,
        "pinned --account must never lease a second account"
    );
    assert_eq!(lease_calls[0].preferred_label.as_deref(), Some("alpha"));
    let usage_reports = server.usage_reports();
    assert_eq!(usage_reports.len(), 1);
    assert_eq!(usage_reports[0].account_id, "acc_a");
    assert_eq!(server.released_leases(), vec!["lse_1"]);

    // Verify pinned slot cleaned up auth.json and lease.json while preserving the stable sessions symlink.
    let pin_dirs: Vec<_> = fs::read_dir(&rt_root)
        .unwrap()
        .flatten()
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with("pdd-codex-pin-")
        })
        .collect();
    assert_eq!(
        pin_dirs.len(),
        1,
        "stable pinned slot dir should persist for sessions symlink"
    );
    let slot = pin_dirs[0].path();
    assert!(
        !slot.join("auth.json").exists(),
        "pinned auth.json must be unlinked on exit"
    );
    assert!(
        !slot.join("lease.json").exists(),
        "pinned lease.json must be unlinked on exit"
    );
    assert!(
        fs::symlink_metadata(slot.join("sessions")).is_ok_and(|m| m.file_type().is_symlink()),
        "pinned sessions symlink must stay intact on exit"
    );
}

#[test]
fn wrapped_codex_exec_keeps_status_and_multiline_rejection_body_together() {
    use pdd_accounts::cloud::state::read_cloud_accounts_state;

    for (status, explicit_rejection) in [(503, false), (429, false), (403, true)] {
        let server = MockCloudServer::start(vec![
            json!({"account_id":"acc_a", "label":"alpha", "provider":"codex", "state":"ready"}),
        ]);
        let tmp = tempdir().unwrap();
        let script = format!(
            r#"#!/bin/sh
if [ "$1" = "app-server" ]; then
    exit 0
fi
printf '%s\n' 'HTTP {status}' '{{"error":{{"code":"agy_oauth_invalid_grant"}}}}' >&2
exit 1
"#
        );
        let fake = write_script(tmp.path(), "fake-codex", &script);
        let env = setup_env(
            &tmp.path().join("home"),
            &tmp.path().join("state"),
            &tmp.path().join("rt"),
            &server.origin,
            &fake,
        );
        let run = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
            .args(["--account", "alpha", "exec", "hello"])
            .current_dir(tmp.path())
            .env_clear()
            .envs(&env)
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(1), "HTTP {status}");
        let output = String::from_utf8_lossy(&run.stderr);
        assert!(output.contains(&format!("HTTP {status}\n{{")));
        assert_eq!(
            output.contains("pdd-codex: [reauth_required]"),
            explicit_rejection,
            "HTTP {status}"
        );
        assert_eq!(
            read_cloud_accounts_state(&env)
                .reauth()
                .contains_key("acc_a"),
            explicit_rejection,
            "HTTP {status}"
        );
    }
}

#[test]
fn failure_after_stdout_or_output_file_does_not_rerun_but_still_evicts_lease() {
    let server = MockCloudServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_b", "label": "beta", "provider": "codex", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    let counter_file = tmp.path().join("runs.log");

    // Part A: stdout produced before out-of-credits failure.
    let stdout_then_fail = write_script(
        tmp.path(),
        "codex-stdout-fail",
        &format!(
            r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
echo run >> "{}"
echo "PARTIAL_USER_OUTPUT"
echo "ERROR: Your workspace is out of credits. Add credits to continue." >&2
exit 1
"#,
            counter_file.display()
        ),
    );

    let env = setup_env(&home, &state, &rt_root, &server.origin, &stdout_then_fail);
    let shared_dir = seed_cached_shared_lease(
        &env,
        &server.origin,
        "lse_partial_stdout",
        "acc_a",
        "alpha",
        Some(std::process::id()),
    );
    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");

    let run_a = Command::new(pdd_codex_bin)
        .args(["exec", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run_a.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&run_a.stdout).contains("PARTIAL_USER_OUTPUT"));
    let err_a = String::from_utf8_lossy(&run_a.stderr);
    assert!(
        err_a.contains("pdd-codex:")
            && err_a.contains("workspace_out_of_credits")
            && err_a.contains("after producing output"),
        "expected structured partial-output error"
    );
    assert_eq!(
        fs::read_to_string(&counter_file).unwrap().lines().count(),
        1,
        "must not re-run after stdout output was already emitted"
    );
    assert!(
        !shared_dir.join("lease.json").exists(),
        "lease.json must still be evicted after partial-output failure"
    );
    assert_eq!(server.usage_reports().len(), 1);

    // Part B: -o output file written before workspace_routing_failed (with 0 stdout).
    let out_file = tmp.path().join("last-message.txt");
    let outfile_counter = tmp.path().join("runs-outfile.log");
    let outfile_then_fail = write_script(
        tmp.path(),
        "codex-outfile-fail",
        &format!(
            r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
echo run >> "{}"
echo "WRITTEN_TO_OUTFILE" > "{}"
echo "ERROR: workspace routing discovery failed" >&2
exit 1
"#,
            outfile_counter.display(),
            out_file.display()
        ),
    );
    let mut env_b = env.clone();
    env_b.insert(
        "PDD_CODEX_BIN".to_string(),
        outfile_then_fail.to_string_lossy().into_owned(),
    );
    let shared_dir_b = seed_cached_shared_lease(
        &env_b,
        &server.origin,
        "lse_partial_outfile",
        "acc_a",
        "alpha",
        Some(std::process::id()),
    );

    let run_b = Command::new(pdd_codex_bin)
        .args(["exec", "-o", &out_file.to_string_lossy(), "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env_b)
        .output()
        .unwrap();
    assert_eq!(run_b.status.code(), Some(1));
    assert!(run_b.stdout.is_empty());
    let err_b = String::from_utf8_lossy(&run_b.stderr);
    assert!(
        err_b.contains("pdd-codex:")
            && err_b.contains("workspace_routing_failed")
            && err_b.contains("after producing output"),
        "expected structured partial-output error when -o file was written"
    );
    assert_eq!(
        fs::read_to_string(&outfile_counter)
            .unwrap()
            .lines()
            .count(),
        1,
        "must not re-run after -o output file was written"
    );
    assert!(
        !shared_dir_b.join("lease.json").exists(),
        "lease.json must still be evicted after -o partial-output failure"
    );
}

#[test]
fn bounded_rotation_caps_at_three_fresh_attempts_and_handles_exec_alias() {
    let server = MockCloudServer::start(vec![
        json!({ "account_id": "acc_1", "label": "seat1", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_2", "label": "seat2", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_3", "label": "seat3", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_4", "label": "seat4", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_5", "label": "seat5", "provider": "codex", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    let counter_file = tmp.path().join("bounded-runs.log");

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        &format!(
            r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
echo run >> "{}"
echo "HTTP 403 Shared account is not active" >&2
exit 1
"#,
            counter_file.display()
        ),
    );

    let env = setup_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");

    // Uses short alias `e` for `exec`.
    let run = Command::new(pdd_codex_bin)
        .args(["e", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(1));
    let err = String::from_utf8_lossy(&run.stderr);
    assert!(
        err.contains("pdd-codex:")
            && err.contains("shared_account_inactive")
            && err.contains("exhausted after 4 attempts"),
        "expected bounded failover exhaustion error after 4 total attempts"
    );
    assert_eq!(
        fs::read_to_string(&counter_file).unwrap().lines().count(),
        4,
        "1 initial + 3 bounded rotations = 4 attempts max"
    );
    assert_eq!(server.lease_calls().len(), 4);
}

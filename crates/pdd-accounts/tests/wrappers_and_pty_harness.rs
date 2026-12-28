//! Comprehensive native Rust tests for `pdd-codex`, `pdd-claude`, `pdd accounts codex`,
//! and the 13-check interactive POSIX PTY & forced-rotation verification harness
//! (porting `test/pdd-codex.test.mjs`, `test/pdd-claude.test.mjs`, and `scripts/verify-accounts-pty.mjs`)
//! with 100% pure Rust PTY (`core::pty::PtyHandle`, ZERO Python/Node runtime delegation).

use pdd_accounts::cli::auto_switch::run_auto_command;
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::core::pty::PtyHandle;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, Mutex,
};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[path = "../../test-support/executable.rs"]
mod test_executable;

#[derive(Debug, Clone)]
struct LeaseCall {
    provider: String,
    preferred_label: Option<String>,
    auto_rotate: Option<bool>,
    skip_ids: Vec<String>,
}

struct MockWrapperServerState {
    lease_calls: Vec<LeaseCall>,
    released_leases: Vec<String>,
    usage_reports: Vec<String>,
    accounts: Vec<Value>,
    fail_lease_status: Option<u16>,
    fail_lease_body: Option<Value>,
    next_lease_num: usize,
}

struct MockWrapperServer {
    origin: String,
    state: Arc<Mutex<MockWrapperServerState>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockWrapperServer {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://127.0.0.1:{port}");
        let state = Arc::new(Mutex::new(MockWrapperServerState {
            lease_calls: Vec::new(),
            released_leases: Vec::new(),
            usage_reports: Vec::new(),
            accounts,
            fail_lease_status: None,
            fail_lease_body: None,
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
                        handle_wrapper_http(&mut stream, &st_c, &orig_c);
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
}

impl Drop for MockWrapperServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn handle_wrapper_http(
    stream: &mut std::net::TcpStream,
    st_lock: &Arc<Mutex<MockWrapperServerState>>,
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
        if method == "GET" && base_path == "/v1/accounts" {
            (
                200,
                json!({ "accounts": st.accounts, "pending_invites": [] }),
            )
        } else if method == "POST" && base_path == "/v1/accounts/lease" {
            let b = body.unwrap_or_else(|| json!({}));
            let provider = b.get("provider").and_then(Value::as_str).unwrap_or("codex");
            let preferred = b
                .get("preferred_label")
                .and_then(Value::as_str)
                .map(String::from);
            let auto_rotate = b.get("auto_rotate").and_then(Value::as_bool);
            let skip_ids: Vec<String> = b
                .get("skip_account_ids")
                .and_then(Value::as_array)
                .map(|a| {
                    a.iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect()
                })
                .unwrap_or_default();
            st.lease_calls.push(LeaseCall {
                provider: provider.to_string(),
                preferred_label: preferred.clone(),
                auto_rotate,
                skip_ids: skip_ids.clone(),
            });

            if let Some(code) = st.fail_lease_status {
                (
                    code,
                    st.fail_lease_body
                        .clone()
                        .unwrap_or_else(|| json!({ "detail": "cloud unavailable" })),
                )
            } else {
                let picked = if let Some(ref pref) = preferred {
                    st.accounts.iter().find(|a| {
                        a.get("provider").and_then(Value::as_str) == Some(provider)
                            && a.get("label").and_then(Value::as_str) == Some(pref.as_str())
                    })
                } else {
                    st.accounts.iter().find(|a| {
                        a.get("provider").and_then(Value::as_str) == Some(provider)
                            && a.get("account_id")
                                .and_then(Value::as_str)
                                .is_some_and(|id| !skip_ids.iter().any(|s| s == id))
                    })
                };
                if let Some(acc) = picked.cloned() {
                    let lid = format!("lse_{}", st.next_lease_num);
                    st.next_lease_num += 1;
                    let acc_label = acc.get("label").and_then(Value::as_str).unwrap_or("acc");
                    let lease = if provider == "claude" {
                        json!({
                            "lease_id": lid,
                            "delivery_mode": "gateway_grant",
                            "claude_oauth_token": format!("pddg_{lid}_{acc_label}_cl"),
                            "anthropic_base_url": format!("{origin}/v1/accounts/claude-gateway"),
                            "expires_at": "2030-01-01T23:59:59.000Z",
                            "auto_rotate": auto_rotate.unwrap_or(true),
                        })
                    } else {
                        json!({
                            "lease_id": lid,
                            "delivery_mode": "gateway_grant",
                            "codex_gateway_token": format!("pddg_{lid}_{acc_label}_cx"),
                            "codex_gateway_url": format!("{origin}/v1/codex-gateway/{lid}"),
                            "codex_backend_api_url": format!("{origin}/v1/codex-gateway/backend-api"),
                            "expires_at": "2030-01-01T23:59:59.000Z",
                            "auto_rotate": auto_rotate.unwrap_or(true),
                            "plan_type": "pro",
                        })
                    };
                    (
                        200,
                        json!({ "state": "leased", "account": acc, "lease": lease }),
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
            && base_path.starts_with("/v1/accounts/leases/")
            && base_path.ends_with("/heartbeat")
        {
            (200, json!({ "expires_at": "2030-01-02T00:00:00.000Z" }))
        } else if method == "POST" && base_path.ends_with("/usage-report") {
            st.usage_reports.push(base_path.to_string());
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
    test_executable::write_executable(&p, content, 0o755);
    p
}

fn exit_status_code(st: std::process::ExitStatus) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    st.code()
        .unwrap_or_else(|| st.signal().map(|s| 128 + s).unwrap_or(1))
}

/// RAII guard over `PtyHandle` that provides bounded exit waits and guarantees child process
/// group cleanup (`SIGTERM` -> `SIGKILL` + reap) on timeout or test panic so a PTY child can
/// never orphan or wedge CI until job timeout.
struct GuardedPty {
    pty: PtyHandle,
    exit_code: Option<i32>,
}

impl GuardedPty {
    fn spawn(
        command: &str,
        args: &[String],
        cwd: &Path,
        env: &BTreeMap<String, String>,
        rows: u16,
        cols: u16,
    ) -> std::io::Result<Self> {
        Ok(Self {
            pty: PtyHandle::spawn(command, args, cwd, env, rows, cols)?,
            exit_code: None,
        })
    }

    fn write_all(&self, data: &[u8]) -> std::io::Result<()> {
        self.pty.write_all(data)
    }

    fn resize(&self, rows: u16, cols: u16) {
        self.pty.resize(rows, cols);
    }

    fn drain_buffered(&self, acc: &mut String, needle: Option<&str>) {
        for _ in 0..16 {
            match self.pty.read_available(20) {
                Ok(bytes) if !bytes.is_empty() => {
                    acc.push_str(&String::from_utf8_lossy(&bytes));
                    if needle.is_some_and(|n| acc.contains(n)) {
                        return;
                    }
                }
                _ => break,
            }
        }
    }

    fn read_until(&mut self, needle: &str, timeout_ms: u64) -> String {
        let deadline = Instant::now() + Duration::from_millis(timeout_ms);
        let mut acc = String::new();
        while Instant::now() < deadline {
            let step_start = Instant::now();
            if let Ok(bytes) = self.pty.read_available(50) {
                if !bytes.is_empty() {
                    acc.push_str(&String::from_utf8_lossy(&bytes));
                    if acc.contains(needle) {
                        return acc;
                    }
                    continue;
                }
            }
            if self.exit_code.is_none() {
                if let Ok(Some(st)) = self.pty.try_wait() {
                    self.exit_code = Some(exit_status_code(st));
                    self.drain_buffered(&mut acc, Some(needle));
                    return acc;
                }
            } else {
                self.drain_buffered(&mut acc, Some(needle));
                return acc;
            }
            if step_start.elapsed() < Duration::from_millis(10) {
                thread::sleep(Duration::from_millis(10));
            }
        }
        acc
    }

    fn wait_exit_timeout(&mut self, timeout: Duration) -> Result<(i32, String), String> {
        let mut trailing = String::new();
        if let Some(code) = self.exit_code {
            self.drain_buffered(&mut trailing, None);
            return Ok((code, trailing));
        }
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            let step_start = Instant::now();
            if let Ok(bytes) = self.pty.read_available(25) {
                if !bytes.is_empty() {
                    trailing.push_str(&String::from_utf8_lossy(&bytes));
                }
            }
            match self.pty.try_wait() {
                Ok(Some(st)) => {
                    let code = exit_status_code(st);
                    self.exit_code = Some(code);
                    self.drain_buffered(&mut trailing, None);
                    return Ok((code, trailing));
                }
                Ok(None) => {
                    if step_start.elapsed() < Duration::from_millis(10) {
                        thread::sleep(Duration::from_millis(10));
                    }
                }
                Err(err) => {
                    self.terminate_and_reap(&mut trailing);
                    return Err(format!(
                        "try_wait failed for PTY child (pid={}): {err}; trailing_output={trailing:?}",
                        self.pty.child_pid()
                    ));
                }
            }
        }
        self.terminate_and_reap(&mut trailing);
        Err(format!(
            "timed out after {timeout:?} waiting for PTY child (pid={}) to exit; trailing_output={trailing:?}",
            self.pty.child_pid()
        ))
    }

    fn terminate_and_reap(&mut self, captured: &mut String) {
        if self.exit_code.is_some() {
            return;
        }
        if let Ok(Some(st)) = self.pty.try_wait() {
            self.exit_code = Some(exit_status_code(st));
            return;
        }
        self.pty.signal_group(libc::SIGTERM);
        let term_deadline = Instant::now() + Duration::from_millis(500);
        while Instant::now() < term_deadline {
            if let Ok(bytes) = self.pty.read_available(20) {
                if !bytes.is_empty() {
                    captured.push_str(&String::from_utf8_lossy(&bytes));
                }
            }
            if let Ok(Some(st)) = self.pty.try_wait() {
                self.exit_code = Some(exit_status_code(st));
                return;
            }
            thread::sleep(Duration::from_millis(15));
        }
        self.pty.signal_group(libc::SIGKILL);
        let kill_deadline = Instant::now() + Duration::from_millis(1000);
        while Instant::now() < kill_deadline {
            if let Ok(Some(st)) = self.pty.try_wait() {
                self.exit_code = Some(exit_status_code(st));
                return;
            }
            thread::sleep(Duration::from_millis(15));
        }
    }
}

impl Drop for GuardedPty {
    fn drop(&mut self) {
        let mut ignored = String::new();
        self.terminate_and_reap(&mut ignored);
    }
}

struct HerdrMockAcceptor {
    received: Arc<(Mutex<Vec<String>>, std::sync::Condvar)>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl HerdrMockAcceptor {
    fn start(socket: &Path, ack_file: Option<(PathBuf, usize)>) -> Self {
        use std::os::unix::net::UnixListener;

        let listener = UnixListener::bind(socket).unwrap();
        listener.set_nonblocking(true).unwrap();
        let received = Arc::new((Mutex::new(Vec::new()), std::sync::Condvar::new()));
        let stop = Arc::new(AtomicBool::new(false));
        let received_c = Arc::clone(&received);
        let stop_c = Arc::clone(&stop);

        let handle = thread::spawn(move || {
            let mut ack_written = false;
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        // Darwin returns EINVAL when the peer already closed; the read still succeeds.
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                        let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
                        let mut line = String::new();
                        if BufReader::new(&stream).read_line(&mut line).is_ok()
                            && !line.trim().is_empty()
                        {
                            let _ = writeln!(stream, r#"{{"result":{{}}}}"#);
                            let _ = stream.flush();
                            let (lock, cvar) = &*received_c;
                            let mut guard = lock.lock().unwrap();
                            guard.push(line);
                            let count = guard.len();
                            cvar.notify_all();
                            drop(guard);
                            if !ack_written {
                                if let Some((ref ack_path, target_count)) = ack_file {
                                    if count >= target_count {
                                        let _ = fs::File::create(ack_path);
                                        ack_written = true;
                                    }
                                }
                            }
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            received,
            stop,
            handle: Some(handle),
        }
    }

    fn wait_for_len(&self, target: usize, timeout: Duration) -> Vec<String> {
        let (lock, cvar) = &*self.received;
        let deadline = Instant::now() + timeout;
        let mut guard = lock.lock().unwrap();
        while guard.len() < target {
            let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
                break;
            };
            let (g, res) = cvar.wait_timeout(guard, remaining).unwrap();
            guard = g;
            if res.timed_out() {
                break;
            }
        }
        guard.clone()
    }

    fn snapshot(&self) -> Vec<String> {
        self.received.0.lock().unwrap().clone()
    }

    fn stop_and_join(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for HerdrMockAcceptor {
    fn drop(&mut self) {
        self.stop_and_join();
    }
}

fn base_wrapper_env(home: &Path, state: &Path, origin: &str) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), origin.to_string());
    env.insert(
        "PDD_TOKEN".to_string(),
        "ghp_wrapper_secret_token".to_string(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );
    env
}

#[test]
fn pdd_codex_binary_help_passthrough_isolation_concurrency_pinning_fail_open_and_writeback() {
    let server = MockWrapperServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_b", "label": "beta", "provider": "codex", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&rt_root).unwrap();
    fs::set_permissions(&rt_root, fs::Permissions::from_mode(0o700)).unwrap();

    fs::write(
        home.join(".codex/auth.json"),
        r#"{"tokens":{"access_token":"PERSONAL_CODEX_AT","refresh_token":"PERSONAL_CODEX_RT"}}"#,
    )
    .unwrap();
    fs::write(home.join(".codex/config.toml"), "model = \"gpt-5\"\n").unwrap();

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
if [ "$1" = "--version" ]; then
  echo "codex-cli 0.99.0"
  exit 0
fi
for arg in "$@"; do
  if [ "$arg" = "--sleep" ]; then
    echo "STARTED:$CODEX_HOME"
    sleep 2
    exit 0
  fi
  if [ "$arg" = "--writeback" ]; then
    printf 'model = "gpt-5"\n\n[marketplaces.local]\nsource = "%s/plugins"\n' "$CODEX_HOME" > "$CODEX_HOME/config.toml"
    exit 0
  fi
done
echo "CODEX_HOME=$CODEX_HOME"
echo "PDD_TOKEN_LEAK=${PDD_TOKEN:-NONE}"
echo "PDD_ACCOUNTS_URL_LEAK=${PDD_ACCOUNTS_URL:-NONE}"
echo "ARGS=$*"
if [ -f "$CODEX_HOME/auth.json" ]; then
  echo "AUTH_PRESENT=1"
  cat "$CODEX_HOME/auth.json"
fi
exit 7
"#,
    );

    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    let mut env = base_wrapper_env(&home, &state, &server.origin);
    env.insert(
        "PDD_CODEX_BIN".to_string(),
        fake_codex.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_CODEX_RUNTIME_ROOT".to_string(),
        rt_root.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_CODEX_WARM_LEASE_GRACE_SECONDS".to_string(),
        "0".to_string(),
    );

    // C01a: --pdd-help exits 0 without touching Cloud
    let help = Command::new(pdd_codex_bin)
        .arg("--pdd-help")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("pdd-codex --account"));
    assert!(server.state.lock().unwrap().lease_calls.is_empty());

    // C01b: --version passes straight through with 0 Cloud calls
    let ver = Command::new(pdd_codex_bin)
        .arg("--version")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(ver.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&ver.stdout).trim(),
        "codex-cli 0.99.0"
    );
    assert!(server.state.lock().unwrap().lease_calls.is_empty());

    // C01c: Missing --account value -> exit 2
    let bad_arg = Command::new(pdd_codex_bin)
        .arg("--account")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(bad_arg.status.code(), Some(2));

    // C01d: ENOENT -> exit 127
    let mut enoent_env = env.clone();
    enoent_env.insert(
        "PDD_CODEX_BIN".to_string(),
        "/nonexistent/pdd-codex-missing-bin".to_string(),
    );
    let enoent = Command::new(pdd_codex_bin)
        .arg("--version")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&enoent_env)
        .output()
        .unwrap();
    assert_eq!(enoent.status.code(), Some(127));

    // C05 + C11: Normal execution preserves child exit code 7, strips PDD_* env, injects -c flags,
    // cleans up runtime auth.json and revokes lease on last exit, leaves personal ~/.codex/auth.json untouched!
    let run1 = Command::new(pdd_codex_bin)
        .args(["exec", "hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run1.status.code(), Some(7));
    let out1 = String::from_utf8_lossy(&run1.stdout);
    assert!(out1.contains("PDD_TOKEN_LEAK=NONE"));
    assert!(out1.contains("PDD_ACCOUNTS_URL_LEAK=NONE"));
    assert!(out1.contains("AUTH_PRESENT=1"));
    assert!(out1.contains("pddg_lse_1_alpha_cx"));
    assert!(out1.contains("chatgpt_base_url="));
    assert!(out1.contains("openai_base_url="));
    assert!(out1.contains("exec hello"));
    assert_eq!(server.state.lock().unwrap().lease_calls.len(), 1);
    assert_eq!(
        server.state.lock().unwrap().lease_calls[0].provider,
        "codex"
    );
    assert_eq!(
        server.state.lock().unwrap().lease_calls[0].auto_rotate,
        Some(true)
    );
    assert_eq!(server.state.lock().unwrap().released_leases, vec!["lse_1"]);
    // Personal ~/.codex/auth.json untouched!
    assert!(fs::read_to_string(home.join(".codex/auth.json"))
        .unwrap()
        .contains("PERSONAL_CODEX_RT"));

    // C06: Concurrent sessions share ONE lease; only last exit revokes it!
    let mut c1 = Command::new(pdd_codex_bin)
        .arg("--sleep")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    // Wait until c1 has acquired and written runtime auth.json
    let deadline = Instant::now() + Duration::from_secs(3);
    while Instant::now() < deadline {
        if server.state.lock().unwrap().lease_calls.len() >= 2 {
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    thread::sleep(Duration::from_millis(120));
    let c2 = Command::new(pdd_codex_bin)
        .arg("exec")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(c2.status.code(), Some(7));
    // c2 reused c1's lease -> still only 2 total lease calls, and lse_2 NOT yet released while c1 lives!
    assert_eq!(server.state.lock().unwrap().lease_calls.len(), 2);
    assert!(!server
        .state
        .lock()
        .unwrap()
        .released_leases
        .contains(&"lse_2".to_string()));
    let _ = c1.wait();
    assert!(server
        .state
        .lock()
        .unwrap()
        .released_leases
        .contains(&"lse_2".to_string()));

    // C07: Pinned `--account beta` requests auto_rotate=false, uses isolated pin dir, revokes on exit
    let pinned = Command::new(pdd_codex_bin)
        .args(["--account", "beta", "exec", "hi"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(pinned.status.code(), Some(7));
    let p_out = String::from_utf8_lossy(&pinned.stdout);
    assert!(p_out.contains("pddg_lse_3_beta_cx"));
    assert!(p_out.contains("pdd-codex-pin-"));
    {
        let st = server.state.lock().unwrap();
        let last = st.lease_calls.last().unwrap();
        assert_eq!(last.preferred_label.as_deref(), Some("beta"));
        assert_eq!(last.auto_rotate, Some(false));
        assert!(st.released_leases.contains(&"lse_3".to_string()));
    }

    // C09: Writeback normalization restores ~/.codex/config.toml paths back to user home
    let wb = Command::new(pdd_codex_bin)
        .arg("--writeback")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(wb.status.code(), Some(0));
    let cfg_after = fs::read_to_string(home.join(".codex/config.toml")).unwrap();
    assert!(
        cfg_after.contains(&home.join(".codex/plugins").to_string_lossy().to_string()),
        "expected normalized user path in config.toml, got: {cfg_after}"
    );

    // C10: Fail-open on 503 when PDD_CODEX_AUTO_FAIL_OPEN=1 vs fail-closed on reauth_required & unsafe_runtime_dir
    fs::write(
        state.join("accounts-state.json"),
        json!({ "enrolled": true, "providers": ["codex"], "active": {}, "cooling": {} })
            .to_string(),
    )
    .unwrap();
    server.state.lock().unwrap().fail_lease_status = Some(503);
    let mut fo_env = env.clone();
    fo_env.insert("PDD_CODEX_AUTO_FAIL_OPEN".to_string(), "1".to_string());
    let fo = Command::new(pdd_codex_bin)
        .args(["exec", "fallback"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&fo_env)
        .output()
        .unwrap();
    assert_eq!(fo.status.code(), Some(7));
    assert!(String::from_utf8_lossy(&fo.stdout).contains("ARGS=exec fallback"));

    // Reauth required must FAIL CLOSED even with PDD_CODEX_AUTO_FAIL_OPEN=1!
    server.state.lock().unwrap().fail_lease_status = Some(401);
    server.state.lock().unwrap().fail_lease_body = Some(json!({
        "detail": { "code": "reauth_required", "message": "Account requires reauth", "account_id": "acc_a" }
    }));
    let fc_reauth = Command::new(pdd_codex_bin)
        .args(["exec", "blocked"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&fo_env)
        .output()
        .unwrap();
    assert_eq!(fc_reauth.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&fc_reauth.stderr).contains("reauth"));

    // Symlinked runtime root must FAIL CLOSED even with PDD_CODEX_AUTO_FAIL_OPEN=1!
    let bad_link = tmp.path().join("bad-rt-link");
    symlink(&rt_root, &bad_link).unwrap();
    fo_env.insert(
        "PDD_CODEX_RUNTIME_ROOT".to_string(),
        bad_link.to_string_lossy().into_owned(),
    );
    let fc_sym = Command::new(pdd_codex_bin)
        .args(["exec", "blocked"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&fo_env)
        .output()
        .unwrap();
    assert_eq!(fc_sym.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&fc_sym.stderr)
        .to_ascii_lowercase()
        .contains("symlink"));
}

#[test]
fn pdd_claude_binary_help_settings_merge_concurrency_pinning_bg_guard_and_fail_open() {
    let server = MockWrapperServer::start(vec![
        json!({ "account_id": "cl_1", "label": "cl-alpha", "provider": "claude", "state": "ready" }),
        json!({ "account_id": "cl_2", "label": "cl-beta", "provider": "claude", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("cl-rt");
    fs::create_dir_all(home.join(".claude")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&rt_root).unwrap();
    fs::set_permissions(&rt_root, fs::Permissions::from_mode(0o700)).unwrap();

    fs::write(
        home.join(".claude/settings.json"),
        r#"{"theme":"solarized","env":{"PERSONAL_VAR":"keep"}}"#,
    )
    .unwrap();

    let fake_claude = write_script(
        tmp.path(),
        "fake-claude",
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "claude 2.0.0"
  exit 0
fi
echo "PDD_TOKEN_LEAK=${PDD_TOKEN:-NONE}"
echo "ANTHROPIC_API_KEY_LEAK=${ANTHROPIC_API_KEY:-NONE}"
prev=""
SETTINGS_FILE=""
for arg in "$@"; do
  if [ "$prev" = "--settings" ]; then
    SETTINGS_FILE="$arg"
    break
  fi
  prev="$arg"
done
echo "SETTINGS_FILE=$SETTINGS_FILE"
if [ -n "$SETTINGS_FILE" ] && [ -f "$SETTINGS_FILE" ]; then
  cat "$SETTINGS_FILE"
fi
exit 5
"#,
    );

    let pdd_claude_bin = env!("CARGO_BIN_EXE_pdd-claude");
    let mut env = base_wrapper_env(&home, &state, &server.origin);
    env.insert(
        "PDD_CLAUDE_BIN".to_string(),
        fake_claude.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_CLAUDE_RUNTIME_ROOT".to_string(),
        rt_root.to_string_lossy().into_owned(),
    );
    env.insert(
        "ANTHROPIC_API_KEY".to_string(),
        "sk-personal-should-strip".to_string(),
    );

    // --pdd-help & --version & --bg rejection & login hint
    let help = Command::new(pdd_claude_bin)
        .arg("--pdd-help")
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("pdd-claude --account"));

    let ver = Command::new(pdd_claude_bin)
        .arg("--version")
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(ver.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&ver.stdout).trim(), "claude 2.0.0");

    let bg = Command::new(pdd_claude_bin)
        .args(["--bg", "hi"])
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(bg.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bg.stderr).contains("--bg"));

    let login_hint = Command::new(pdd_claude_bin)
        .args(["auth", "login"])
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(login_hint.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&login_hint.stdout).contains("pdd accounts add --provider claude")
    );

    // Normal launch merges user inline --settings JSON, injects private 0600 --settings file,
    // strips PDD_* and ANTHROPIC_API_KEY, unlinks settings file & revokes lease on exit!
    let run = Command::new(pdd_claude_bin)
        .args([
            "--settings",
            r#"{"model":"opus","env":{"USER_FLAG":"yes"}}"#,
            "-p",
            "hello",
        ])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(5));
    let out = String::from_utf8_lossy(&run.stdout);
    assert!(out.contains("PDD_TOKEN_LEAK=NONE"));
    assert!(out.contains("ANTHROPIC_API_KEY_LEAK=NONE"));
    assert!(out.contains("pddg_lse_1_cl-alpha_cl"));
    assert!(out.contains("\"model\": \"opus\""));
    assert!(out.contains("\"USER_FLAG\": \"yes\""));
    // Extract SETTINGS_FILE path and assert it was unlinked immediately on exit (SEC-7),
    // even while the unpinned -p run keeps its shared lease warm during the 120s idle grace window!
    let settings_line = out
        .lines()
        .find(|l| l.starts_with("SETTINGS_FILE="))
        .unwrap();
    let settings_path = Path::new(settings_line.trim_start_matches("SETTINGS_FILE="));
    assert!(
        !settings_path.exists(),
        "0600 settings token file must be unlinked on exit"
    );
    assert!(
        server.state.lock().unwrap().released_leases.is_empty(),
        "unpinned -p exit keeps shared lease warm within the 120s idle grace window"
    );
    // Explicit `logout` revokes the warm shared lease on Cloud immediately.
    let logout = Command::new(pdd_claude_bin)
        .arg("logout")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(logout.status.code(), Some(0));
    assert_eq!(server.state.lock().unwrap().released_leases, vec!["lse_1"]);
    // Personal ~/.claude/settings.json untouched!
    assert!(fs::read_to_string(home.join(".claude/settings.json"))
        .unwrap()
        .contains("solarized"));

    // Pinned --account cl-beta
    let pin = Command::new(pdd_claude_bin)
        .args(["--account", "cl-beta", "-p", "hi"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(pin.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&pin.stdout).contains("pddg_lse_2_cl-beta_cl"));
    assert!(server
        .state
        .lock()
        .unwrap()
        .released_leases
        .contains(&"lse_2".to_string()));
}

#[test]
fn native_posix_pty_interactive_turns_sigwinch_sigint_and_rollout_auto_rotation() {
    let server = MockWrapperServer::start(vec![
        json!({ "account_id": "acc_a", "label": "alpha", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "acc_b", "label": "beta", "provider": "codex", "state": "ready" }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&rt_root).unwrap();
    fs::set_permissions(&rt_root, fs::Permissions::from_mode(0o700)).unwrap();

    // Interactive fake codex supporting:
    // - TTY detection
    // - Multi-turn input/output memory
    // - SIGWINCH trap reporting `WINCH:<rows>x<cols>`
    // - SIGINT trap reporting `GOT_SIGINT` and exiting 130
    let interactive_codex = write_script(
        tmp.path(),
        "interactive-codex",
        r#"#!/usr/bin/env bash
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
if [ -t 0 ] && [ -t 1 ]; then
  echo "TTY_OK=1"
else
  echo "TTY_OK=0"
fi
trap 'SZ=$(stty size 2>/dev/null || echo "0 0"); echo "WINCH_SIZE=$SZ"' WINCH
trap 'echo "GOT_SIGINT"; exit 130' INT
# A bounded read timeout guarantees pending SIGINT/SIGWINCH traps run promptly even if a
# signal lands in the narrow window between `echo READY` and entering `read(0)`.
if [ "${BASH_VERSINFO[0]:-0}" -ge 4 ]; then
  READ_ARGS=(-r -t 0.2)
else
  READ_ARGS=(-r -t 1)
fi
echo "READY"
MEM=""
while true; do
  read_before="$SECONDS"
  rc=0
  IFS= read "${READ_ARGS[@]}" line || rc=$?
  if [ "$rc" -ne 0 ]; then
    if [ "$rc" -gt 128 ]; then
      continue
    fi
    # Bash 3.2 (macOS /bin/bash) returns rc=1 on `-t` timeout rather than >128; distinguish
    # timeout from immediate EOF by checking whether `$SECONDS` advanced during `read`.
    if [ "${BASH_VERSINFO[0]:-0}" -lt 4 ] && [ "$rc" -eq 1 ] && [ "$SECONDS" -gt "$read_before" ]; then
      continue
    fi
    break
  fi
  line=$(printf '%s' "$line" | tr -d '\r')
  case "$line" in
    remember:*)
      MEM="${line#remember:}"
      echo "SAVED:$MEM"
      ;;
    recall)
      echo "RECALLED:$MEM"
      ;;
    size)
      SZ=$(stty size 2>/dev/null || echo "0 0")
      echo "CUR_SIZE=$SZ"
      ;;
    quit)
      echo "BYE"
      exit 0
      ;;
  esac
done
exit 0
"#,
    );

    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    let mut env = base_wrapper_env(&home, &state, &server.origin);
    env.insert(
        "PDD_CODEX_BIN".to_string(),
        interactive_codex.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_CODEX_RUNTIME_ROOT".to_string(),
        rt_root.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_CODEX_WARM_LEASE_GRACE_SECONDS".to_string(),
        "0".to_string(),
    );

    // C02/C03/C04: Interactive multi-turn + SIGWINCH resize over pure native POSIX PTY!
    let mut pty = GuardedPty::spawn(pdd_codex_bin, &[], tmp.path(), &env, 24, 80).unwrap();
    let boot = pty.read_until("READY", 10_000);
    assert!(
        boot.contains("TTY_OK=1") && boot.contains("READY"),
        "child must see a real TTY and report READY; got: {boot:?}"
    );

    pty.write_all(b"remember:golden-42\n").unwrap();
    let t1 = pty.read_until("SAVED:golden-42", 10_000);
    assert!(t1.contains("SAVED:golden-42"), "got: {t1:?}");

    pty.write_all(b"recall\n").unwrap();
    let t2 = pty.read_until("RECALLED:golden-42", 10_000);
    assert!(t2.contains("RECALLED:golden-42"), "got: {t2:?}");

    // Resize PTY to 40x120 and verify SIGWINCH / TIOCGWINSZ reaches the wrapped child!
    pty.resize(40, 120);
    thread::sleep(Duration::from_millis(120));
    pty.write_all(b"size\n").unwrap();
    let sz_out = pty.read_until("CUR_SIZE=40 120", 10_000);
    assert!(
        sz_out.contains("40 120"),
        "expected resized dimensions 40 120 in child; got: {sz_out:?}"
    );

    pty.write_all(b"quit\n").unwrap();
    let bye = pty.read_until("BYE", 10_000);
    assert!(bye.contains("BYE"), "expected BYE; got: {bye:?}");
    let (exit_code, exit_tail) = pty
        .wait_exit_timeout(Duration::from_secs(10))
        .unwrap_or_else(|err| {
            panic!("interactive PTY child failed to exit after quit: {err}; bye={bye:?}")
        });
    assert_eq!(
        exit_code, 0,
        "unexpected exit code after quit; tail={exit_tail:?}"
    );

    // C05: Ctrl-C (SIGINT) forwarding over native POSIX PTY
    let mut pty_int = GuardedPty::spawn(pdd_codex_bin, &[], tmp.path(), &env, 24, 80).unwrap();
    let int_boot = pty_int.read_until("READY", 10_000);
    assert!(
        int_boot.contains("TTY_OK=1") && int_boot.contains("READY"),
        "SIGINT PTY child must report TTY_OK=1 and READY before ^C; got: {int_boot:?}"
    );
    // Brief settle so bash is normally already parked in `read(0)` before ^C (bounded read timeout is the hard backstop).
    thread::sleep(Duration::from_millis(50));
    pty_int.write_all(b"\x03").unwrap();
    let int_out = pty_int.read_until("GOT_SIGINT", 10_000);
    let (int_code, int_tail) = pty_int
        .wait_exit_timeout(Duration::from_secs(10))
        .unwrap_or_else(|err| {
            panic!(
                "SIGINT PTY child failed to exit after ^C: {err}; boot={int_boot:?}; out={int_out:?}"
            )
        });
    let combined_int_out = format!("{int_out}{int_tail}");
    assert!(
        combined_int_out.contains("GOT_SIGINT") || int_code == 130,
        "expected SIGINT delivery; out={combined_int_out:?}, code={int_code}"
    );

    // C08: `pdd accounts codex` structured JSONL rollout watcher + automatic A->B resume rotation!
    // First materialize account alpha via `accounts.use`
    let mut use_opts = BTreeMap::new();
    use_opts.insert(
        "--provider".to_string(),
        AccountsOptionValue::Text("codex".to_string()),
    );
    let use_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.use",
        operands: &["alpha".to_string()],
        options: &use_opts,
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(use_res.exit_code(), 0, "use alpha: {}", use_res.message());

    let sid = "11111111-2222-3333-4444-555555555555";
    let rotating_codex = write_script(
        tmp.path(),
        "rotating-codex",
        &format!(
            r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
if [ -n "${{CODEX_CONNECTORS_TOKEN+x}}" ] || [ -n "${{PDD_CODEX_GATEWAY_GRANT+x}}" ]; then
  exit 97
fi
SESS_DIR="$CODEX_HOME/sessions"
mkdir -p "$SESS_DIR"
ROLLOUT="$SESS_DIR/rollout-2026-{sid}.jsonl"
if [ "$1" = "resume" ]; then
  echo "RESUMED_ARGS=$*"
  grep -o 'pddg_[^"]*' "$CODEX_HOME/auth.json" || true
  exit 0
fi
printf '{{"type":"session_meta","payload":{{"id":"{sid}","cwd":"%s"}}}}\n' "$(pwd)" > "$ROLLOUT"
printf '{{"type":"event_msg","payload":{{"type":"turn_failed","error":{{"code":"usage_limit_reached","message":"You hit your usage limit"}}}}}}\n' >> "$ROLLOUT"
echo "TURN0_QUOTA_HIT"
exit 1
"#
        ),
    );
    let mut rot_env = env.clone();
    for variable in ["CODEX_CONNECTORS_TOKEN", "PDD_CODEX_GATEWAY_GRANT"] {
        rot_env.insert(variable.into(), "synthetic-ambient".into());
    }
    rot_env.insert(
        "PDD_CODEX_BIN".to_string(),
        rotating_codex.to_string_lossy().into_owned(),
    );

    let rot_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.codex",
        operands: &["--model".to_string(), "gpt-5".to_string()],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &rot_env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(
        rot_res.exit_code(),
        0,
        "rotation failed: {}",
        rot_res.message()
    );
    // Confirm usage was reported on acc_a and a lease for beta was requested skipping acc_a!
    let st = server.state.lock().unwrap();
    assert!(st.usage_reports.iter().any(|p| p.contains("acc_a")));
    assert!(st
        .lease_calls
        .iter()
        .any(|c| c.skip_ids.contains(&"acc_a".to_string())));
}

#[test]
fn bash_profile_cleanup_restores_stock_commands_and_user_aliases() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_bin = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&fake_bin).unwrap();

    // Stub pdd-codex, codex, pdd-claude, claude in fake_bin
    write_script(
        &fake_bin,
        "pdd-codex",
        "#!/bin/sh\necho \"ROUTED:pdd-codex:$*\"\n",
    );
    write_script(
        &fake_bin,
        "codex",
        "#!/bin/sh\necho \"ROUTED:stock-codex:$*\"\n",
    );
    write_script(
        &fake_bin,
        "pdd-claude",
        "#!/bin/sh\necho \"ROUTED:pdd-claude:$*\"\n",
    );
    write_script(
        &fake_bin,
        "claude",
        "#!/bin/sh\necho \"ROUTED:stock-claude:$*\"\n",
    );

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );

    // 1. `auto on` is removed and points to pdd-codex / pdd-claude without writing profiles.
    let (code_on, msg_on) = run_auto_command(Some("on"), &env);
    assert_eq!(code_on, 2);
    assert!(msg_on.contains("pdd-codex") && msg_on.contains("pdd-claude"));
    let bashrc = home.join(".bashrc");
    assert!(!bashrc.exists());

    // 2. Seed a profile with a personal user alias + legacy takeover block, then clean with `auto off`.
    fs::write(
        &bashrc,
        "alias claude='echo USER_ALIAS_CLAUDE'\n\n# >>> pdd accounts auto >>>\nunalias codex claude 2>/dev/null || true\ncodex() { pdd-codex \"$@\"; }\nclaude() { pdd-claude \"$@\"; }\n# <<< pdd accounts auto <<<\n",
    )
    .unwrap();
    let (code_off, _) = run_auto_command(Some("off"), &env);
    assert_eq!(code_off, 0);

    let path_env = format!(
        "{}:{}",
        fake_bin.display(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string())
    );

    // 3. After cleanup, sourcing .bashrc preserves user alias for claude, stock codex binary,
    //    and direct pdd-codex / pdd-claude invocation.
    let out = Command::new("bash")
        .args([
            "-c",
            &format!(
                "shopt -s expand_aliases\nsource '{}'\nclaude\ncodex hi\npdd-codex hi\npdd-claude hi\n",
                bashrc.display()
            ),
        ])
        .env("HOME", &home)
        .env("PDD_STATE_DIR", &state)
        .env("PATH", &path_env)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let lines: Vec<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().collect();
    assert_eq!(
        lines,
        vec![
            "USER_ALIAS_CLAUDE",
            "ROUTED:stock-codex:hi",
            "ROUTED:pdd-codex:hi",
            "ROUTED:pdd-claude:hi",
        ]
    );
}

#[path = "support/claude_effort.rs"]
mod claude_effort;

#[test]
fn herdr_hook_child() {
    let Ok(path) = std::env::var("FIXTURE_SETTINGS") else {
        return;
    };
    let settings: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let hooks = settings["hooks"]["SessionStart"].as_array().unwrap();
    assert_eq!(hooks.len(), 2);
    assert_eq!(hooks[0]["hooks"][0]["command"], "existing");
    let mut hook = Command::new("sh")
        .arg("-c")
        .arg(hooks[1]["hooks"][0]["command"].as_str().unwrap())
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    hook.stdin
        .take()
        .unwrap()
        .write_all(br#"{"session_id":"changed-42","ignored":"private"}"#)
        .unwrap();
    assert!(hook.wait().unwrap().success());
    // Keep the simulated interactive agent alive until the background hook + explicit resume
    // messages are acknowledged (bounded), matching real agent lifetime so wrapper teardown
    // does not race the backgrounded hook process.
    if let Ok(ack_path) = std::env::var("FIXTURE_HOOK_ACK_FILE") {
        let ack = Path::new(&ack_path);
        let deadline = Instant::now() + Duration::from_secs(4);
        while !ack.exists() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
    }
}

#[test]
fn herdr_private_hooks_and_explicit_resume_reach_the_pane() {
    for (agent, bin, flag) in [
        ("codex", env!("CARGO_BIN_EXE_pdd-codex"), "resume"),
        ("claude", env!("CARGO_BIN_EXE_pdd-claude"), "--resume"),
    ] {
        let server = MockWrapperServer::start(vec![
            json!({"account_id":"fixture","label":"fixture","provider":agent,"state":"ready"}),
        ]);
        let dir = tempdir().unwrap();
        let home = dir.path().join("home");
        let personal = home.join(format!(".{agent}"));
        fs::create_dir_all(&personal).unwrap();
        let original =
            r#"{"hooks":{"SessionStart":[{"hooks":[{"type":"command","command":"existing"}]}]}}"#;
        let config = personal.join(if agent == "claude" {
            "settings.json"
        } else {
            "hooks.json"
        });
        fs::write(&config, original).unwrap();
        let fixture = write_script(
            dir.path(),
            "provider",
            r#"#!/bin/sh
set -eu
if [ "$1" = "--version" ]; then echo "codex-cli 0.99.0"; exit; fi
if [ "$1" = "app-server" ]; then exit; fi
test -z "${PDD_TOKEN:-}"
if [ -z "${HERDR_SOCKET_PATH:-}" ]; then
  test -z "${HERDR_PDD_WRAPPER:-}"
  if [ -n "${CODEX_HOME:-}" ]; then
    test -L "$CODEX_HOME/hooks.json"
  else
    while [ "$1" != "--settings" ]; do shift; done
    ! grep -q 'pdd-herdr-session-start' "$2" || exit 1
  fi
  exit 17
fi
case "$HERDR_PDD_WRAPPER" in
  codex) test -s "$CODEX_HOME/auth.json"; export FIXTURE_SETTINGS="$CODEX_HOME/hooks.json" ;;
  claude) while [ "$1" != "--settings" ]; do shift; done; export FIXTURE_SETTINGS="$2" ;;
esac
"$FIXTURE_TEST" --exact herdr_hook_child
"#,
        );
        let socket = dir.path().join("herdr.sock");
        let ack_file = dir.path().join("herdr-hook.ack");
        // Accept concurrently before invoking `cmd.output()` so 500ms client socket timeouts
        // in `herdr_socket::send` never race synchronous wrapper execution under CI load.
        let mut acceptor = HerdrMockAcceptor::start(&socket, Some((ack_file.clone(), 2)));
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir.path())
            .env_clear()
            .envs(base_wrapper_env(
                &home,
                &dir.path().join("state"),
                &server.origin,
            ))
            .env(format!("PDD_{}_BIN", agent.to_uppercase()), fixture)
            .env(
                format!("PDD_{}_RUNTIME_ROOT", agent.to_uppercase()),
                dir.path().join("runtime"),
            )
            .env("HERDR_ENV", "1")
            .env("HERDR_PANE_ID", "pane-1")
            .env("HERDR_SOCKET_PATH", &socket)
            .env("FIXTURE_TEST", std::env::current_exe().unwrap())
            .env("FIXTURE_HOOK_ACK_FILE", &ack_file)
            .args([flag, &format!("{agent}-42")]);
        if agent == "claude" {
            cmd.args(["--settings", original]);
        }
        let output = cmd.output().unwrap();
        assert!(
            output.status.success(),
            "{}: {} {}",
            agent,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let lines = acceptor.wait_for_len(2, Duration::from_secs(4));
        let mut ids = Vec::new();
        for line in &lines {
            let msg: Value = serde_json::from_str(line).unwrap();
            let args = &msg["params"]["resume_argv"];
            assert_eq!(*args, json!(["pdd", agent, flag, args[3]]));
            ids.push(args[3].as_str().unwrap().to_owned());
        }
        assert_eq!(
            ids.len(),
            2,
            "{agent}: expected 2 Herdr reports, got {ids:?} (raw={lines:?})"
        );
        assert!(
            ids.contains(&format!("{agent}-42")) && ids.contains(&"changed-42".to_string()),
            "{agent}: missing expected resume ids; got {ids:?}"
        );
        let outside = cmd
            .env_remove("HERDR_SOCKET_PATH")
            .env_remove("FIXTURE_HOOK_ACK_FILE")
            .output()
            .unwrap();
        assert_eq!(outside.status.code(), Some(17));
        acceptor.stop_and_join();
        let final_messages = acceptor.snapshot();
        assert_eq!(
            final_messages.len(),
            2,
            "{agent}: unexpected Herdr message outside Herdr socket: {final_messages:?}"
        );
        assert_eq!(fs::read_to_string(&config).unwrap(), original);
    }
}

#[cfg(unix)]
#[test]
fn herdr_ephemeral_claude_runs_skip_hooks_strip_wrapper_env_and_never_report() {
    use std::os::unix::net::UnixListener;

    let server = MockWrapperServer::start(vec![
        json!({"account_id":"fixture","label":"fixture","provider":"claude","state":"ready"}),
    ]);
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    fs::create_dir_all(home.join(".claude")).unwrap();

    let fixture = write_script(
        dir.path(),
        "claude-ephemeral-check",
        r#"#!/bin/sh
set -eu
test -z "${HERDR_PDD_WRAPPER:-}"
settings=""
while [ "$#" -gt 0 ]; do
  if [ "$1" = "--settings" ]; then
    settings="$2"
    break
  fi
  shift
done
test -n "$settings"
! grep -q 'pdd-herdr-session-start' "$settings" || exit 42
"#,
    );
    let socket = dir.path().join("herdr.sock");
    let listener = UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();

    for args in [
        &[
            "-p",
            "--no-session-persistence",
            "--resume",
            "claude-ephemeral-1",
            "hi",
        ][..],
        &["--print", "hi"][..],
        &["--no-session-persistence", "--resume", "claude-ephemeral-2"][..],
        &["--bare", "--resume", "claude-ephemeral-3"][..],
        &["--print=true", "--resume", "claude-ephemeral-4"][..],
        &["--bare=true", "--resume", "claude-ephemeral-5"][..],
        &["-pc", "--resume", "claude-ephemeral-6"][..],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
            .current_dir(dir.path())
            .env_clear()
            .envs(base_wrapper_env(
                &home,
                &dir.path().join("state"),
                &server.origin,
            ))
            .env("PDD_CLAUDE_BIN", &fixture)
            .env("PDD_CLAUDE_RUNTIME_ROOT", dir.path().join("runtime"))
            .env("HERDR_ENV", "1")
            .env("HERDR_PANE_ID", "pane-parent-claude")
            .env("HERDR_SOCKET_PATH", &socket)
            .env("HERDR_PDD_WRAPPER", "claude")
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{args:?}: status={:?} stdout={} stderr={}",
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        thread::sleep(Duration::from_millis(120));
        assert!(
            listener.accept().is_err(),
            "ephemeral claude {args:?} must never send pane.report_agent_session"
        );
    }
}

#[test]
fn codex_interactive_records_herdr_pane_while_exec_and_mcp_server_skip_herdr_and_strip_wrapper() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let state = dir.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let server = MockWrapperServer::start(vec![json!({
        "account_id": "acc_cx_herdr",
        "provider": "codex",
        "label": "cx-herdr-seat",
        "owner_login": "tester",
        "state": "ready",
        "is_owner": true,
        "shared": false
    })]);

    let sock_dir = tempdir().unwrap();
    let socket = sock_dir.path().join("herdr.sock");
    let listener = std::os::unix::net::UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();

    let pid_dump = dir.path().join("pid-record.json");
    let wrapper_dump = dir.path().join("wrapper-env.txt");
    let hooks_dump = dir.path().join("hooks-exists.txt");
    let fixture = write_script(
        dir.path(),
        "fake-codex",
        &format!(
            r#"#!/bin/sh
printf '%s' "${{HERDR_PDD_WRAPPER:-}}" > "{}"
if [ -f "$CODEX_HOME/hooks.json" ]; then printf 'yes' > "{}"; else printf 'no' > "{}"; fi
for f in "$CODEX_HOME"/pids/*; do
  if [ -f "$f" ]; then cp "$f" "{}"; break; fi
done
exit 0
"#,
            wrapper_dump.display(),
            hooks_dump.display(),
            hooks_dump.display(),
            pid_dump.display(),
        ),
    );

    let run_codex = |args: &[&str], rt_sub: &str| {
        let _ = fs::remove_file(&pid_dump);
        let _ = fs::remove_file(&wrapper_dump);
        let _ = fs::remove_file(&hooks_dump);
        let rt = dir.path().join(rt_sub);
        let output = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
            .current_dir(dir.path())
            .env_clear()
            .envs(base_wrapper_env(&home, &state, &server.origin))
            .env("PDD_CODEX_BIN", &fixture)
            .env("PDD_CODEX_RUNTIME_ROOT", &rt)
            .env("PDD_CODEX_CATALOG_CACHE", "0")
            .env("HERDR_ENV", "1")
            .env("HERDR_PANE_ID", "pane-codex-test-1")
            .env("HERDR_SOCKET_PATH", &socket)
            .env("HERDR_PDD_WRAPPER", "claude")
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "codex {args:?} failed: stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    };

    // 1. Interactive codex MUST activate hooks, set HERDR_PDD_WRAPPER=codex, and record herdr_pane_id in pids/<pid>!
    run_codex(&[], "rt-interactive");
    assert_eq!(fs::read_to_string(&wrapper_dump).unwrap(), "codex");
    assert_eq!(fs::read_to_string(&hooks_dump).unwrap(), "yes");
    let int_pid: Value = serde_json::from_str(&fs::read_to_string(&pid_dump).unwrap()).unwrap();
    assert_eq!(int_pid["herdr"], true);
    assert_eq!(int_pid["herdr_pane_id"], "pane-codex-test-1");

    // 2. Non-interactive `pdd codex exec` MUST strip inherited HERDR_PDD_WRAPPER and NOT activate hooks!
    run_codex(&["exec", "hello"], "rt-exec");
    assert_eq!(fs::read_to_string(&wrapper_dump).unwrap(), "");
    assert_eq!(fs::read_to_string(&hooks_dump).unwrap(), "no");

    // 3. Non-interactive server subcommand `pdd codex mcp-server` MUST skip hooks, omit herdr_pane_id, and strip HERDR_PDD_WRAPPER!
    run_codex(&["mcp-server"], "rt-mcp");
    assert_eq!(fs::read_to_string(&wrapper_dump).unwrap(), "");
    assert_eq!(fs::read_to_string(&hooks_dump).unwrap(), "no");
    let mcp_pid: Value = serde_json::from_str(&fs::read_to_string(&pid_dump).unwrap()).unwrap();
    assert!(
        mcp_pid.get("herdr_pane_id").is_none(),
        "mcp-server must NOT claim parent Herdr pane: {mcp_pid}"
    );
    assert!(
        mcp_pid.get("herdr") != Some(&json!(true)),
        "mcp-server must NOT set herdr=true: {mcp_pid}"
    );
}

#[test]
fn codex_interactive_hook_reports_direct_child_but_suppresses_nested_stock_codex_exec() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let state = dir.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let server = MockWrapperServer::start(vec![json!({
        "account_id": "acc_cx_nested_1",
        "provider": "codex",
        "label": "cx-nested",
        "owner_login": "alice",
        "state": "ready",
        "is_owner": true,
        "shared": false
    })]);

    let sock_dir = tempdir().unwrap();
    let socket = sock_dir.path().join("herdr-nested.sock");
    let mut acceptor = HerdrMockAcceptor::start(&socket, None);

    let emit_helper = write_script(
        dir.path(),
        "emit-hook-event",
        r#"#!/bin/sh
set -eu
SID="$1"
HOOK_CMD="$2"
python3 -c 'import json,sys; print(json.dumps({"session_id": sys.argv[1]}))' "$SID" | sh -c "$HOOK_CMD"
"#,
    );
    // Fake interactive codex:
    // 1. Reads the SessionStart hook command from $CODEX_HOME/hooks.json
    // 2. Runs the hook directly from fake-codex (`$PPID` = fake-codex, direct child of pdd-codex)
    //    with session_id "conv-interactive-direct" -> MUST be reported.
    // 3. Spawns a nested child shell (simulating stock `codex exec` inheriting CODEX_HOME +
    //    HERDR_PDD_WRAPPER + HERDR_PDD_WRAPPER_PID) that sends valid JSON for
    //    "conv-nested-clobber" -> MUST be suppressed.
    // 4. Control run: the exact same nested child shell with `env -u HERDR_PDD_WRAPPER_PID` sends
    //    valid JSON for "conv-nested-control-unprotected" -> MUST be reported, proving the
    //    nested suppression assertion is non-vacuous.
    let fixture = write_script(
        dir.path(),
        "fake-codex-nested",
        &format!(
            r#"#!/bin/sh
set -eu
EMIT='{}'
HOOK_CMD=$(python3 -c 'import json,os; d=json.load(open(os.environ["CODEX_HOME"]+"/hooks.json")); print(d["hooks"]["SessionStart"][0]["hooks"][0]["command"])')
python3 -c 'import json,sys; print(json.dumps({{"session_id": sys.argv[1]}}))' "conv-interactive-direct" | sh -c "$HOOK_CMD"
sleep 0.25
sh -c '"$1" "conv-nested-clobber" "$2"; sleep 0.25' _ "$EMIT" "$HOOK_CMD"
sh -c 'env -u HERDR_PDD_WRAPPER_PID "$1" "conv-nested-control-unprotected" "$2"; sleep 0.25' _ "$EMIT" "$HOOK_CMD"
sleep 0.35
exit 0
"#,
            emit_helper.display()
        ),
    );

    let rt = dir.path().join("rt-nested");
    let output = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
        .current_dir(dir.path())
        .env_clear()
        .envs(base_wrapper_env(&home, &state, &server.origin))
        .env("PDD_CODEX_BIN", &fixture)
        .env("PDD_CODEX_RUNTIME_ROOT", &rt)
        .env("PDD_CODEX_CATALOG_CACHE", "0")
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-nested-1")
        .env("HERDR_SOCKET_PATH", &socket)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "nested codex test failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let _ = acceptor.wait_for_len(2, Duration::from_secs(4));
    thread::sleep(Duration::from_millis(50));
    acceptor.stop_and_join();
    let received = acceptor.snapshot();

    assert!(
        received
            .iter()
            .any(|l| l.contains("conv-interactive-direct")),
        "direct interactive codex SessionStart hook must report to Herdr; got: {received:?}"
    );
    assert!(
        !received.iter().any(|l| l.contains("conv-nested-clobber")),
        "nested stock codex child firing inherited hook MUST NOT clobber parent pane; got: {received:?}"
    );
    assert!(
        received
            .iter()
            .any(|l| l.contains("conv-nested-control-unprotected")),
        "unprotected control run from nested child must deliver valid JSON (proving suppression is non-vacuous); got: {received:?}"
    );
}

#[path = "support/wrapper_native_parity_tests.rs"]
mod wrapper_native_parity_tests;

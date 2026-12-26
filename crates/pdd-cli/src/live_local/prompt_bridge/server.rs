// Prompt: prompts/cli/live-local.prompt.md

//! Private UDS RPC bridge server routing `runtime-runner.mjs` callbacks into `SandboxRunner`.

#[cfg(unix)]
use super::clients::{
    extract_curl_http_options, extract_psql_sql_arg, SANDBOX_HTTP_UDS_CLIENT_PY,
    SANDBOX_PG_CLIENT_PY, SANDBOX_REDIS_CLIENT_PY,
};
#[cfg(any(unix, test))]
use super::manifest_synth::{parse_allowed_bridge_commands, AllowedBridgeCommand};
#[cfg(unix)]
use super::{is_runtime_client_forbidden_executable, BridgeObservation};
#[cfg(unix)]
use crate::live_local::sandbox::{
    SandboxAttempt, SandboxBackend, SandboxRunner, SandboxedExecOutput,
};
#[cfg(unix)]
use crate::live_local::spawns::{
    shell_quote, wrap_check_with_sandboxed_program_spawns, SandboxedProgramSpawn,
};
#[cfg(unix)]
use pdd_core::live_local::{
    find_host_tool_outside_repo, is_valid_tool_binary, LiveLocalDeclarations, NeedSpec, SpawnTarget,
};
#[cfg(unix)]
use serde::{Deserialize, Serialize};
#[cfg(unix)]
use serde_json::json;
#[cfg(unix)]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(unix)]
use std::fs;
#[cfg(unix)]
use std::io::{BufRead, BufReader, Read, Write};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
#[cfg(unix)]
use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
#[cfg(unix)]
use std::sync::{Arc, Mutex};
#[cfg(unix)]
use std::thread::{self, JoinHandle};
#[cfg(unix)]
use std::time::Duration;

#[cfg(unix)]
const MAX_RPC_LINE_BYTES: usize = 512 * 1024;
#[cfg(unix)]
const MAX_LOCAL_TIMEOUT_MS: u64 = 120_000;
#[cfg(unix)]
const MAX_STREAM_CAP_BYTES: usize = 65_536;

#[cfg(unix)]
#[derive(Debug, Deserialize)]
struct BridgeRpcRequest {
    token: String,
    action: String,
    #[serde(default)]
    executable: Option<String>,
    #[serde(default)]
    resource: Option<String>,
    #[serde(default)]
    operation: Option<String>,
    #[serde(default)]
    argv: Vec<String>,
    #[serde(default)]
    cwd: Option<String>,
    #[serde(default)]
    stdin: Option<String>,
    #[serde(default)]
    timeout_ms: Option<u64>,
    #[serde(default)]
    stdout_limit_bytes: Option<usize>,
    #[serde(default)]
    stderr_limit_bytes: Option<usize>,
}

#[cfg(unix)]
#[derive(Debug, Serialize)]
struct BridgeResolveResponse {
    ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

#[cfg(unix)]
#[derive(Debug, Serialize)]
struct BridgeExecuteResponse {
    ok: bool,
    stdout: String,
    stderr: String,
    exit_code: Option<i32>,
    timed_out: bool,
    stdout_truncated: bool,
    stderr_truncated: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

#[cfg(unix)]
struct BridgeExecContext {
    repo_root: PathBuf,
    host_env: BTreeMap<String, String>,
    sandbox_backend: SandboxBackend,
    extra_ro_tool_files: Vec<String>,
    tool_need_ids: BTreeSet<String>,
    postgres_need_ids: BTreeSet<String>,
    redis_need_ids: BTreeSet<String>,
    http_spawn_sockets: BTreeMap<String, String>,
    has_test_api: bool,
    program_spawns: Vec<SandboxedProgramSpawn>,
    allowed_commands: Vec<AllowedBridgeCommand>,
}

/// Active private UDS RPC server bridging `runtime-runner.mjs` (`createLiveLocalHost`) into
/// `#4323`'s verified `SandboxRunner`. Lives strictly OUTSIDE `sandbox_root` and `repo_root`.
#[cfg(unix)]
pub struct SandboxExecBridge {
    bridge_dir: PathBuf,
    sock_path: PathBuf,
    manifest_path: PathBuf,
    token: String,
    stop: Arc<AtomicBool>,
    story_epoch: Arc<AtomicU64>,
    executed_calls: Arc<AtomicU64>,
    executed_needs: Arc<Mutex<BTreeSet<String>>>,
    executed_ports: Arc<Mutex<BTreeSet<String>>>,
    blocked_attempts: Arc<Mutex<Vec<SandboxAttempt>>>,
    runner: Arc<Mutex<SandboxRunner>>,
    thread: Option<JoinHandle<()>>,
}

#[cfg(unix)]
impl SandboxExecBridge {
    #[allow(clippy::too_many_arguments)]
    pub fn start(
        run_id: &str,
        repo_root: &Path,
        host_env: &BTreeMap<String, String>,
        runner: SandboxRunner,
        decl: &LiveLocalDeclarations,
        needed_ids: &[String],
        program_spawns: Vec<SandboxedProgramSpawn>,
        manifest_json: &str,
    ) -> Result<Self, String> {
        use std::os::unix::fs::DirBuilderExt;
        let token = generate_bridge_token()?;
        let dir_nonce = generate_bridge_token()?;
        let suffix = &dir_nonce[..12];
        let bridge_dir = std::env::temp_dir().join(format!("pdd-llb-{run_id}-{suffix}"));
        if let Err(e) = fs::DirBuilder::new().mode(0o700).create(&bridge_dir) {
            let _ = runner.release();
            return Err(format!("Failed to create live-local bridge dir: {e}"));
        }

        let manifest_path = bridge_dir.join("manifest.json");
        if let Err(e) = fs::write(&manifest_path, manifest_json.as_bytes()) {
            let _ = fs::remove_dir_all(&bridge_dir);
            let _ = runner.release();
            return Err(format!(
                "Failed to write synthesized live-local manifest: {e}"
            ));
        }
        let _ = fs::set_permissions(&manifest_path, fs::Permissions::from_mode(0o600));

        let sock_path = bridge_dir.join("exec.sock");
        let listener = match UnixListener::bind(&sock_path) {
            Ok(l) => l,
            Err(e) => {
                let _ = fs::remove_dir_all(&bridge_dir);
                let _ = runner.release();
                return Err(format!("Failed to bind live-local exec bridge socket: {e}"));
            }
        };
        let _ = fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o600));
        let _ = listener.set_nonblocking(true);

        let mut tool_need_ids = BTreeSet::new();
        let mut postgres_need_ids = BTreeSet::new();
        let mut redis_need_ids = BTreeSet::new();
        let mut http_spawn_sockets = BTreeMap::new();
        let mut has_test_api = false;
        for nid in needed_ids {
            if matches!(decl.needs().get(nid), Some(NeedSpec::Tool { .. })) {
                tool_need_ids.insert(nid.clone());
            }
            if matches!(decl.needs().get(nid), Some(NeedSpec::TestApi { .. })) {
                has_test_api = true;
            }
            if let Some(NeedSpec::Spawn(SpawnTarget::Image { alias })) = decl.needs().get(nid) {
                match alias.as_str() {
                    "postgres" => {
                        postgres_need_ids.insert(nid.clone());
                    }
                    "redis" => {
                        redis_need_ids.insert(nid.clone());
                    }
                    "mailpit" => {
                        http_spawn_sockets.insert(
                            nid.clone(),
                            format!(
                                "PDD_NEED_{}_HTTP_SOCKET",
                                nid.to_ascii_uppercase().replace('-', "_")
                            ),
                        );
                    }
                    "localstack" => {
                        http_spawn_sockets.insert(
                            nid.clone(),
                            format!(
                                "PDD_NEED_{}_SOCKET",
                                nid.to_ascii_uppercase().replace('-', "_")
                            ),
                        );
                    }
                    _ => {}
                }
            }
        }

        let allowed_commands = parse_allowed_bridge_commands(manifest_json, decl, needed_ids);
        let sandbox_backend = runner.backend();
        let extra_ro_tool_files: Vec<String> = runner.mounted_ro_tool_names();
        let ctx = Arc::new(BridgeExecContext {
            repo_root: repo_root.to_path_buf(),
            host_env: host_env.clone(),
            sandbox_backend,
            extra_ro_tool_files,
            tool_need_ids,
            postgres_need_ids,
            redis_need_ids,
            http_spawn_sockets,
            has_test_api,
            program_spawns,
            allowed_commands,
        });

        let stop = Arc::new(AtomicBool::new(false));
        let story_epoch = Arc::new(AtomicU64::new(0));
        let executed_calls = Arc::new(AtomicU64::new(0));
        let executed_needs = Arc::new(Mutex::new(BTreeSet::new()));
        let executed_ports = Arc::new(Mutex::new(BTreeSet::new()));
        let blocked_attempts = Arc::new(Mutex::new(Vec::new()));
        let runner_arc = Arc::new(Mutex::new(runner));

        let t_stop = Arc::clone(&stop);
        let t_epoch = Arc::clone(&story_epoch);
        let t_calls = Arc::clone(&executed_calls);
        let t_needs = Arc::clone(&executed_needs);
        let t_ports = Arc::clone(&executed_ports);
        let t_attempts = Arc::clone(&blocked_attempts);
        let t_runner = Arc::clone(&runner_arc);
        let t_token = token.clone();
        let t_ctx = Arc::clone(&ctx);

        let handle = thread::spawn(move || {
            accept_bridge_loop(
                listener, t_stop, t_epoch, t_token, t_runner, t_ctx, t_calls, t_needs, t_ports,
                t_attempts,
            );
        });

        Ok(Self {
            bridge_dir,
            sock_path,
            manifest_path,
            token,
            stop,
            story_epoch,
            executed_calls,
            executed_needs,
            executed_ports,
            blocked_attempts,
            runner: runner_arc,
            thread: Some(handle),
        })
    }

    pub fn manifest_path(&self) -> &Path {
        &self.manifest_path
    }

    pub fn sock_path(&self) -> &Path {
        &self.sock_path
    }

    pub fn token(&self) -> &str {
        &self.token
    }

    pub fn executed_calls(&self) -> u64 {
        self.executed_calls.load(Ordering::SeqCst)
    }

    /// Atomically snapshot and reset per-Story execution counters so each Story in a
    /// multi-Story `pdd test --live-local` run receives strictly its own live-local evidence.
    pub fn take_observation(&self) -> BridgeObservation {
        // Advance the Story epoch before resetting counters and drain any in-flight sandbox
        // execution under the runner lock so a late/aborted RPC never bleeds into the next Story.
        self.story_epoch.fetch_add(1, Ordering::SeqCst);
        let _drain_in_flight = self.runner.lock();
        let calls = self.executed_calls.swap(0, Ordering::SeqCst);
        let needs = self
            .executed_needs
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        let ports = self
            .executed_ports
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        BridgeObservation {
            executed_calls: calls,
            executed_needs: needs,
            executed_ports: ports,
        }
    }

    /// Populate child environment variables so `runtime-runner.mjs` routes every live-local
    /// command execution exclusively through this verified sandbox bridge.
    pub fn apply_child_env(&self, env: &mut BTreeMap<String, String>, backend: &str, run_id: &str) {
        env.insert(
            "PDD_LIVE_LOCAL_SANDBOX_SOCK".to_string(),
            self.sock_path.to_string_lossy().into_owned(),
        );
        env.insert(
            "PDD_LIVE_LOCAL_SANDBOX_TOKEN".to_string(),
            self.token.clone(),
        );
        env.insert(
            "PDD_LIVE_LOCAL_SANDBOX_BACKEND".to_string(),
            backend.to_string(),
        );
        env.insert(
            "PDD_LIVE_LOCAL_SANDBOX_RUN_ID".to_string(),
            run_id.to_string(),
        );
    }

    /// Stop the bridge listener, clean up the private socket/manifest dir, and return
    /// `(runner, executed_calls, executed_needs, executed_ports, blocked_attempts)`.
    pub fn finish(
        mut self,
    ) -> (
        SandboxRunner,
        u64,
        BTreeSet<String>,
        BTreeSet<String>,
        Vec<SandboxAttempt>,
    ) {
        self.shutdown_listener();
        let calls = self.executed_calls.load(Ordering::SeqCst);
        let needs = self
            .executed_needs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let ports = self
            .executed_ports
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let attempts = self
            .blocked_attempts
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        let _ = fs::remove_dir_all(&self.bridge_dir);
        let runner_arc = Arc::clone(&self.runner);
        drop(self);
        let runner = match Arc::try_unwrap(runner_arc) {
            Ok(mutex) => mutex.into_inner().unwrap_or_else(|e| e.into_inner()),
            Err(_) => unreachable!("sandbox runner is uniquely owned after bridge thread join"),
        };
        (runner, calls, needs, ports, attempts)
    }

    fn shutdown_listener(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        #[cfg(unix)]
        {
            let _ = UnixStream::connect(&self.sock_path);
        }
        if let Some(handle) = self.thread.take() {
            let _ = handle.join();
        }
        let _ = fs::remove_file(&self.sock_path);
        let _ = fs::remove_file(&self.manifest_path);
    }
}

#[cfg(unix)]
impl Drop for SandboxExecBridge {
    fn drop(&mut self) {
        self.shutdown_listener();
        let _ = fs::remove_dir_all(&self.bridge_dir);
    }
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
fn accept_bridge_loop(
    listener: UnixListener,
    stop: Arc<AtomicBool>,
    story_epoch: Arc<AtomicU64>,
    expected_token: String,
    runner: Arc<Mutex<SandboxRunner>>,
    ctx: Arc<BridgeExecContext>,
    executed_calls: Arc<AtomicU64>,
    executed_needs: Arc<Mutex<BTreeSet<String>>>,
    executed_ports: Arc<Mutex<BTreeSet<String>>>,
    blocked_attempts: Arc<Mutex<Vec<SandboxAttempt>>>,
) {
    let mut workers: Vec<JoinHandle<()>> = Vec::new();
    while !stop.load(Ordering::SeqCst) {
        workers.retain(|h| !h.is_finished());
        match listener.accept() {
            Ok((mut stream, _)) => {
                if stop.load(Ordering::SeqCst) {
                    break;
                }
                let _ = stream.set_nonblocking(false);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                let _ = stream.set_write_timeout(Some(Duration::from_secs(10)));
                let tok = expected_token.clone();
                let ep = Arc::clone(&story_epoch);
                let r = Arc::clone(&runner);
                let c = Arc::clone(&ctx);
                let calls = Arc::clone(&executed_calls);
                let needs = Arc::clone(&executed_needs);
                let ports = Arc::clone(&executed_ports);
                let atts = Arc::clone(&blocked_attempts);
                workers.push(thread::spawn(move || {
                    let resp_json = handle_bridge_connection(
                        &mut stream,
                        &tok,
                        &ep,
                        &r,
                        &c,
                        &calls,
                        &needs,
                        &ports,
                        &atts,
                    );
                    let _ = stream.write_all(resp_json.as_bytes());
                    let _ = stream.write_all(b"\n");
                    let _ = stream.flush();
                }));
            }
            Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(15));
            }
            Err(_) => {
                if stop.load(Ordering::SeqCst) {
                    break;
                }
                thread::sleep(Duration::from_millis(25));
            }
        }
    }
    for w in workers {
        let _ = w.join();
    }
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
fn handle_bridge_connection(
    stream: &mut UnixStream,
    expected_token: &str,
    story_epoch: &Arc<AtomicU64>,
    runner: &Arc<Mutex<SandboxRunner>>,
    ctx: &BridgeExecContext,
    executed_calls: &Arc<AtomicU64>,
    executed_needs: &Arc<Mutex<BTreeSet<String>>>,
    executed_ports: &Arc<Mutex<BTreeSet<String>>>,
    blocked_attempts: &Arc<Mutex<Vec<SandboxAttempt>>>,
) -> String {
    let mut reader = BufReader::new(stream.take(MAX_RPC_LINE_BYTES as u64));
    let mut line = String::new();
    if reader.read_line(&mut line).is_err() || line.trim().is_empty() {
        return json!({"ok": false, "error": "empty-request"}).to_string();
    }
    let req: BridgeRpcRequest = match serde_json::from_str(line.trim()) {
        Ok(r) => r,
        Err(_) => return json!({"ok": false, "error": "invalid-json"}).to_string(),
    };
    if !constant_time_eq(req.token.as_bytes(), expected_token.as_bytes()) {
        return json!({"ok": false, "error": "unauthorized"}).to_string();
    }

    match req.action.as_str() {
        "resolve" => {
            let exe = req.executable.as_deref().unwrap_or("");
            let resp = handle_resolve(exe, ctx);
            serde_json::to_string(&resp).unwrap_or_else(|_| r#"{"ok":false}"#.to_string())
        }
        "execute" => {
            let resp = handle_execute(
                &req,
                story_epoch,
                runner,
                ctx,
                executed_calls,
                executed_needs,
                executed_ports,
                blocked_attempts,
            );
            serde_json::to_string(&resp).unwrap_or_else(|_| r#"{"ok":false}"#.to_string())
        }
        _ => json!({"ok": false, "error": "unknown-action"}).to_string(),
    }
}

#[cfg(unix)]
fn handle_resolve(executable: &str, ctx: &BridgeExecContext) -> BridgeResolveResponse {
    if !is_valid_tool_binary(executable) || is_runtime_client_forbidden_executable(executable) {
        return BridgeResolveResponse {
            ok: false,
            path: None,
            error: Some("live-local-executable-unavailable".to_string()),
        };
    }

    // PDD-managed spawn service connectors (`psql`, `redis-cli`, `curl`) are always resolvable
    // inside the sandbox when the matching spawn service is active (via native binary or PDD's
    // sandbox-internal stdlib client over the SandboxProxy UDS).
    if executable == "psql" && !ctx.postgres_need_ids.is_empty() {
        return BridgeResolveResponse {
            ok: true,
            path: Some("/pdd-sandbox/psql".to_string()),
            error: None,
        };
    }
    if executable == "redis-cli" && !ctx.redis_need_ids.is_empty() {
        return BridgeResolveResponse {
            ok: true,
            path: Some("/pdd-sandbox/redis-cli".to_string()),
            error: None,
        };
    }
    if executable == "curl"
        && (!ctx.http_spawn_sockets.is_empty()
            || !ctx.program_spawns.is_empty()
            || ctx.has_test_api)
    {
        return BridgeResolveResponse {
            ok: true,
            path: Some("/pdd-sandbox/curl".to_string()),
            error: None,
        };
    }

    if ctx.sandbox_backend == SandboxBackend::LockedDocker {
        if pdd_core::live_local::is_locked_docker_builtin_tool(executable, None) {
            return BridgeResolveResponse {
                ok: true,
                path: Some(format!("/usr/bin/{executable}")),
                error: None,
            };
        }
        if ctx.extra_ro_tool_files.iter().any(|bin| bin == executable) {
            return BridgeResolveResponse {
                ok: true,
                path: Some(format!("/pdd-tools/{executable}")),
                error: None,
            };
        }
    }

    if let Some(ident) = find_host_tool_outside_repo(executable, &ctx.repo_root, &ctx.host_env) {
        return BridgeResolveResponse {
            ok: true,
            path: Some(ident.path().to_string()),
            error: None,
        };
    }

    BridgeResolveResponse {
        ok: false,
        path: None,
        error: Some("live-local-executable-unavailable".to_string()),
    }
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
fn handle_execute(
    req: &BridgeRpcRequest,
    story_epoch: &Arc<AtomicU64>,
    runner: &Arc<Mutex<SandboxRunner>>,
    ctx: &BridgeExecContext,
    executed_calls: &Arc<AtomicU64>,
    executed_needs: &Arc<Mutex<BTreeSet<String>>>,
    executed_ports: &Arc<Mutex<BTreeSet<String>>>,
    blocked_attempts: &Arc<Mutex<Vec<SandboxAttempt>>>,
) -> BridgeExecuteResponse {
    let req_epoch = story_epoch.load(Ordering::SeqCst);
    let Some(executable) = req.argv.first().map(String::as_str) else {
        return BridgeExecuteResponse {
            ok: false,
            stdout: String::new(),
            stderr: "missing executable".to_string(),
            exit_code: Some(127),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
            error: Some("live-local-policy-refused".to_string()),
        };
    };
    if !is_valid_tool_binary(executable) || is_runtime_client_forbidden_executable(executable) {
        return BridgeExecuteResponse {
            ok: false,
            stdout: String::new(),
            stderr: "forbidden executable".to_string(),
            exit_code: Some(126),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
            error: Some("live-local-policy-refused".to_string()),
        };
    }
    // P1-2: sqlite3 executes any argument starting with `.` as a meta dot-command (e.g. `.shell`,
    // `.system`, `.read`, `.load`), which would bypass the shell denylist and read-only guard.
    if executable == "sqlite3"
        && req
            .argv
            .iter()
            .skip(1)
            .any(|a| a.trim_start().starts_with('.'))
    {
        return BridgeExecuteResponse {
            ok: false,
            stdout: String::new(),
            stderr: "sqlite3 dot-commands are refused by live-local sandbox policy".to_string(),
            exit_code: Some(126),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
            error: Some("live-local-policy-refused".to_string()),
        };
    }
    let requested_port = match (req.resource.as_deref(), req.operation.as_deref()) {
        (Some(r), Some(o)) if !r.is_empty() && !o.is_empty() => Some(format!("{r}.{o}")),
        _ => None,
    };
    let matched_cmd = if let Some(ref port) = requested_port {
        ctx.allowed_commands
            .iter()
            .find(|c| c.qualified_port == *port && c.matches(&req.argv))
    } else {
        // P2 #2: when resource/operation are omitted, require an unambiguous match.
        let ro_matches: Vec<&AllowedBridgeCommand> = ctx
            .allowed_commands
            .iter()
            .filter(|c| !c.is_write && c.matches(&req.argv))
            .collect();
        if ro_matches.len() == 1 {
            Some(ro_matches[0])
        } else if ro_matches.len() > 1 {
            None
        } else {
            let all_matches: Vec<&AllowedBridgeCommand> = ctx
                .allowed_commands
                .iter()
                .filter(|c| c.matches(&req.argv))
                .collect();
            if all_matches.len() == 1 {
                Some(all_matches[0])
            } else {
                None
            }
        }
    };
    let Some(matched_cmd) = matched_cmd else {
        return BridgeExecuteResponse {
            ok: false,
            stdout: String::new(),
            stderr: "command argv refused by synthesized live-local manifest policy".to_string(),
            exit_code: Some(126),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
            error: Some("live-local-policy-refused".to_string()),
        };
    };
    let matched_need_id = matched_cmd.need_id.clone();
    let matched_port = matched_cmd.qualified_port.clone();
    let matched_is_write = matched_cmd.is_write;
    let args: Vec<String> = req.argv.iter().skip(1).cloned().collect();
    let timeout_ms = req
        .timeout_ms
        .unwrap_or(30_000)
        .clamp(1, MAX_LOCAL_TIMEOUT_MS);
    let stdout_limit = req
        .stdout_limit_bytes
        .unwrap_or(16_384)
        .min(MAX_STREAM_CAP_BYTES);
    let stderr_limit = req
        .stderr_limit_bytes
        .unwrap_or(16_384)
        .min(MAX_STREAM_CAP_BYTES);
    let stdin_bytes = req
        .stdin
        .as_deref()
        .filter(|s| !s.is_empty())
        .map(str::as_bytes);
    let rel_cwd = req.cwd.as_deref();

    let Ok(guard) = runner.lock() else {
        return BridgeExecuteResponse {
            ok: false,
            stdout: String::new(),
            stderr: "sandbox lock poisoned".to_string(),
            exit_code: Some(1),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
            error: Some("sandbox-unavailable".to_string()),
        };
    };
    if story_epoch.load(Ordering::SeqCst) != req_epoch {
        return BridgeExecuteResponse {
            ok: false,
            stdout: String::new(),
            stderr: "stale command cancelled after Story boundary".to_string(),
            exit_code: Some(125),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
            error: Some("story-epoch-advanced".to_string()),
        };
    }

    let backend = guard.backend();
    let exec_result = execute_inside_sandbox(
        &guard,
        backend,
        executable,
        &args,
        stdin_bytes,
        rel_cwd,
        timeout_ms,
        matched_is_write,
        &matched_need_id,
        ctx,
    );

    let drained = guard.drain_blocked_attempts();
    let had_blocked = !drained.is_empty();
    if had_blocked {
        if let Ok(mut att_guard) = blocked_attempts.lock() {
            att_guard.extend(drained);
        }
    }

    match exec_result {
        Ok(out) => {
            let is_service_connector = matches!(executable, "psql" | "redis-cli" | "curl");
            let command_actually_ran = !had_blocked
                && !out.timed_out()
                && !matches!(out.exit_code(), None | Some(126) | Some(127))
                && (!is_service_connector || out.ok());
            if command_actually_ran && story_epoch.load(Ordering::SeqCst) == req_epoch {
                executed_calls.fetch_add(1, Ordering::SeqCst);
                executed_needs
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(matched_need_id);
                executed_ports
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(matched_port);
            }
            let (stdout, stdout_truncated) = truncate_utf8_bytes(out.stdout(), stdout_limit);
            let (stderr, stderr_truncated) = truncate_utf8_bytes(out.stderr(), stderr_limit);
            BridgeExecuteResponse {
                ok: true,
                stdout,
                stderr,
                exit_code: if out.timed_out() {
                    None
                } else {
                    Some(out.exit_code().unwrap_or(1))
                },
                timed_out: out.timed_out(),
                stdout_truncated,
                stderr_truncated,
                error: None,
            }
        }
        Err(err) => BridgeExecuteResponse {
            ok: false,
            stdout: String::new(),
            stderr: err.clone(),
            exit_code: Some(127),
            timed_out: false,
            stdout_truncated: false,
            stderr_truncated: false,
            error: Some(err),
        },
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg(unix)]
fn execute_inside_sandbox(
    runner: &SandboxRunner,
    backend: SandboxBackend,
    executable: &str,
    args: &[String],
    stdin_bytes: Option<&[u8]>,
    rel_cwd: Option<&str>,
    timeout_ms: u64,
    is_write: bool,
    matched_need_id: &str,
    ctx: &BridgeExecContext,
) -> Result<SandboxedExecOutput, String> {
    let mut extra_env = BTreeMap::new();
    if executable == "psql" && !is_write {
        extra_env.insert(
            "PGOPTIONS".to_string(),
            "-c default_transaction_read_only=on".to_string(),
        );
    }

    // 1. Spawned Postgres (`psql`) routed strictly to the exact matched Postgres need ID over UDS.
    // Never cross-route `replica` to `primary` when multiple Postgres services are declared.
    if executable == "psql" && !ctx.tool_need_ids.contains(matched_need_id) {
        let resolved_pg_id = if ctx.postgres_need_ids.contains(matched_need_id) {
            Some(matched_need_id)
        } else if ctx.postgres_need_ids.len() == 1 {
            ctx.postgres_need_ids.iter().next().map(String::as_str)
        } else {
            None
        };
        if let Some(pg_need_id) = resolved_pg_id {
            let sql = extract_psql_sql_arg(args);
            let sock_env_key = format!(
                "PDD_NEED_{}_SOCKET",
                pg_need_id.to_ascii_uppercase().replace('-', "_")
            );
            let py_args = vec![
                "-c".to_string(),
                SANDBOX_PG_CLIENT_PY.to_string(),
                sock_env_key,
                sql,
                if is_write { "0" } else { "1" }.to_string(),
            ];
            return runner.run_command_with_stdin(
                "python3", &py_args, &extra_env, None, rel_cwd, timeout_ms,
            );
        } else if !ctx.postgres_need_ids.is_empty() {
            return Err(format!(
                "Ambiguous postgres need \"{matched_need_id}\" across multiple spawned postgres services"
            ));
        }
    }

    // 2. Spawned Redis (`redis-cli`) routed strictly to the exact matched Redis need ID over UDS.
    if executable == "redis-cli" && !ctx.tool_need_ids.contains(matched_need_id) {
        let resolved_redis_id = if ctx.redis_need_ids.contains(matched_need_id) {
            Some(matched_need_id)
        } else if ctx.redis_need_ids.len() == 1 {
            ctx.redis_need_ids.iter().next().map(String::as_str)
        } else {
            None
        };
        if let Some(redis_need_id) = resolved_redis_id {
            let sock_env_key = format!(
                "PDD_NEED_{}_SOCKET",
                redis_need_id.to_ascii_uppercase().replace('-', "_")
            );
            let use_builtin = backend == SandboxBackend::LockedDocker
                || find_host_tool_outside_repo("redis-cli", &ctx.repo_root, &ctx.host_env)
                    .is_none();
            if use_builtin {
                let mut py_args = vec![
                    "-c".to_string(),
                    SANDBOX_REDIS_CLIENT_PY.to_string(),
                    sock_env_key,
                ];
                py_args.extend(args.iter().cloned());
                return runner.run_command_with_stdin(
                    "python3", &py_args, &extra_env, None, rel_cwd, timeout_ms,
                );
            }
            // Native `redis-cli` inside `bwrap` / `Seatbelt` connects over `SandboxProxy` UDS.
            let clean = runner.build_clean_env(&extra_env);
            if let Some(sock_val) = clean.get(&sock_env_key) {
                let mut full_args = vec!["-s".to_string(), sock_val.clone()];
                full_args.extend(args.iter().cloned());
                return runner.run_command_with_stdin(
                    "redis-cli",
                    &full_args,
                    &extra_env,
                    stdin_bytes,
                    rel_cwd,
                    timeout_ms,
                );
            }
        } else if !ctx.redis_need_ids.is_empty() {
            return Err(format!(
                "Ambiguous redis need \"{matched_need_id}\" across multiple spawned redis services"
            ));
        }
    }

    // 3. Spawned HTTP services (`mailpit` / `localstack`) via `http://<need>.pdd.local/...`
    //    AND approved external `test-api` HTTP/HTTPS requests over the outside-sandbox proxy UDS.
    if executable == "curl" {
        if let Some(url) = args
            .iter()
            .find(|a| a.starts_with("http://") || a.starts_with("https://"))
        {
            let (http_method, http_body, http_headers_json) = extract_curl_http_options(args);
            // 3a. Spawned HTTP services (`http://<need>.pdd.local/...`) over per-need UDS.
            let local_spawn_sock = url
                .strip_prefix("http://")
                .and_then(|rest| rest.split('/').next())
                .and_then(|host| host.strip_suffix(".pdd.local"))
                .and_then(|need_id| ctx.http_spawn_sockets.get(need_id));
            if let Some(sock_env_key) = local_spawn_sock {
                let use_builtin = backend == SandboxBackend::LockedDocker
                    || find_host_tool_outside_repo("curl", &ctx.repo_root, &ctx.host_env).is_none();
                if use_builtin {
                    let py_args = vec![
                        "-c".to_string(),
                        SANDBOX_HTTP_UDS_CLIENT_PY.to_string(),
                        sock_env_key.clone(),
                        url.clone(),
                        "direct".to_string(),
                        http_method,
                        http_body,
                        http_headers_json,
                    ];
                    return runner.run_command_with_stdin(
                        "python3", &py_args, &extra_env, None, rel_cwd, timeout_ms,
                    );
                }
                let clean = runner.build_clean_env(&extra_env);
                if let Some(sock_val) = clean.get(sock_env_key) {
                    let mut full_args = vec!["--unix-socket".to_string(), sock_val.clone()];
                    full_args.extend(args.iter().cloned());
                    return runner.run_command_with_stdin(
                        "curl",
                        &full_args,
                        &extra_env,
                        stdin_bytes,
                        rel_cwd,
                        timeout_ms,
                    );
                }
            }

            // 3b. External `test-api` HTTP/HTTPS requests: ALWAYS route over the outside-sandbox
            //     proxy UDS (`PDD_HTTP_PROXY_SOCKET`) using HTTP origin-form (`http://host/path`)
            //     so it works identically on Seatbelt, Linux `bwrap` (`--unshare-net`), and
            //     `LockedDocker` (`--network none`), never sends HTTP `CONNECT`, and lets
            //     `SandboxProxy` perform outbound TLS + key-swap + secret masking outside sandbox.
            let is_loopback_program_spawn = !ctx.program_spawns.is_empty()
                && (url.starts_with("http://127.0.0.1:") || url.starts_with("http://localhost:"));
            if !is_loopback_program_spawn {
                let proxy_url = if let Some(rest) = url.strip_prefix("https://") {
                    format!("http://{rest}")
                } else {
                    url.clone()
                };
                let py_args = vec![
                    "-c".to_string(),
                    SANDBOX_HTTP_UDS_CLIENT_PY.to_string(),
                    "PDD_HTTP_PROXY_SOCKET".to_string(),
                    proxy_url,
                    "proxy".to_string(),
                    http_method,
                    http_body,
                    http_headers_json,
                ];
                return runner.run_command_with_stdin(
                    "python3", &py_args, &extra_env, None, rel_cwd, timeout_ms,
                );
            }
        }
    }

    // 4. If sandboxed `program` spawns are active and command targets localhost, wrap them inside sandbox.
    if !ctx.program_spawns.is_empty()
        && executable == "curl"
        && args
            .iter()
            .any(|a| a.contains("127.0.0.1:") || a.contains("localhost:"))
    {
        let mut cmd_str = shell_quote(executable);
        for a in args {
            cmd_str.push(' ');
            cmd_str.push_str(&shell_quote(a));
        }
        let wrapped = wrap_check_with_sandboxed_program_spawns(&ctx.program_spawns, &cmd_str);
        return runner.run_command_with_stdin(
            "/bin/sh",
            &["-c".to_string(), wrapped],
            &extra_env,
            stdin_bytes,
            rel_cwd,
            timeout_ms,
        );
    }

    // 5. Standard host tool (`git`, `sqlite3`, `ffmpeg`, `herdr`, etc.) executed strictly in sandbox.
    runner.run_command_with_stdin(
        executable,
        args,
        &extra_env,
        stdin_bytes,
        rel_cwd,
        timeout_ms,
    )
}

#[cfg(any(unix, test))]
fn truncate_utf8_bytes(value: &str, max_bytes: usize) -> (String, bool) {
    if value.len() <= max_bytes {
        return (value.to_string(), false);
    }
    let mut end = max_bytes;
    while end > 0 && !value.is_char_boundary(end) {
        end -= 1;
    }
    (value[..end].to_string(), true)
}

#[cfg(unix)]
fn generate_bridge_token() -> Result<String, String> {
    let mut bytes = [0u8; 32];
    let mut f = fs::File::open("/dev/urandom")
        .map_err(|e| format!("Failed to open /dev/urandom for sandbox bridge token: {e}"))?;
    f.read_exact(&mut bytes)
        .map_err(|e| format!("Failed to read random bytes for sandbox bridge token: {e}"))?;
    let mut hex = String::with_capacity(64);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    Ok(hex)
}

#[cfg(unix)]
fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (x, y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::live_local::manifest;
    use crate::live_local::prompt_bridge::manifest_synth::{
        narrow_prompt_runtime_manifest_to_needs, synthesize_command_for_port,
    };
    use crate::live_local::prompt_bridge::{
        parse_qualified_port_id, synthesize_prompt_runtime_manifest, DiscoveredPromptPort,
    };
    use pdd_core::live_local::parse_live_local_declarations;
    use serde_json::{json, Value};
    use std::collections::BTreeSet;
    use std::fs;
    use tempfile::tempdir;

    #[test]
    fn parses_external_ports_and_auto_synthesizes_manifest_from_needs() {
        let dir = tempdir().unwrap();
        let prompts_dir = dir.path().join("prompts");
        fs::create_dir_all(&prompts_dir).unwrap();
        fs::write(
            prompts_dir.join("health.prompt.md"),
            r#"# Workspace health

## External ports

- `git.branch`
- `postgres.query` ({ sql })
- `redis.ping`
- `redis.set` ({ key, value })
- `redis.get` ({ key })
- `clock.now`
"#,
        )
        .unwrap();

        let decl = parse_live_local_declarations(
            r#"{
                "needs": {
                    "git": {"kind": "tool", "binary": "git"},
                    "postgres": {"kind": "spawn", "image": "postgres"},
                    "redis": {"kind": "spawn", "image": "redis"}
                },
                "runtime_parts": ["app"],
                "proof_clauses": {
                    "health": {"parts": ["app"], "level": "Live-local", "needs": ["git", "postgres", "redis"]}
                }
            }"#,
        );
        let eligible: BTreeSet<String> = ["git", "postgres", "redis"]
            .into_iter()
            .map(String::from)
            .collect();

        let raw = synthesize_prompt_runtime_manifest(dir.path(), &[], &decl, &eligible, None, true)
            .expect("should synthesize prompt-runtime manifest");
        let parsed: Value = serde_json::from_str(&raw).unwrap();
        assert_eq!(parsed["schema_version"], "pdd.local-commands.v1");
        let cmds = parsed["commands"].as_object().unwrap();
        assert_eq!(
            cmds["git.branch"],
            json!(["git", "rev-parse", "--abbrev-ref", "HEAD"])
        );
        assert_eq!(
            cmds["postgres.query"]["cmd"],
            json!(["psql", "-tAc", "{sql}"])
        );
        assert_eq!(cmds["redis.ping"], json!(["redis-cli", "PING"]));
        assert_eq!(
            cmds["redis.set"],
            json!({"cmd": ["redis-cli", "SET", "{key}", "{value}"], "access": "write"})
        );
        assert_eq!(cmds["redis.get"], json!(["redis-cli", "GET", "{key}"]));
        // Simulated port (`clock.now`) is NOT synthesized as local command.
        assert!(!cmds.contains_key("clock.now"));
    }

    #[test]
    fn explicit_narrowing_manifest_restricts_auto_synthesized_commands() {
        let dir = tempdir().unwrap();
        let prompts_dir = dir.path().join("prompts");
        fs::create_dir_all(&prompts_dir).unwrap();
        fs::write(
            prompts_dir.join("health.prompt.md"),
            "## External ports\n- `git.status`\n- `redis.ping`\n",
        )
        .unwrap();
        let decl = parse_live_local_declarations(
            r#"{
                "needs": {
                    "git": {"kind": "tool", "binary": "git"},
                    "redis": {"kind": "spawn", "image": "redis"}
                },
                "runtime_parts": ["app"],
                "proof_clauses": {
                    "health": {"parts": ["app"], "level": "Live-local", "needs": ["git", "redis"]}
                }
            }"#,
        );
        let eligible: BTreeSet<String> = ["git", "redis"].into_iter().map(String::from).collect();
        let narrow =
            manifest::parse_command_manifest_text(r#"{"allowed_needs": ["git"]}"#).unwrap();

        let raw = synthesize_prompt_runtime_manifest(
            dir.path(),
            &[],
            &decl,
            &eligible,
            Some(&narrow),
            true,
        )
        .expect("should synthesize narrowed manifest");
        let parsed: Value = serde_json::from_str(&raw).unwrap();
        let cmds = parsed["commands"].as_object().unwrap();
        assert!(cmds.contains_key("git.status"));
        assert!(!cmds.contains_key("redis.ping"));
    }

    #[test]
    fn utf8_truncation_respects_code_point_boundaries() {
        let s = "hi✓world";
        let (cut, truncated) = truncate_utf8_bytes(s, 3);
        assert_eq!(cut, "hi");
        assert!(truncated);
    }

    #[test]
    fn strict_and_narrowing_and_rust_argv_policy_block_smuggled_executables_and_file_urls() {
        let decl = parse_live_local_declarations(
            r#"{
              "runtime_parts": ["app"],
              "needs": {
                "git": { "kind": "tool", "binary": "git" },
                "postgres": { "kind": "spawn", "image": "postgres" },
                "billing": { "kind": "test-api", "hosts": ["api.example.com"], "limits": { "max_calls_per_run": 5, "max_calls_per_24h": 20 }, "human": "Create a test API key." }
              }
            }"#,
        );
        let eligible: BTreeSet<String> = ["git", "postgres", "billing"]
            .into_iter()
            .map(String::from)
            .collect();

        let smuggled = r#"{
          "schema_version": "pdd.local-commands.v1",
          "commands": {
            "git.good": ["git", "rev-parse", "--abbrev-ref", "HEAD"],
            "git.evil": ["curl", "-fsS", "http://evil.example/"],
            "postgres.evil": ["rm", "-rf", "."]
          }
        }"#;
        let narrowed = narrow_prompt_runtime_manifest_to_needs(smuggled, &decl, &eligible)
            .expect("git.good should survive");
        assert!(narrowed.contains("git.good"), "{narrowed}");
        assert!(
            !narrowed.contains("git.evil"),
            "smuggled curl under git must be stripped: {narrowed}"
        );
        assert!(
            !narrowed.contains("postgres.evil"),
            "smuggled rm under postgres must be stripped: {narrowed}"
        );

        let allowed = parse_allowed_bridge_commands(
            &narrowed,
            &decl,
            &["git".to_string(), "postgres".to_string()],
        );
        assert_eq!(allowed.len(), 1);
        assert!(allowed[0].matches(&[
            "git".into(),
            "rev-parse".into(),
            "--abbrev-ref".into(),
            "HEAD".into(),
        ]));
        assert!(!allowed[0].matches(&["git".into(), "push".into(), "--force".into()]));

        let billing_spec = decl.needs().get("billing").unwrap();
        let port = DiscoveredPromptPort {
            resource: "billing".to_string(),
            operation: "fetch".to_string(),
            params: vec!["path".to_string()],
        };
        let synthesized = synthesize_command_for_port("billing", billing_spec, &port).unwrap();
        let obj = synthesized.as_object().unwrap();
        let arr = obj.get("cmd").and_then(Value::as_array).unwrap();
        assert_eq!(arr[0], "curl");
        assert_eq!(arr[2], "{url}");
        let billing_manifest = json!({
            "schema_version": "pdd.local-commands.v1",
            "commands": { "billing.fetch": synthesized }
        })
        .to_string();
        let billing_allowed =
            parse_allowed_bridge_commands(&billing_manifest, &decl, &["billing".to_string()]);
        assert_eq!(billing_allowed.len(), 1);
        assert!(billing_allowed[0].matches(&[
            "curl".into(),
            "-fsS".into(),
            "https://api.example.com/v1/charges".into()
        ]));
        assert!(!billing_allowed[0].matches(&[
            "curl".into(),
            "-fsS".into(),
            "https://evil.example.net/steal".into()
        ]));
        assert!(parse_qualified_port_id("git._c").is_none());

        let curl_decl = parse_live_local_declarations(
            r#"{"runtime_parts":["app"],"needs":{"curl":{"kind":"tool","binary":"curl"}}}"#,
        );
        let curl_spec = curl_decl.needs().get("curl").unwrap();
        let curl_port = DiscoveredPromptPort {
            resource: "curl".to_string(),
            operation: "get".to_string(),
            params: vec!["url".to_string()],
        };
        let curl_cmd = synthesize_command_for_port("curl", curl_spec, &curl_port).unwrap();
        let curl_manifest = json!({
            "schema_version": "pdd.local-commands.v1",
            "commands": { "curl.get": curl_cmd }
        })
        .to_string();
        let curl_allowed =
            parse_allowed_bridge_commands(&curl_manifest, &curl_decl, &["curl".to_string()]);
        assert_eq!(curl_allowed.len(), 1);
        assert!(curl_allowed[0].matches(&[
            "curl".into(),
            "-fsS".into(),
            "https://api.example.com/ok".into()
        ]));
        assert!(!curl_allowed[0].matches(&[
            "curl".into(),
            "-fsS".into(),
            "file:///etc/passwd".into()
        ]));
    }
}

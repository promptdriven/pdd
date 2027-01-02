//! Wave 2 `pdd codex` parity integration & property tests (#4296):
//! 1. Stable `CODEX_HOME` (zero random `pane-*` dirs, stable Herdr `hooks.json`,
//!    deterministic `--account` pinned slot preserving `sessions` symlink on exit, dead-PID GC)
//! 2. Split-brain lock healing (`session_index.jsonl.lock`, `slash_command_usage.lock`,
//!    `slash_command_usage.json` merge, lock-only `mcp-oauth-locks/`) & un-isolated
//!    `installation_id` + `version.json`
//! 3. `stop_codex_app_server_daemon` `< 1 ms` fast-path without spawning `codex`
//! 4. Bounded `120s` warm-lease grace window across sequential runs + immediate clear on
//!    `logout`, `accounts pause/use`, and upstream `401`/`403` (while orphans never reuse)
//! 5. Aligned synthetic `id_token` claims matching `pdd_cloud` (`#10` contract)
//! 6. `codex 0.179.0` offline routing (`doctor`, `debug`, `queue`) & `fork` Herdr reporting

use pdd_accounts::config::codex_gateway::{
    build_codex_synthetic_id_token_claims, build_gateway_auth_json_for_seat,
    has_live_codex_app_server_daemon, stop_codex_app_server_daemon,
    stop_codex_app_server_daemon_if_running, sync_managed_codex_home_links,
};
use pdd_accounts::config::codex_mirror::is_isolated_codex_home_entry;
use pdd_accounts::core::types::base64url_decode;
use pdd_accounts::wrappers::codex::{
    gc_abandoned_codex_runtime_dirs, plan_codex_runtime_home_hygiene, prepare_runtime_codex_home,
    shared_codex_runtime_dir_path, PlanCodexRuntimeHomeHygieneInput,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, Mutex,
};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

struct MockParityState {
    accounts: Vec<Value>,
    lease_calls: usize,
    released_leases: Vec<String>,
    force_gateway_401: bool,
    next_lease: usize,
    seat_scoped_ids: bool,
}

struct MockParityCloud {
    origin: String,
    state: Arc<Mutex<MockParityState>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockParityCloud {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://127.0.0.1:{port}");
        let state = Arc::new(Mutex::new(MockParityState {
            accounts,
            lease_calls: 0,
            released_leases: Vec::new(),
            force_gateway_401: false,
            next_lease: 1,
            seat_scoped_ids: true,
        }));
        let stop = Arc::new(AtomicBool::new(false));
        let st_c = Arc::clone(&state);
        let stop_c = Arc::clone(&stop);
        let origin_c = origin.clone();
        let handle = thread::spawn(move || {
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
                        handle_http(&mut stream, &st_c, &origin_c);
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

impl Drop for MockParityCloud {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn handle_http(stream: &mut TcpStream, st_lock: &Arc<Mutex<MockParityState>>, origin: &str) {
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut first = String::new();
    if reader.read_line(&mut first).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = first.split_whitespace().collect();
    if parts.len() < 2 {
        return;
    }
    let method = parts[0];
    let full_path = parts[1];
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
    let mut body = vec![0u8; clen];
    if clen > 0 {
        let _ = reader.read_exact(&mut body);
    }

    let (status, resp_val) = {
        let mut st = st_lock.lock().unwrap();
        let path = full_path.split('?').next().unwrap_or(full_path);
        if method == "POST" && path == "/v1/accounts/lease" {
            st.lease_calls += 1;
            let req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
            let pref = req.get("preferred_label").and_then(Value::as_str);
            let acc = pref
                .and_then(|lbl| {
                    st.accounts
                        .iter()
                        .find(|a| a.get("label").and_then(Value::as_str) == Some(lbl))
                        .cloned()
                })
                .unwrap_or_else(|| st.accounts[0].clone());
            let lid = format!("lse_{}", st.next_lease);
            st.next_lease += 1;
            let plan = acc
                .get("plan_type")
                .and_then(Value::as_str)
                .unwrap_or("pro");
            let seat_scoped_ids = st.seat_scoped_ids;
            let mut reply = json!({
                "state": "leased",
                "account": acc,
                "lease": {
                    "lease_id": lid,
                    "delivery_mode": "gateway_grant",
                    "codex_gateway_token": format!("pddg_{lid}_seat_tok"),
                    "codex_gateway_url": format!("{origin}/v1/codex-gateway/{lid}"),
                    "codex_backend_api_url": format!("{origin}/v1/codex-gateway/backend-api"),
                    "expires_at": "2030-01-01T23:59:59.000Z",
                    "auto_rotate": pref.is_none(),
                    "plan_type": plan,
                }
            });
            // A legacy PDD Cloud never sends the capability flag at all.
            if seat_scoped_ids {
                reply["codex_seat_scoped_ids"] = json!(true);
            }
            (200u16, reply)
        } else if method == "POST"
            && path.starts_with("/v1/accounts/leases/")
            && path.ends_with("/release")
        {
            let lid = path
                .trim_start_matches("/v1/accounts/leases/")
                .trim_end_matches("/release")
                .to_string();
            st.released_leases.push(lid);
            (200, json!({"released": true}))
        } else if path.starts_with("/v1/codex-gateway/") {
            if st.force_gateway_401 {
                (401, json!({"error": "unauthorized"}))
            } else {
                (200, json!({"models": [{"slug": "gpt-5.4"}]}))
            }
        } else {
            (404, json!({"detail": "not_found"}))
        }
    };

    let text = resp_val.to_string();
    let raw = format!(
        "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}",
        text.len()
    );
    let _ = stream.write_all(raw.as_bytes());
    let _ = stream.flush();
}

fn write_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let p = dir.join(name);
    crate::test_executable::write_executable(&p, body, 0o755);
    p
}

fn base_env(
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
    env.insert("HOME".into(), home.to_string_lossy().into_owned());
    env.insert("PDD_STATE_DIR".into(), state.to_string_lossy().into_owned());
    env.insert(
        "PDD_CODEX_RUNTIME_ROOT".into(),
        rt_root.to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".into(), origin.to_string());
    env.insert("PDD_TOKEN".into(), "ghp_wave2_codex_parity_tok".into());
    env.insert(
        "PDD_CODEX_BIN".into(),
        fake_codex.to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".into(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );
    env
}

#[test]
fn replays_wave2_prompt_space_pure_steps_1_to_1() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let mut verified = 0usize;
    for scenario in [
        "test/runtime/codex-stable-home-locks-and-warm-lease.json",
        "test/runtime/codex-stable-home-locks-and-warm-lease.identity.json",
    ] {
        let raw = fs::read_to_string(root.join(scenario)).unwrap();
        let doc: Value = serde_json::from_str(&raw).unwrap();
        for step in doc["steps"].as_array().unwrap() {
            let op = step["op"].as_str().unwrap();
            let out_val = match op {
                "plan_codex_runtime_home_hygiene" => {
                    let inp: PlanCodexRuntimeHomeHygieneInput =
                        serde_json::from_value(step["input"].clone()).unwrap();
                    serde_json::to_value(plan_codex_runtime_home_hygiene(&inp)).unwrap()
                }
                "build_codex_synthetic_id_token_claims" => {
                    let i = &step["input"];
                    serde_json::to_value(build_codex_synthetic_id_token_claims(
                        i.get("account_id").and_then(Value::as_str),
                        i.get("account_id_hash12").and_then(Value::as_str),
                        i.get("label").and_then(Value::as_str),
                        i.get("plan_type").and_then(Value::as_str),
                        i.get("seat_scoped_ids").and_then(Value::as_bool) == Some(true),
                        i.get("auto_rotate").and_then(Value::as_bool),
                    ))
                    .unwrap()
                }
                _ => continue,
            };
            verified += 1;
            for assertions in step["checks"].as_object().unwrap().values() {
                for a in assertions.as_array().unwrap() {
                    let ptr = a[1].as_str().unwrap();
                    let expected = &a[3];
                    let actual = out_val.pointer(ptr).unwrap_or(&Value::Null);
                    assert_eq!(actual, expected, "step {} pointer {ptr}", step["id"]);
                }
            }
        }
    }
    assert_eq!(verified, 8);
}

#[test]
fn heals_split_brain_locks_merges_slash_usage_and_unisolates_non_secret_state() {
    assert!(!is_isolated_codex_home_entry("installation_id"));
    assert!(!is_isolated_codex_home_entry("version.json"));
    assert!(!is_isolated_codex_home_entry("session_index.jsonl.lock"));
    assert!(!is_isolated_codex_home_entry("slash_command_usage.lock"));
    assert!(!is_isolated_codex_home_entry("mcp-oauth-locks"));
    assert!(is_isolated_codex_home_entry("auth.json"));
    assert!(is_isolated_codex_home_entry("state_5.sqlite"));

    let tmp = tempdir().unwrap();
    let user = tmp.path().join("user-codex");
    let rt = tmp.path().join("pdd-codex-501");
    fs::create_dir_all(&user).unwrap();
    fs::create_dir_all(&rt).unwrap();

    // Populate user ~/.codex
    fs::write(
        user.join("auth.json"),
        r#"{"tokens":{"access_token":"PERSONAL"}}"#,
    )
    .unwrap();
    fs::write(user.join("session_index.jsonl"), "{}\n").unwrap();
    fs::write(user.join("session_index.jsonl.lock"), "").unwrap();
    fs::write(user.join("slash_command_usage.lock"), "").unwrap();
    fs::write(user.join("slash_command_usage.json"), r#"["model"]"#).unwrap();
    fs::write(user.join("installation_id"), "user-uuid-1234").unwrap();
    fs::write(user.join("version.json"), r#"{"latest":"0.179.0"}"#).unwrap();
    fs::create_dir_all(user.join("mcp-oauth-locks")).unwrap();
    fs::write(user.join("mcp-oauth-locks/file-store.lock"), "").unwrap();
    fs::write(user.join("state_5.sqlite"), "sqlite").unwrap();

    // Populate stale split-brain regular files/dirs in runtime dir
    fs::write(rt.join("session_index.jsonl.lock"), "stale-lock").unwrap();
    fs::write(rt.join("slash_command_usage.lock"), "stale-lock").unwrap();
    fs::write(
        rt.join("slash_command_usage.json"),
        r#"["model","resume","fork"]"#,
    )
    .unwrap();
    fs::write(rt.join("installation_id"), "stale-rt-uuid").unwrap();
    fs::write(rt.join("version.json"), r#"{"latest":"0.170.0"}"#).unwrap();
    fs::create_dir_all(rt.join("mcp-oauth-locks")).unwrap();
    fs::write(rt.join("mcp-oauth-locks/file-store.lock"), "stale").unwrap();

    let _ = prepare_runtime_codex_home(&user, &rt).unwrap();

    for healed in [
        "session_index.jsonl.lock",
        "slash_command_usage.lock",
        "slash_command_usage.json",
        "installation_id",
        "version.json",
        "mcp-oauth-locks",
    ] {
        let p = rt.join(healed);
        assert!(
            fs::symlink_metadata(&p).unwrap().file_type().is_symlink(),
            "{healed} must be healed into a symlink to user ~/.codex"
        );
        assert_eq!(fs::read_link(&p).unwrap(), user.join(healed));
    }

    // Verify slash_command_usage.json merged safely before symlinking
    let merged: Value =
        serde_json::from_str(&fs::read_to_string(user.join("slash_command_usage.json")).unwrap())
            .unwrap();
    assert_eq!(merged, json!(["model", "resume", "fork"]));

    // Personal auth.json & SQLite remain isolated
    assert!(!rt.join("auth.json").exists());
    assert!(!rt.join("state_5.sqlite").exists());
    assert!(fs::read_to_string(user.join("auth.json"))
        .unwrap()
        .contains("PERSONAL"));

    // Negative safety check: mcp-oauth-locks containing non-lock user file must NOT be deleted!
    let rt2 = tmp.path().join("pdd-codex-502");
    fs::create_dir_all(rt2.join("mcp-oauth-locks")).unwrap();
    fs::write(rt2.join("mcp-oauth-locks/keep-me.txt"), "important").unwrap();
    sync_managed_codex_home_links(&user, &rt2, &[], &BTreeSet::new());
    assert!(
        !fs::symlink_metadata(rt2.join("mcp-oauth-locks"))
            .unwrap()
            .file_type()
            .is_symlink(),
        "non-lock-only mcp-oauth-locks dir must not be deleted"
    );
    assert_eq!(
        fs::read_to_string(rt2.join("mcp-oauth-locks/keep-me.txt")).unwrap(),
        "important"
    );
}

#[test]
fn stop_codex_app_server_daemon_short_circuits_without_spawning_when_absent() {
    let tmp = tempdir().unwrap();
    let rt = tmp.path().join("rt");
    fs::create_dir_all(&rt).unwrap();
    let spy_log = tmp.path().join("spawned.log");
    let spy_bin = write_script(
        tmp.path(),
        "spy-codex",
        &format!(
            "#!/bin/sh\necho \"$*\" >> \"{}\"\nexit 0\n",
            spy_log.display()
        ),
    );
    let env = BTreeMap::from([(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    )]);

    // 1. No daemon socket and no daemon pid -> fast-path (< 1ms, 0 spawns).
    assert!(!has_live_codex_app_server_daemon(&rt));
    let t0 = Instant::now();
    assert!(stop_codex_app_server_daemon_if_running(
        &rt,
        &env,
        Some(spy_bin.to_str().unwrap())
    ));
    let elapsed = t0.elapsed();
    assert!(
        elapsed < Duration::from_millis(50),
        "fast-path took unexpectedly long: {elapsed:?}"
    );
    assert!(
        !spy_log.exists(),
        "must not spawn codex when no daemon exists"
    );

    // 2. Stale dead PID file -> still 0 spawns.
    fs::create_dir_all(rt.join("app-server-daemon")).unwrap();
    fs::write(rt.join("app-server-daemon/daemon.pid"), "999999\n").unwrap();
    assert!(!has_live_codex_app_server_daemon(&rt));
    assert!(stop_codex_app_server_daemon_if_running(
        &rt,
        &env,
        Some(spy_bin.to_str().unwrap())
    ));
    assert!(
        !spy_log.exists(),
        "must not spawn codex for dead daemon PID"
    );

    // 2b. Unconditional stop_codex_app_server_daemon (used by `pdd accounts import`) still invokes codex.
    assert!(stop_codex_app_server_daemon(
        &rt,
        &env,
        Some(spy_bin.to_str().unwrap())
    ));
    assert_eq!(
        fs::read_to_string(&spy_log).unwrap().trim(),
        "app-server daemon stop"
    );
    fs::remove_file(&spy_log).unwrap();

    // 3. Live PID file -> DOES spawn `codex app-server daemon stop`.
    fs::write(
        rt.join("app-server-daemon/daemon.pid"),
        format!("{}\n", std::process::id()),
    )
    .unwrap();
    assert!(has_live_codex_app_server_daemon(&rt));
    assert!(stop_codex_app_server_daemon_if_running(
        &rt,
        &env,
        Some(spy_bin.to_str().unwrap())
    ));
    assert_eq!(
        fs::read_to_string(&spy_log).unwrap().trim(),
        "app-server daemon stop"
    );

    // 4. Control socket file present -> DOES spawn `codex app-server daemon stop`.
    fs::remove_file(rt.join("app-server-daemon/daemon.pid")).unwrap();
    fs::remove_file(&spy_log).unwrap();
    fs::create_dir_all(rt.join("app-server-control")).unwrap();
    fs::write(rt.join("app-server-control/app-server-control.sock"), "").unwrap();
    assert!(has_live_codex_app_server_daemon(&rt));
    assert!(stop_codex_app_server_daemon_if_running(
        &rt,
        &env,
        Some(spy_bin.to_str().unwrap())
    ));
    assert_eq!(
        fs::read_to_string(&spy_log).unwrap().trim(),
        "app-server daemon stop"
    );
}

#[test]
fn dead_pid_gc_removes_abandoned_login_dirs_and_leaves_legacy_panes_to_rollout_repair() {
    let tmp = tempdir().unwrap();
    let rt_root = tmp.path().join("codex-runtime");
    fs::create_dir_all(&rt_root).unwrap();
    let uid = pdd_infra::fs_safe::current_uid();

    // Abandoned pane dir (dead PID) + abandoned login dir (dead PID)
    fs::create_dir_all(rt_root.join("pane-dead01/pids")).unwrap();
    fs::write(rt_root.join("pane-dead01/pids/999999"), "{}").unwrap();
    fs::create_dir_all(rt_root.join("pdd-codex-login-dead01")).unwrap();
    fs::write(
        rt_root.join("pdd-codex-login-dead01/lease.json"),
        r#"{"pid":999999}"#,
    )
    .unwrap();

    // Live pane dir (current PID) -> must keep!
    let live_pid = std::process::id();
    fs::create_dir_all(rt_root.join("pane-live01/pids")).unwrap();
    fs::write(rt_root.join(format!("pane-live01/pids/{live_pid}")), "{}").unwrap();

    // Symlinked pane-* -> must NEVER follow or delete target!
    let outside = tmp.path().join("outside-keep");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("secret.txt"), "keep").unwrap();
    #[cfg(unix)]
    symlink(&outside, rt_root.join("pane-symlink")).unwrap();

    // Stable pinned slot & shared runtime dir -> must NEVER delete!
    fs::create_dir_all(rt_root.join("pdd-codex-pin-501-abc123def456")).unwrap();
    fs::create_dir_all(rt_root.join(format!("pdd-codex-{uid}"))).unwrap();

    let now_s = pdd_accounts::core::types::now_epoch_ms() / 1000;
    let removed = gc_abandoned_codex_runtime_dirs(&rt_root, uid, now_s);
    assert_eq!(removed, vec!["pdd-codex-login-dead01".to_string()]);
    // Legacy panes may still back history rows; only rollout repair may remove them.
    assert!(rt_root.join("pane-dead01").exists());
    assert!(!rt_root.join("pdd-codex-login-dead01").exists());
    assert!(rt_root.join("pane-live01").exists());
    assert!(rt_root.join("pdd-codex-pin-501-abc123def456").exists());
    assert!(rt_root.join(format!("pdd-codex-{uid}")).exists());
    assert_eq!(
        fs::read_to_string(outside.join("secret.txt")).unwrap(),
        "keep"
    );
}

#[test]
fn end_to_end_stable_homes_warm_lease_id_token_claims_and_0179_offline_subcommands() {
    let server = MockParityCloud::start(vec![
        json!({
            "account_id": "acc_cx6",
            "label": "Team CX / 6!",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "plan_type": "Business"
        }),
        json!({
            "account_id": "acc_beta",
            "label": "beta",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "plan_type": "pro"
        }),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");

    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
echo "CODEX_HOME=${CODEX_HOME:-}"
echo "HERDR_WRAPPER=${HERDR_PDD_WRAPPER:-}"
if [ -n "${CODEX_HOME:-}" ] && [ -L "$CODEX_HOME/hooks.json" ]; then
  echo "HOOKS_IS_SYMLINK=yes"
elif [ -n "${CODEX_HOME:-}" ] && [ -f "$CODEX_HOME/hooks.json" ]; then
  echo "HOOKS_IS_SYMLINK=no"
fi
if [ -n "${CODEX_HOME:-}" ] && [ -f "$CODEX_HOME/auth.json" ]; then
  echo "AUTH_JSON=$(cat "$CODEX_HOME/auth.json" | tr -d '\n')"
fi
echo "REFRESH_URL=${CODEX_REFRESH_TOKEN_URL_OVERRIDE:-}"
if [ -n "${CODEX_HOME:-}" ] && [ -f "$CODEX_HOME/.pdd-herdr-hook" ]; then
  IDX=$(cat "$CODEX_HOME/.pdd-herdr-hook")
  echo "HERDR_HOOK_INDEX=$IDX"
  if [ "${APPROVE_HERDR:-0}" = "1" ]; then
    printf '\n[hooks.state."%s/hooks.json:session_start:%s:0"]\ntrusted_hash = "sha256:injected"\n' "$CODEX_HOME" "$IDX" >> "$CODEX_HOME/config.toml"
  fi
fi
if [ "${WRITE_ROLLOUT:-0}" = "1" ] && [ -n "${CODEX_HOME:-}" ]; then
  mkdir -p "$CODEX_HOME/sessions/2026/12/21"
  echo '{"type":"session_meta"}' > "$CODEX_HOME/sessions/2026/12/21/rollout-pinned.jsonl"
  echo "ROLLOUT_PATH=$CODEX_HOME/sessions/2026/12/21/rollout-pinned.jsonl"
fi
if [ "${HIT_PROXY:-0}" = "1" ]; then
  BASE=""
  for arg in "$@"; do
    case "$arg" in
      chatgpt_base_url=*) BASE=$(printf '%s' "${arg#chatgpt_base_url=}" | tr -d '"') ;;
    esac
  done
  STATUS=$(curl -s -o /dev/null -w '%{http_code}' -H "Authorization: Bearer $CODEX_CONNECTORS_TOKEN" "$BASE/codex/models?client_version=0.179.0")
  echo "PROXY_STATUS=$STATUS"
fi
exit 0
"#,
    );

    let env = base_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    fs::write(
        home.join(".codex/hooks.json"),
        r#"{"hooks":{"SessionStart":[{"hooks":[{"type":"command","command":"personal"}]}]}}"#,
    )
    .unwrap();
    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");

    // 1. Offline 0.179.0 subcommands (`doctor`, `debug`, `queue`) make ZERO Cloud lease calls!
    for args in [
        vec!["doctor", "--summary"],
        vec!["debug", "models"],
        vec!["queue", "--thread", "t1", "--message", "hi"],
    ] {
        let out = Command::new(pdd_codex_bin)
            .args(&args)
            .current_dir(tmp.path())
            .env_clear()
            .envs(&env)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "args={args:?}");
    }
    assert_eq!(
        server.state.lock().unwrap().lease_calls,
        0,
        "doctor/debug/queue must make 0 Cloud lease calls"
    );

    // 2. First unpinned exec acquires 1 lease, keeps warm lease on clean exit (0 releases),
    //    and keeps rotation-invariant acct_pdd_gateway claims even when gateway advertises codex_seat_scoped_ids!
    let r1 = Command::new(pdd_codex_bin)
        .args(["exec", "first"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(r1.status.code(), Some(0));
    let out1 = String::from_utf8_lossy(&r1.stdout);
    assert_eq!(server.state.lock().unwrap().lease_calls, 1);
    assert!(
        server.state.lock().unwrap().released_leases.is_empty(),
        "clean exit should enter 120s warm lease grace instead of releasing"
    );

    // Verify rotation-invariant gateway synthetic id_token JWT claims for auto_rotate=true!
    let auth_line = out1.lines().find(|l| l.starts_with("AUTH_JSON=")).unwrap();
    let auth_val: Value = serde_json::from_str(auth_line.trim_start_matches("AUTH_JSON=")).unwrap();
    assert_eq!(auth_val["tokens"]["account_id"], "acct_pdd_gateway");
    let jwt = auth_val["tokens"]["id_token"].as_str().unwrap();
    let jwt_parts: Vec<&str> = jwt.split('.').collect();
    let payload_bytes = base64url_decode(jwt_parts[1]).unwrap();
    let payload: Value = serde_json::from_slice(&payload_bytes).unwrap();
    assert_eq!(payload["exp"], 4_102_444_800i64);
    assert_eq!(payload["iat"], 1_700_000_000i64);
    assert_eq!(payload["sub"], "user_pdd_gateway");
    assert!(payload.get("email").is_none());
    assert_eq!(
        payload["https://api.openai.com/auth"]["chatgpt_account_id"],
        "acct_pdd_gateway"
    );
    assert_eq!(
        payload["https://api.openai.com/auth"]["chatgpt_user_id"],
        "user_pdd_gateway"
    );
    assert_eq!(
        payload["https://api.openai.com/auth"]["chatgpt_plan_type"],
        "team"
    );
    let refresh1 = out1
        .lines()
        .find_map(|l| l.strip_prefix("REFRESH_URL="))
        .unwrap_or_default();
    assert!(
        !refresh1.contains("codex_seat_scoped_ids="),
        "auto_rotate lease must omit codex_seat_scoped_ids=1 on refresh URL: {refresh1}"
    );

    // 3. Second rapid sequential exec REUSES warm lease (still 1 total Cloud lease call!).
    let r2 = Command::new(pdd_codex_bin)
        .args(["exec", "second"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(r2.status.code(), Some(0));
    assert_eq!(
        server.state.lock().unwrap().lease_calls,
        1,
        "rapid sequential run must reuse bounded warm lease with 0 Cloud calls"
    );

    // 4. Upstream 401 via loopback proxy IMMEDIATELY clears warm lease so next run re-leases!
    server.state.lock().unwrap().force_gateway_401 = true;
    let mut env_401 = env.clone();
    env_401.insert("HIT_PROXY".into(), "1".into());
    let r_401 = Command::new(pdd_codex_bin)
        .args(["exec", "trigger-401"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env_401)
        .output()
        .unwrap();
    assert_eq!(r_401.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&r_401.stdout).contains("PROXY_STATUS=401"));
    let shared_dir = shared_codex_runtime_dir_path(&env, None, None);
    assert!(
        !shared_dir.join("lease.json").exists(),
        "upstream 401 must immediately clear warm lease.json"
    );

    server.state.lock().unwrap().force_gateway_401 = false;
    let r3 = Command::new(pdd_codex_bin)
        .args(["exec", "after-401"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(r3.status.code(), Some(0));
    assert_eq!(
        server.state.lock().unwrap().lease_calls,
        2,
        "after 401 cleared warm lease, next launch must acquire a fresh lease"
    );

    // 5. `pdd-codex logout` immediately clears warm lease + calls release!
    let logout = Command::new(pdd_codex_bin)
        .arg("logout")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(logout.status.code(), Some(0));
    assert!(!shared_dir.join("lease.json").exists());
    assert!(!shared_dir.join("auth.json").exists());
    assert!(server
        .state
        .lock()
        .unwrap()
        .released_leases
        .contains(&"lse_2".to_string()));

    // 6. Herdr launch uses ONE stable `pdd-codex-<uid>` home (ZERO `pane-*` dirs!) and keeps personal hooks untouched.
    let mut herdr_env = env.clone();
    herdr_env.insert("HERDR_ENV".into(), "1".into());
    herdr_env.insert("HERDR_PANE_ID".into(), "pane-1".into());
    herdr_env.insert(
        "HERDR_SOCKET_PATH".into(),
        tmp.path()
            .join("nonexistent-herdr.sock")
            .display()
            .to_string(),
    );
    herdr_env.insert("APPROVE_HERDR".into(), "1".into());
    let h1 = Command::new(pdd_codex_bin)
        .args(["fork", "session-fork-99"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&herdr_env)
        .output()
        .unwrap();
    assert_eq!(h1.status.code(), Some(0));
    let hout = String::from_utf8_lossy(&h1.stdout);
    // The injected group follows the one personal SessionStart group.
    assert!(hout.contains("HERDR_HOOK_INDEX=1"), "{hout}");
    assert!(
        !shared_dir.join(".pdd-herdr-hook").exists(),
        "marker is removed when the hooks link is restored"
    );
    let user_cfg = fs::read_to_string(home.join(".codex/config.toml")).unwrap_or_default();
    assert!(
        !user_cfg.contains("hooks.json:session_start:1:0"),
        "the injected Herdr hook approval must never reach personal config: {user_cfg}"
    );
    assert!(
        hout.contains(&format!("CODEX_HOME={}", shared_dir.display())),
        "Herdr launch must use stable shared CODEX_HOME, not pane-*: {hout}"
    );
    assert!(hout.contains("HERDR_WRAPPER=codex"), "{hout}");
    assert!(hout.contains("HOOKS_IS_SYMLINK=no"), "{hout}");
    let pane_dirs: Vec<_> = fs::read_dir(&rt_root)
        .unwrap()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().starts_with("pane-"))
        .collect();
    assert!(pane_dirs.is_empty(), "must never create random pane-* dirs");

    // Non-Herdr launch after Herdr exit sees hooks.json cleanly restored as symlink to ~/.codex/hooks.json!
    let non_herdr = Command::new(pdd_codex_bin)
        .args(["hello"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(non_herdr.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&non_herdr.stdout).contains("HOOKS_IS_SYMLINK=yes"));
    assert_eq!(
        fs::read_to_string(home.join(".codex/hooks.json")).unwrap(),
        r#"{"hooks":{"SessionStart":[{"hooks":[{"type":"command","command":"personal"}]}]}}"#
    );

    // 7. Pinned `--account beta` uses ONE deterministic slot dir across runs, unlinks auth+lease on exit,
    //    and preserves `sessions` symlink so `rollout_path` STILL resolves after exit!
    let mut pin_env = env.clone();
    pin_env.insert("WRITE_ROLLOUT".into(), "1".into());
    let p1 = Command::new(pdd_codex_bin)
        .args(["--account", "beta", "exec", "pinned-1"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&pin_env)
        .output()
        .unwrap();
    assert_eq!(p1.status.code(), Some(0));
    let p1_out = String::from_utf8_lossy(&p1.stdout);
    let pin_home_1 = p1_out
        .lines()
        .find(|l| l.starts_with("CODEX_HOME="))
        .unwrap()
        .trim_start_matches("CODEX_HOME=")
        .to_string();
    let rollout_path = p1_out
        .lines()
        .find(|l| l.starts_with("ROLLOUT_PATH="))
        .unwrap()
        .trim_start_matches("ROLLOUT_PATH=")
        .to_string();
    assert!(pin_home_1.contains("pdd-codex-pin-"), "{pin_home_1}");
    // Pinned (`--account beta`, auto_rotate=false) MUST keep seat-scoped acct_pdd_<hash12>
    // and opt the refresh URL into `codex_seat_scoped_ids=1`!
    let pin_auth_line = p1_out
        .lines()
        .find(|l| l.starts_with("AUTH_JSON="))
        .unwrap();
    let pin_auth: Value =
        serde_json::from_str(pin_auth_line.trim_start_matches("AUTH_JSON=")).unwrap();
    let mut beta_hasher = Sha256::new();
    beta_hasher.update(b"acc_beta");
    let beta_h = &format!("{:x}", beta_hasher.finalize())[..12];
    let expected_beta_acct = format!("acct_pdd_{beta_h}");
    let expected_beta_user = format!("user_pdd_{beta_h}");
    assert_eq!(pin_auth["tokens"]["account_id"], expected_beta_acct);
    let pin_jwt = pin_auth["tokens"]["id_token"].as_str().unwrap();
    let pin_payload: Value =
        serde_json::from_slice(&base64url_decode(pin_jwt.split('.').nth(1).unwrap()).unwrap())
            .unwrap();
    assert_eq!(pin_payload["sub"], expected_beta_user);
    assert_eq!(pin_payload["email"], "beta@pdd.local");
    assert_eq!(
        pin_payload["https://api.openai.com/auth"]["chatgpt_account_id"],
        expected_beta_acct
    );
    let pin_refresh = p1_out
        .lines()
        .find_map(|l| l.strip_prefix("REFRESH_URL="))
        .unwrap_or_default();
    assert!(
        pin_refresh.ends_with("codex_seat_scoped_ids=1"),
        "pinned seat-scoped lease must opt the refresh URL into seat-scoped claims: {pin_refresh}"
    );
    assert!(
        Path::new(&rollout_path).exists(),
        "pinned rollout_path must STILL resolve after pinned exit!"
    );
    assert!(
        !Path::new(&pin_home_1).join("auth.json").exists(),
        "pinned auth.json must be unlinked on exit"
    );
    assert!(
        !Path::new(&pin_home_1).join("lease.json").exists(),
        "pinned lease.json must be unlinked on exit"
    );

    let p2 = Command::new(pdd_codex_bin)
        .args(["--account", "beta", "exec", "pinned-2"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(p2.status.code(), Some(0));
    let pin_home_2 = String::from_utf8_lossy(&p2.stdout)
        .lines()
        .find(|l| l.starts_with("CODEX_HOME="))
        .unwrap()
        .trim_start_matches("CODEX_HOME=")
        .to_string();
    assert_eq!(
        pin_home_1, pin_home_2,
        "sequential --account beta runs must reuse the same deterministic pinned slot"
    );

    // 8. Blank label omits `email` key from JWT payload.
    let auth_no_label = build_gateway_auth_json_for_seat(
        "pddg_tok",
        Some("pro"),
        Some("acc_1"),
        Some("!!!"),
        true,
        Some(1_750_000_000_000),
    );
    let jwt_no_label = auth_no_label["tokens"]["id_token"].as_str().unwrap();
    let pl_no_label: Value =
        serde_json::from_slice(&base64url_decode(jwt_no_label.split('.').nth(1).unwrap()).unwrap())
            .unwrap();
    assert!(pl_no_label.get("email").is_none());
}

#[cfg(unix)]
#[test]
fn herdr_fork_and_resume_report_session_id_over_live_unix_socket() {
    use std::os::unix::net::UnixListener;

    let server = MockParityCloud::start(vec![json!({
        "account_id": "acc_herdr",
        "label": "herdr-seat",
        "provider": "codex",
        "state": "ready",
        "is_owner": true,
        "plan_type": "pro"
    })]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    let fake_codex = write_script(tmp.path(), "fake-codex", "#!/bin/sh\nsleep 0.15\nexit 0\n");

    let sock_path = tmp.path().join("herdr.sock");
    let listener = UnixListener::bind(&sock_path).unwrap();
    listener.set_nonblocking(true).unwrap();
    let received: Arc<Mutex<Vec<Value>>> = Arc::new(Mutex::new(Vec::new()));
    let stop = Arc::new(AtomicBool::new(false));
    let recv_c = Arc::clone(&received);
    let stop_c = Arc::clone(&stop);
    let srv = thread::spawn(move || {
        while !stop_c.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let mut line = String::new();
                    if BufReader::new(&stream).read_line(&mut line).is_ok() {
                        let _ = writeln!(stream, r#"{{"result":{{}}}}"#);
                        if let Ok(v) = serde_json::from_str::<Value>(&line) {
                            recv_c.lock().unwrap().push(v);
                        }
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                }
                Err(_) => break,
            }
        }
    });

    let mut env = base_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    env.insert("HERDR_ENV".into(), "1".into());
    env.insert("HERDR_PANE_ID".into(), "pane-fork-1".into());
    env.insert(
        "HERDR_SOCKET_PATH".into(),
        sock_path.to_string_lossy().into_owned(),
    );

    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    for (sub, sid) in [("resume", "codex-resume-11"), ("fork", "codex-fork-22")] {
        let out = Command::new(pdd_codex_bin)
            .args([sub, sid])
            .current_dir(tmp.path())
            .env_clear()
            .envs(&env)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0));
    }

    let deadline = Instant::now() + Duration::from_secs(3);
    while received.lock().unwrap().len() < 2 && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    stop.store(true, Ordering::Relaxed);
    let _ = srv.join();

    let msgs = received.lock().unwrap();
    let resume_argvs: Vec<Value> = msgs
        .iter()
        .map(|m| m["params"]["resume_argv"].clone())
        .collect();
    assert!(
        resume_argvs.contains(&json!(["pdd", "codex", "resume", "codex-resume-11"])),
        "{resume_argvs:?}"
    );
    assert!(
        resume_argvs.contains(&json!(["pdd", "codex", "resume", "codex-fork-22"])),
        "{resume_argvs:?}"
    );
}

#[test]
fn new_client_against_legacy_cloud_keeps_gateway_identity_and_plain_refresh_url() {
    let server = MockParityCloud::start(vec![json!({
        "account_id": "acc_cx6",
        "label": "Team CX / 6!",
        "provider": "codex",
        "state": "ready",
        "is_owner": true,
        "plan_type": "Business"
    })]);
    server.state.lock().unwrap().seat_scoped_ids = false;
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");
    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
echo "AUTH_JSON=$(cat "$CODEX_HOME/auth.json" | tr -d '\n')"
echo "LEASE_JSON=$(cat "$CODEX_HOME/lease.json" | tr -d '\n')"
echo "REFRESH_URL=${CODEX_REFRESH_TOKEN_URL_OVERRIDE:-}"
exit 0
"#,
    );
    let mut env = base_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    env.insert("PDD_CODEX_WARM_LEASE_GRACE_SECONDS".into(), "0".into());
    let out = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
        .args(["exec", "legacy"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = |key: &str| {
        stdout
            .lines()
            .find_map(|l| l.strip_prefix(key))
            .unwrap_or_default()
            .to_string()
    };
    let auth: Value = serde_json::from_str(&line("AUTH_JSON=")).unwrap();
    assert_eq!(auth["tokens"]["account_id"], "acct_pdd_gateway");
    let jwt = auth["tokens"]["id_token"].as_str().unwrap();
    let payload: Value =
        serde_json::from_slice(&base64url_decode(jwt.split('.').nth(1).unwrap()).unwrap()).unwrap();
    let claims = &payload["https://api.openai.com/auth"];
    assert_eq!(claims["chatgpt_account_id"], "acct_pdd_gateway");
    assert_eq!(claims["chatgpt_user_id"], "user_pdd_gateway");
    assert_eq!(payload["sub"], "user_pdd_gateway");
    assert_eq!(claims["chatgpt_plan_type"], "team");
    assert!(
        payload.get("email").is_none(),
        "legacy identity carries no seat email"
    );
    let lease: Value = serde_json::from_str(&line("LEASE_JSON=")).unwrap();
    assert_eq!(lease["codex_seat_scoped_ids"], false);
    assert!(
        !line("REFRESH_URL=").contains("codex_seat_scoped_ids"),
        "legacy cloud refresh URL stays unchanged"
    );
}

#[test]
fn codex_refresh_url_scope_and_capability_flag_detection() {
    use pdd_accounts::config::codex_gateway::{
        codex_refresh_url_for_scope, codex_seat_scoped_ids_enabled,
    };
    let base = "https://accounts.example/v1/codex-gateway/lse_1/oauth/token";
    assert_eq!(codex_refresh_url_for_scope(base, false), base);
    assert_eq!(
        codex_refresh_url_for_scope(base, true),
        format!("{base}?codex_seat_scoped_ids=1")
    );
    assert_eq!(
        codex_refresh_url_for_scope(&format!("{base}?a=1"), true),
        format!("{base}?a=1&codex_seat_scoped_ids=1")
    );
    let already = format!("{base}?codex_seat_scoped_ids=1");
    assert_eq!(codex_refresh_url_for_scope(&already, true), already);
    // Explicitly pinned (auto_rotate: false) with codex_seat_scoped_ids: true -> enabled.
    assert!(codex_seat_scoped_ids_enabled(
        &json!({"codex_seat_scoped_ids": true, "auto_rotate": false})
    ));
    assert!(codex_seat_scoped_ids_enabled(
        &json!({"codex_seat_scoped_ids": true, "lease": {"auto_rotate": false}})
    ));
    assert!(codex_seat_scoped_ids_enabled(
        &json!({"lease": {"codex_seat_scoped_ids": true, "auto_rotate": false}})
    ));
    // Auto-rotating or unspecified/null auto_rotate -> fail closed!
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"codex_seat_scoped_ids": true})
    ));
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"lease": {"codex_seat_scoped_ids": true}})
    ));
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"codex_seat_scoped_ids": true, "auto_rotate": true})
    ));
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"codex_seat_scoped_ids": true, "lease": {"auto_rotate": true}})
    ));
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"codex_seat_scoped_ids": true, "lease": {"auto_rotate": null}})
    ));
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"auto_rotate": true, "lease": {"codex_seat_scoped_ids": true, "auto_rotate": false}})
    ));
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"codex_seat_scoped_ids": "true", "auto_rotate": false})
    ));
    assert!(!codex_seat_scoped_ids_enabled(
        &json!({"lease": {"auto_rotate": false}})
    ));
}

#[cfg(unix)]
#[test]
fn e2e_auto_rotate_survives_server_seat_rotation_and_recovers_drifted_dir() {
    use pdd_accounts::wrappers::codex::apply_codex_heartbeat_refresh;
    use std::os::unix::fs::PermissionsExt;

    let server = MockParityCloud::start(vec![
        json!({
            "account_id": "acc_seat_a",
            "label": "seat-a",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "plan_type": "Business"
        }),
        json!({
            "account_id": "acc_seat_b",
            "label": "seat-b",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "plan_type": "pro"
        }),
    ]);
    // Even if an older gateway returns codex_seat_scoped_ids: true on auto_rotate leases,
    // the CLI must keep auto_rotate on acct_pdd_gateway while pinned stays seat-scoped.
    server.state.lock().unwrap().seat_scoped_ids = true;

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");

    let ready_marker = tmp.path().join("sibling-ready");
    let exit_marker = tmp.path().join("sibling-exit");
    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        &format!(
            r#"#!/bin/sh
echo "AUTH_JSON=$(cat "$CODEX_HOME/auth.json" | tr -d '\n')"
echo "LEASE_JSON=$(cat "$CODEX_HOME/lease.json" | tr -d '\n')"
echo "REFRESH_URL=${{CODEX_REFRESH_TOKEN_URL_OVERRIDE:-}}"
if [ "${{HOLD_SIBLING:-0}}" = "1" ]; then
  touch "{}"
  while [ ! -f "{}" ]; do sleep 0.02; done
fi
exit 0
"#,
            ready_marker.display(),
            exit_marker.display(),
        ),
    );

    let env = base_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");

    // 1. Start sibling #1 (unpinned, auto_rotate: true) on seat-a.
    let mut env_sib1 = env.clone();
    env_sib1.insert("HOLD_SIBLING".into(), "1".into());
    let sib1 = Command::new(pdd_codex_bin)
        .args(["exec", "hold-sibling"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env_sib1)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();

    let deadline = Instant::now() + Duration::from_secs(5);
    while !ready_marker.exists() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(20));
    }
    assert!(ready_marker.exists(), "sibling #1 did not start in time");
    assert_eq!(server.state.lock().unwrap().lease_calls, 1);

    let shared_dir = shared_codex_runtime_dir_path(&env, None, None);
    let lease_before: Value =
        serde_json::from_str(&fs::read_to_string(shared_dir.join("lease.json")).unwrap()).unwrap();
    let auth_before: Value =
        serde_json::from_str(&fs::read_to_string(shared_dir.join("auth.json")).unwrap()).unwrap();
    assert_eq!(lease_before["account_id"], "acc_seat_a");
    assert_eq!(lease_before["codex_seat_scoped_ids"], false);
    assert_eq!(auth_before["tokens"]["account_id"], "acct_pdd_gateway");

    // 2. Simulate server-side auto-rotation via heartbeat: seat-a -> seat-b.
    apply_codex_heartbeat_refresh(
        &shared_dir.join("lease.json"),
        lease_before["lease_id"].as_str().unwrap(),
        &json!({
            "expires_at": "2030-01-02T00:00:00.000Z",
            "codex_seat_scoped_ids": true,
            "account": {
                "account_id": "acc_seat_b",
                "label": "seat-b",
                "is_owner": true
            }
        }),
        1_750_000_060_000,
    );

    // 3. Launch sibling #2 while sibling #1 is still alive:
    //    MUST reuse the shared lease (still 1 lease call!), see seat-b in lease.json,
    //    keep auth.json on acct_pdd_gateway, and omit codex_seat_scoped_ids=1!
    let sib2 = Command::new(pdd_codex_bin)
        .args(["exec", "sibling-after-rotation"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(
        sib2.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&sib2.stderr)
    );
    assert_eq!(
        server.state.lock().unwrap().lease_calls,
        1,
        "sibling #2 must reuse rotated auto_rotate lease without extra Cloud lease call"
    );
    let sib2_out = String::from_utf8_lossy(&sib2.stdout);
    let sib2_auth: Value = serde_json::from_str(
        sib2_out
            .lines()
            .find_map(|l| l.strip_prefix("AUTH_JSON="))
            .unwrap(),
    )
    .unwrap();
    let sib2_lease: Value = serde_json::from_str(
        sib2_out
            .lines()
            .find_map(|l| l.strip_prefix("LEASE_JSON="))
            .unwrap(),
    )
    .unwrap();
    let sib2_refresh = sib2_out
        .lines()
        .find_map(|l| l.strip_prefix("REFRESH_URL="))
        .unwrap_or_default();
    assert_eq!(sib2_lease["account_id"], "acc_seat_b");
    assert_eq!(sib2_lease["codex_seat_scoped_ids"], false);
    assert_eq!(sib2_auth["tokens"]["account_id"], "acct_pdd_gateway");
    assert!(!sib2_refresh.contains("codex_seat_scoped_ids="));

    // 4. Simulate pre-fix 0.2.15 drifted runtime dir while sibling #1 is STILL alive:
    //    lease.json rotated to seat-b with codex_seat_scoped_ids: true, while auth.json
    //    carries seat-a's seat-scoped acct_pdd_<hash12>.
    let drifted_auth = build_gateway_auth_json_for_seat(
        "pddg_lse_1_seat_tok",
        Some("Business"),
        Some("acc_seat_a"),
        Some("seat-a"),
        true,
        Some(1_750_000_000_000),
    );
    fs::write(shared_dir.join("auth.json"), drifted_auth.to_string()).unwrap();
    fs::set_permissions(
        shared_dir.join("auth.json"),
        fs::Permissions::from_mode(0o600),
    )
    .unwrap();
    let mut drifted_lease = sib2_lease.clone();
    drifted_lease["codex_seat_scoped_ids"] = json!(true);
    fs::write(shared_dir.join("lease.json"), drifted_lease.to_string()).unwrap();
    fs::set_permissions(
        shared_dir.join("lease.json"),
        fs::Permissions::from_mode(0o600),
    )
    .unwrap();

    // Launch sibling #3: MUST refuse the drifted runtime dir, request a fresh Cloud lease
    // (lease_calls becomes 2), and recover auth.json to acct_pdd_gateway!
    let sib3 = Command::new(pdd_codex_bin)
        .args(["exec", "recover-drifted"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(
        sib3.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&sib3.stderr)
    );
    assert_eq!(
        server.state.lock().unwrap().lease_calls,
        2,
        "drifted pre-fix dir must be rejected and replaced with a fresh Cloud lease"
    );
    let sib3_out = String::from_utf8_lossy(&sib3.stdout);
    let sib3_auth: Value = serde_json::from_str(
        sib3_out
            .lines()
            .find_map(|l| l.strip_prefix("AUTH_JSON="))
            .unwrap(),
    )
    .unwrap();
    let sib3_lease: Value = serde_json::from_str(
        sib3_out
            .lines()
            .find_map(|l| l.strip_prefix("LEASE_JSON="))
            .unwrap(),
    )
    .unwrap();
    let sib3_refresh = sib3_out
        .lines()
        .find_map(|l| l.strip_prefix("REFRESH_URL="))
        .unwrap_or_default();
    assert_eq!(sib3_auth["tokens"]["account_id"], "acct_pdd_gateway");
    assert_eq!(sib3_lease["codex_seat_scoped_ids"], false);
    assert!(!sib3_refresh.contains("codex_seat_scoped_ids="));

    // Cleanly stop sibling #1.
    fs::write(&exit_marker, b"done").unwrap();
    let sib1_out = sib1.wait_with_output().unwrap();
    assert_eq!(sib1_out.status.code(), Some(0));

    // 5. Control: pinned `--account seat-b` STILL uses seat-scoped acct_pdd_<hash12>
    //    and `?codex_seat_scoped_ids=1`!
    let pinned = Command::new(pdd_codex_bin)
        .args(["--account", "seat-b", "exec", "pinned-check"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(pinned.status.code(), Some(0));
    let pin_out = String::from_utf8_lossy(&pinned.stdout);
    let pin_auth: Value = serde_json::from_str(
        pin_out
            .lines()
            .find_map(|l| l.strip_prefix("AUTH_JSON="))
            .unwrap(),
    )
    .unwrap();
    let mut sb_hasher = Sha256::new();
    sb_hasher.update(b"acc_seat_b");
    let expected_sb = format!("acct_pdd_{}", &format!("{:x}", sb_hasher.finalize())[..12]);
    assert_eq!(pin_auth["tokens"]["account_id"], expected_sb);
    let pin_refresh = pin_out
        .lines()
        .find_map(|l| l.strip_prefix("REFRESH_URL="))
        .unwrap_or_default();
    assert!(pin_refresh.ends_with("codex_seat_scoped_ids=1"));
}

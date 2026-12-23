#![cfg(unix)]

//! Native Rust tests for `cloud::codex_limits`
//! porting `test/codex-limits.test.mjs`.

use pdd_accounts::cloud::codex_limits::{
    parse_codex_limits, parse_codex_usage_windows, read_codex_limits, read_codex_usage_windows,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::time::Instant;
use tempfile::tempdir;

fn write_executable_script(dir: &std::path::Path, name: &str, body: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, body).unwrap();
    fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    p
}

#[test]
fn parse_codex_limits_handles_healthy_5h_weekly_pro_and_spend_control() {
    let healthy = json!({
        "rateLimitsByLimitId": {
            "codex": {
                "primary": { "usedPercent": 42, "windowDurationMins": 300, "resetsAt": 1_800_000_000 },
                "secondary": { "usedPercent": 60, "windowDurationMins": 10_080, "resetsAt": 1_800_500_000 }
            }
        }
    });
    let res = parse_codex_limits(&healthy, None);
    assert_eq!(res.state(), "healthy");
    assert_eq!(res.reset_at(), None);
    assert_eq!(res.used_percent(), Some(60.0));

    let win = parse_codex_usage_windows(&healthy, None);
    assert_eq!(win.state(), "healthy");
    assert_eq!(win.five_hour_used_percent(), Some(42.0));
    assert_eq!(win.weekly_used_percent(), Some(60.0));
    assert!(win.five_hour_reset_at().is_some());
    assert!(win.weekly_reset_at().is_some());
    assert!(!win.limit_reached());

    // Default weekly stop at 97% marks limited
    let weekly_97 = json!({
        "rateLimits": {
            "primary": { "usedPercent": 15, "windowDurationMins": 300, "resetsAt": 1_800_000_100 },
            "secondary": { "usedPercent": 97, "windowDurationMins": 10_080, "resetsAt": 1_800_600_000 }
        }
    });
    let lim = parse_codex_limits(&weekly_97, None);
    assert_eq!(lim.state(), "limited");
    assert_eq!(lim.reset_at(), Some(1_800_600_000_000));
    assert_eq!(
        parse_codex_limits(&weekly_97, Some(99.0)).state(),
        "healthy"
    );

    // 5-hour 100% triggers limited even if weekly is low
    let five_full = json!({
        "rateLimits": {
            "primary": { "usedPercent": 100, "windowDurationMins": 300, "resetsAt": 1_800_001_000 },
            "secondary": { "usedPercent": 10, "windowDurationMins": 10_080, "resetsAt": 1_800_900_000 }
        }
    });
    let lim5 = parse_codex_limits(&five_full, None);
    assert_eq!(lim5.state(), "limited");
    assert_eq!(lim5.reset_at(), Some(1_800_001_000_000));

    // Pro account with single primary window (no windowDurationMins, no secondary) treated as weekly
    let pro_single = json!({
        "planType": "pro",
        "rateLimits": {
            "primary": { "usedPercent": 97, "resetsAt": 1_800_700_000 }
        }
    });
    let pro_res = parse_codex_limits(&pro_single, None);
    assert_eq!(pro_res.state(), "limited");
    let pro_win = parse_codex_usage_windows(&pro_single, Some(97.0));
    assert_eq!(pro_win.five_hour_used_percent(), None);
    assert_eq!(pro_win.weekly_used_percent(), Some(97.0));

    // spendControlReached with empty windows still reports limited
    let spend = json!({
        "spendControlReached": true,
        "rateLimits": {}
    });
    assert_eq!(parse_codex_limits(&spend, None).state(), "limited");

    // Invalid negative usedPercent or missing bucket -> unknown
    let bad = json!({
        "rateLimits": {
            "primary": { "usedPercent": -5, "resetsAt": 1_800_000_000 }
        }
    });
    assert_eq!(parse_codex_limits(&bad, None).state(), "unknown");
    assert_eq!(parse_codex_limits(&json!({}), None).state(), "unknown");
}

#[test]
fn read_codex_limits_performs_stdio_jsonrpc_handshake_and_bounded_cleanup() {
    let tmp = tempdir().unwrap();
    let fake_codex = write_executable_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ]; then
  # Spawn a background sleeper inheriting stdout to verify bounded cleanup never hangs
  (sleep 30) &
  while IFS= read -r line; do
    case "$line" in
      *'"initialize"'*)
        printf '%s\n' '{"id":1,"result":{"serverInfo":{"name":"fake-codex"}}}'
        ;;
      *'"account/rateLimits/read"'*)
        printf '%s\n' '{"id":2,"result":{"rateLimitsByLimitId":{"codex":{"primary":{"usedPercent":25,"windowDurationMins":300,"resetsAt":1800000100},"secondary":{"usedPercent":98,"windowDurationMins":10080,"resetsAt":1800600000}}}}}'
        ;;
    esac
  done
  exit 0
fi
exit 1
"#,
    );

    let mut env = BTreeMap::new();
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );

    let started = Instant::now();
    let res = read_codex_limits(
        fake_codex.to_str().unwrap(),
        tmp.path(),
        &env,
        Some(97.0),
        5000,
    );
    let elapsed = started.elapsed();
    assert_eq!(res.state(), "limited");
    assert_eq!(res.reset_at(), Some(1_800_600_000_000));
    assert!(
        elapsed.as_secs() < 4,
        "cleanup hung on inherited-pipe descendant: {elapsed:?}"
    );

    let win = read_codex_usage_windows(
        fake_codex.to_str().unwrap(),
        tmp.path(),
        &env,
        Some(100.0),
        5000,
    );
    assert_eq!(win.state(), "healthy");
    assert_eq!(win.five_hour_used_percent(), Some(25.0));
    assert_eq!(win.weekly_used_percent(), Some(98.0));

    // Malformed output returns unknown quickly
    let bad_codex =
        write_executable_script(tmp.path(), "bad-codex", "#!/bin/sh\necho 'not-json'\n");
    let bad_res = read_codex_limits(bad_codex.to_str().unwrap(), tmp.path(), &env, None, 2000);
    assert_eq!(bad_res.state(), "unknown");
}

#[path = "../support/codex_exec_failover.rs"]
mod codex_exec_failover;

#[cfg(unix)]
#[test]
fn herdr_pane_pdd_codex_binary_repairs_new_and_existing_dead_rollouts() {
    use rusqlite::{params, Connection};
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::TcpListener;
    use std::process::Command;
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    };
    use std::thread;
    use std::time::Duration;

    // Minimal mock cloud server granting a single Codex lease.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    listener.set_nonblocking(true).unwrap();
    let origin = format!("http://127.0.0.1:{port}");
    let stop = Arc::new(AtomicBool::new(false));
    let stop_c = Arc::clone(&stop);
    let orig_c = origin.clone();
    let server = thread::spawn(move || {
        while !stop_c.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                    let mut reader = BufReader::new(stream.try_clone().unwrap());
                    let mut req_line = String::new();
                    if reader.read_line(&mut req_line).is_err() {
                        continue;
                    }
                    let mut content_len = 0usize;
                    loop {
                        let mut line = String::new();
                        if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" {
                            break;
                        }
                        if let Some((k, v)) = line.split_once(':') {
                            if k.eq_ignore_ascii_case("content-length") {
                                content_len = v.trim().parse().unwrap_or(0);
                            }
                        }
                    }
                    let mut body_buf = vec![0u8; content_len];
                    let _ = reader.read_exact(&mut body_buf);
                    let resp_body = if req_line.contains("/lease") && !req_line.contains("release")
                    {
                        json!({
                            "state": "leased",
                            "account": {
                                "id": "acc-4257",
                                "label": "codex-4257",
                                "provider": "codex",
                                "state": "ready",
                                "is_owner": true,
                                "owner_login": "tester"
                            },
                            "lease": {
                                "lease_id": "lease-herdr-4257",
                                "delivery_mode": "gateway_grant",
                                "codex_gateway_token": "pddg_test_4257_cx",
                                "codex_gateway_url": format!("{orig_c}/v1/accounts/codex-gateway/lease-herdr-4257"),
                                "codex_backend_api_url": format!("{orig_c}/v1/accounts/codex-gateway/backend-api"),
                                "expires_at": "2099-01-01T00:00:00.000Z",
                                "auto_rotate": true,
                                "plan_type": "team"
                            }
                        })
                        .to_string()
                    } else {
                        json!({"ok": true}).to_string()
                    };
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        resp_body.len(),
                        resp_body
                    );
                    let _ = stream.write_all(resp.as_bytes());
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                }
                Err(_) => break,
            }
        }
    });

    let tmp = tempdir().unwrap();
    let home_dir = tmp.path().join("home");
    let user_codex = home_dir.join(".codex");
    let state_dir = tmp.path().join("state");
    let runtime_root = state_dir.join("pdd/codex-runtime");
    fs::create_dir_all(user_codex.join("sessions/2026/12/18")).unwrap();
    fs::create_dir_all(user_codex.join("sessions/2026/12/17")).unwrap();
    fs::create_dir_all(user_codex.join("sessions/2026/12/16")).unwrap();
    fs::create_dir_all(user_codex.join("sessions/2026/12/19")).unwrap();
    fs::create_dir_all(&runtime_root).unwrap();

    // Durable rollout files under ~/.codex/sessions/
    let old_durable = user_codex.join("sessions/2026/12/18/rollout-old.jsonl");
    let agy_durable = user_codex.join("sessions/2026/12/17/rollout-agy.jsonl");
    let ch_durable = user_codex.join("sessions/2026/12/16/rollout-ch.jsonl");
    fs::write(
        &old_durable,
        "{\"type\":\"session_meta\",\"id\":\"thr-old\"}\n",
    )
    .unwrap();
    fs::write(
        &agy_durable,
        "{\"type\":\"session_meta\",\"id\":\"thr-agy\"}\n",
    )
    .unwrap();
    fs::write(
        &ch_durable,
        "{\"type\":\"session_meta\",\"id\":\"thr-ch\"}\n",
    )
    .unwrap();

    let old_dead_pane_path = runtime_root
        .join("pane-dead99")
        .join("sessions/2026/12/18/rollout-old.jsonl");
    let agy_dead_path = state_dir
        .join("pdd/agy-runtime/session-agy42/home/.codex")
        .join("sessions/2026/12/17/rollout-agy.jsonl");
    let ch_dead_path = state_dir
        .join("pdd/codex-home")
        .join("sessions/2026/12/16/rollout-ch.jsonl");

    // Pre-existing dead pane dir (with an exited PID) AND a live sibling pane dir (current test PID).
    let dead_pid = {
        let mut child = Command::new("/bin/sh")
            .args(["-c", "exit 0"])
            .spawn()
            .unwrap();
        let pid = child.id();
        let _ = child.wait();
        pid
    };
    let index = serde_json::to_string(&user_codex).unwrap();
    let dead_marker = format!("{dead_pid}\n2\n{index}\n{dead_pid}\n");
    let leaked_dead_pane = runtime_root.join("pane-deadleak");
    fs::create_dir_all(&leaked_dead_pane).unwrap();
    fs::write(leaked_dead_pane.join(".pdd-pane.pid"), &dead_marker).unwrap();

    fs::write(leaked_dead_pane.join("hooks.json"), "{}").unwrap();
    fs::write(
        user_codex.join("hooks.json"),
        r#"{"hooks":{"SessionStart":[{"hooks":[{"type":"command","command":"true"}]},{"hooks":[{"type":"command","command":"true"}]}]}}"#,
    ).unwrap();

    let refusing_daemon_pane = runtime_root.join("pane-daemon-stop-fails");
    fs::create_dir_all(&refusing_daemon_pane).unwrap();
    fs::write(refusing_daemon_pane.join(".pdd-pane.pid"), &dead_marker).unwrap();
    fs::write(refusing_daemon_pane.join("app-server-control"), "").unwrap();

    let live_sibling_pane = runtime_root.join("pane-liveother");
    fs::create_dir_all(&live_sibling_pane).unwrap();
    fs::write(
        live_sibling_pane.join(".pdd-pane.pid"),
        format!("{}\n2\n{index}\n{dead_pid}\n", std::process::id()),
    )
    .unwrap();

    let child_still_running = runtime_root.join("pane-dead-launcher-live-child");
    fs::create_dir_all(&child_still_running).unwrap();
    fs::write(
        child_still_running.join(".pdd-pane.pid"),
        format!("{dead_pid}\n2\n{index}\n{}\n", std::process::id()),
    )
    .unwrap();

    // Existing user approvals and one PDD approval from the abandoned pane.
    let user_hook_key = format!("{}/hooks.json:session_start:0:0", user_codex.display());
    let plugin_hook_key = "sample-plugin@tools:hooks/hooks.json:session_start:0:0";
    let stale_pane_hook_key = format!(
        "{}/hooks.json:session_start:2:0",
        leaked_dead_pane.display()
    );
    let external_hook_key = "custom/codex-runtime/pane-user/hooks.json:session_start:2:0";
    let user_cfg_path = user_codex.join("config.toml");
    fs::write(
        &user_cfg_path,
        format!(
            "# Keep user config comment\nmodel = \"test-model\"\n\n[hooks.state.{u}]\ntrusted_hash = \"sha256:user111\"\n\n[hooks.state.{s}]\ntrusted_hash = \"sha256:dead222\"\n\n[hooks.state.{p}]\ntrusted_hash = \"sha256:plug333\"\n\n[hooks.state.{e}]\ntrusted_hash = \"sha256:external444\"\n",
            u = serde_json::to_string(&user_hook_key).unwrap(),
            s = serde_json::to_string(&stale_pane_hook_key).unwrap(),
            p = serde_json::to_string(&plugin_hook_key).unwrap(),
            e = serde_json::to_string(&external_hook_key).unwrap(),
        ),
    )
    .unwrap();

    // Pre-existing Codex SQLite state DB with dead pane, agy-runtime, codex-home,
    // AND rollout_migration_skipped_rollouts rows.
    let db_path = user_codex.join("state_5.sqlite");
    {
        let conn = Connection::open(&db_path).unwrap();
        conn.execute_batch(
            "CREATE TABLE threads (
                id TEXT PRIMARY KEY,
                rollout_path TEXT NOT NULL,
                title TEXT NOT NULL
            );
            CREATE TABLE rollout_migration_skipped_rollouts (
                migration_id TEXT NOT NULL,
                rollout_path TEXT NOT NULL,
                rollout_size_bytes INTEGER NOT NULL,
                rollout_modified_at_ns INTEGER NOT NULL,
                skip_reason TEXT NOT NULL,
                skipped_at INTEGER NOT NULL,
                PRIMARY KEY (migration_id, rollout_path)
            );",
        )
        .unwrap();
        conn.execute(
            "INSERT INTO threads (id, rollout_path, title) VALUES (?1, ?2, ?3)",
            params![
                "thr-old",
                old_dead_pane_path.to_string_lossy(),
                "Old Herdr Chat"
            ],
        )
        .unwrap();
        conn.execute(
            "INSERT INTO threads (id, rollout_path, title) VALUES (?1, ?2, ?3)",
            params!["thr-agy", agy_dead_path.to_string_lossy(), "AGY Chat"],
        )
        .unwrap();
        conn.execute(
            "INSERT INTO threads (id, rollout_path, title) VALUES (?1, ?2, ?3)",
            params!["thr-ch", ch_dead_path.to_string_lossy(), "Codex Home Chat"],
        )
        .unwrap();
        conn.execute(
            "INSERT INTO rollout_migration_skipped_rollouts VALUES ('mig-1', ?1, 42, 1000, 'err', 1)",
            params![old_dead_pane_path.to_string_lossy()],
        )
        .unwrap();
    }

    // Fake codex binary that simulates codex-cli:
    // 1. Verifies CODEX_HOME is a Herdr `pane-*` dir with `.pdd-pane.pid`.
    // 2. Verifies dead pane dir was swept on startup while live sibling pane survived.
    // 3. Verifies thr-old, thr-agy, thr-ch, AND rollout_migration_skipped_rollouts were healed on startup.
    // 4. Writes a new rollout file + threads row + active pane hooks.state entry into config.toml.
    let observed_pane_file = tmp.path().join("observed_pane_home.txt");
    let fake_codex = write_executable_script(
        tmp.path(),
        "fake-codex-4257",
        &format!(
            r#"#!/bin/sh
set -eu
if [ "${{1:-}}" = "app-server" ]; then
  case "$CODEX_HOME" in
    */pane-daemon-stop-fails) exit 7 ;;
  esac
  exit 0
fi
printf '%s' "$CODEX_HOME" > "{observed}"
python3 - "$CODEX_HOME" "{db}" "{old_durable}" "{agy_durable}" "{ch_durable}" "{dead_pane}" "{live_pane}" <<'PY'
import json, os, sqlite3, sys
codex_home, db_path, exp_old, exp_agy, exp_ch, dead_pane, live_pane = sys.argv[1:8]
assert "/pane-" not in codex_home and os.path.basename(codex_home).startswith("pdd-codex-"), f"expected stable shared pdd-codex-<uid> CODEX_HOME, got {{codex_home}}"

conn = sqlite3.connect(db_path)
for tid, exp in [("thr-old", exp_old), ("thr-agy", exp_agy), ("thr-ch", exp_ch)]:
    row = conn.execute("SELECT rollout_path FROM threads WHERE id = ?", (tid,)).fetchone()
    assert row and row[0] == exp, f"expected {{tid}} healed on startup to {{exp}}, got {{row}}"
sk = conn.execute("SELECT rollout_path FROM rollout_migration_skipped_rollouts WHERE migration_id = 'mig-1'").fetchone()
assert sk and sk[0] == exp_old, f"expected skipped_rollouts healed to {{exp_old}}, got {{sk}}"

hook_marker = os.path.join(codex_home, ".pdd-herdr-hook")
assert os.path.isfile(hook_marker) and open(hook_marker).read().strip() == "2", "stable overlay must record the injected hook group"
assert not os.path.islink(os.path.join(codex_home, "hooks.json")), "Herdr overlay replaces the hooks link while active"
assert not os.path.exists(os.path.join(codex_home, ".pdd-pane.pid")), "stable runtime is never a pane"
assert not os.path.exists(dead_pane), f"dead pane should have been swept on startup: {{dead_pane}}"
assert os.path.isdir(live_pane), f"live sibling pane must NOT be swept: {{live_pane}}"

new_rel = "sessions/2026/12/19/rollout-new.jsonl"
pane_rollout = os.path.join(codex_home, new_rel)
os.makedirs(os.path.dirname(pane_rollout), exist_ok=True)
with open(pane_rollout, "w") as f:
    f.write('{{"type":"session_meta","id":"thr-new"}}\n')
conn.execute(
    "INSERT OR REPLACE INTO threads (id, rollout_path, title) VALUES (?, ?, ?)",
    ("thr-new", pane_rollout, "New Herdr Chat"),
)
conn.commit()
conn.close()

# Simulate codex writing a pane-scoped hooks.state trust entry into ~/.codex/config.toml (via symlink).
cfg_path = os.path.join(codex_home, "config.toml")
with open(cfg_path, "a") as f:
    for index, approval in [(0, "copied"), (1, "first-approval"), (2, "injected")]:
        key = f"{{codex_home}}/hooks.json:session_start:{{index}}:0"
        f.write(f"\n[hooks.state.{{json.dumps(key)}}]\ntrusted_hash = \"sha256:{{approval}}\"\n")
PY
"#,
            observed = observed_pane_file.display(),
            db = db_path.display(),
            old_durable = old_durable.display(),
            agy_durable = agy_durable.display(),
            ch_durable = ch_durable.display(),
            dead_pane = leaked_dead_pane.display(),
            live_pane = live_sibling_pane.display(),
        ),
    );

    let bin = env!("CARGO_BIN_EXE_pdd-codex");
    let status = Command::new(bin)
        .current_dir(tmp.path())
        .env_clear()
        .env(
            "PATH",
            std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into()),
        )
        .env("HOME", &home_dir)
        .env("PDD_STATE_DIR", state_dir.join("pdd"))
        .env("PDD_CODEX_RUNTIME_ROOT", &runtime_root)
        .env("XDG_STATE_HOME", &state_dir)
        .env("XDG_CONFIG_HOME", tmp.path().join("config"))
        .env("PDD_ACCOUNTS_URL", &origin)
        .env("PDD_TOKEN", "ghp_test_token_4257")
        .env("PDD_CODEX_BIN", &fake_codex)
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-live-4257")
        .env("HERDR_SOCKET_PATH", tmp.path().join("herdr.sock"))
        .output()
        .unwrap();

    assert!(
        status.status.success(),
        "pdd-codex failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&status.stdout),
        String::from_utf8_lossy(&status.stderr)
    );

    // 1. Herdr used the stable shared runtime (no new pane-* home), restored its hooks link
    //    and removed the overlay marker on exit; live sibling pane still exists; no pane
    //    bookkeeping leaked to ~/.codex.
    let pane_dir_str = fs::read_to_string(&observed_pane_file).unwrap();
    let stable_home = PathBuf::from(&pane_dir_str);
    assert!(stable_home.is_dir(), "stable runtime stays: {pane_dir_str}");
    assert!(fs::symlink_metadata(stable_home.join("hooks.json"))
        .unwrap()
        .file_type()
        .is_symlink());
    assert!(!stable_home.join(".pdd-herdr-hook").exists());
    let new_panes: Vec<_> = fs::read_dir(&runtime_root)
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| {
            n.starts_with("pane-")
                && n != "pane-liveother"
                && n != "pane-daemon-stop-fails"
                && n != "pane-dead-launcher-live-child"
        })
        .collect();
    assert!(
        new_panes.is_empty(),
        "no per-launch pane-* homes: {new_panes:?}"
    );
    assert!(!user_codex.join(".pdd-herdr-hook").exists());
    assert!(live_sibling_pane.is_dir());
    assert!(child_still_running.is_dir());
    assert!(
        refusing_daemon_pane.is_dir(),
        "failed daemon stop must preserve its pane"
    );
    assert!(!user_codex.join(".pdd-pane.pid").exists());

    // 2. New rollout file exists durably in ~/.codex/sessions/...
    let new_durable = user_codex.join("sessions/2026/12/19/rollout-new.jsonl");
    assert!(new_durable.is_file());

    // 3. ALL threads (old pane, agy-runtime, codex-home, new pane) point to durable ~/.codex/sessions/... paths!
    {
        let conn = Connection::open(&db_path).unwrap();
        let mut stmt = conn
            .prepare("SELECT id, rollout_path, title FROM threads ORDER BY id")
            .unwrap();
        let rows: Vec<(String, String, String)> = stmt
            .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
            .unwrap()
            .map(Result::unwrap)
            .collect();
        assert_eq!(
            rows,
            vec![
                (
                    "thr-agy".to_string(),
                    agy_durable.to_string_lossy().into_owned(),
                    "AGY Chat".to_string()
                ),
                (
                    "thr-ch".to_string(),
                    ch_durable.to_string_lossy().into_owned(),
                    "Codex Home Chat".to_string()
                ),
                (
                    "thr-new".to_string(),
                    new_durable.to_string_lossy().into_owned(),
                    "New Herdr Chat".to_string()
                ),
                (
                    "thr-old".to_string(),
                    old_durable.to_string_lossy().into_owned(),
                    "Old Herdr Chat".to_string()
                ),
            ]
        );
    }

    let final_cfg = fs::read_to_string(&user_cfg_path).unwrap();
    assert!(
        final_cfg.contains("# Keep user config comment"),
        "{final_cfg}"
    );
    assert!(final_cfg.contains(&user_hook_key), "{final_cfg}");
    assert!(final_cfg.contains(plugin_hook_key), "{final_cfg}");
    assert!(final_cfg.contains(external_hook_key), "{final_cfg}");
    let config: toml::Value = toml::from_str(&final_cfg).unwrap();
    let approvals = &config["hooks"]["state"];
    assert_eq!(
        approvals[&user_hook_key]["trusted_hash"].as_str(),
        Some("sha256:user111")
    );
    let new_user_hook_key = format!("{}/hooks.json:session_start:1:0", user_codex.display());
    assert_eq!(
        approvals[&new_user_hook_key]["trusted_hash"].as_str(),
        Some("sha256:first-approval")
    );

    assert!(
        final_cfg.contains(&format!("{pane_dir_str}/hooks.json:session_start:0:0")),
        "{final_cfg}"
    );
    assert!(!final_cfg.contains(&stale_pane_hook_key), "{final_cfg}");
    assert!(
        !final_cfg.contains(&format!("{pane_dir_str}/hooks.json:session_start:2:0")),
        "{final_cfg}"
    );

    // 5. Simulate a SIGKILLed pane leaving a fresh dead row, then run `pdd-codex resume --all`
    //    and verify startup auto-heal repairs it BEFORE `codex resume --all` reads SQLite!
    let crashed_durable = user_codex.join("sessions/2026/12/19/rollout-crashed.jsonl");
    fs::write(
        &crashed_durable,
        "{\"type\":\"session_meta\",\"id\":\"thr-crash\"}\n",
    )
    .unwrap();
    let crashed_dead_path = runtime_root
        .join("pane-sigkill")
        .join("sessions/2026/12/19/rollout-crashed.jsonl");
    {
        let conn = Connection::open(&db_path).unwrap();
        conn.execute(
            "INSERT INTO threads (id, rollout_path, title) VALUES (?1, ?2, ?3)",
            params![
                "thr-crash",
                crashed_dead_path.to_string_lossy(),
                "Crashed Pane Chat"
            ],
        )
        .unwrap();
    }

    let verify_resume = write_executable_script(
        tmp.path(),
        "fake-codex-resume-4257",
        &format!(
            r#"#!/bin/sh
set -eu
if [ "${{1:-}}" = "app-server" ]; then
  exit 0
fi
python3 - "{db}" "{expected}" "$@" <<'PY'
import os, sqlite3, sys
assert sys.argv[-2:] == ["resume", "--all"]
conn = sqlite3.connect(sys.argv[1])
paths = dict(conn.execute("SELECT title, rollout_path FROM threads"))
assert paths["Crashed Pane Chat"] == sys.argv[2]
for title in ["New Herdr Chat", "Crashed Pane Chat"]:
    assert os.path.isfile(paths[title]), f"saved conversation unavailable: {{title}}"
conn.close()
PY
"#,
            db = db_path.display(),
            expected = crashed_durable.display(),
        ),
    );

    let resume_out = Command::new(bin)
        .args(["resume", "--all"])
        .current_dir(tmp.path())
        .env_clear()
        .env(
            "PATH",
            std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into()),
        )
        .env("HOME", &home_dir)
        .env("PDD_STATE_DIR", state_dir.join("pdd"))
        .env("PDD_CODEX_RUNTIME_ROOT", &runtime_root)
        .env("XDG_STATE_HOME", &state_dir)
        .env("XDG_CONFIG_HOME", tmp.path().join("config"))
        .env("PDD_ACCOUNTS_URL", &origin)
        .env("PDD_TOKEN", "ghp_test_token_4257")
        .env("PDD_CODEX_BIN", &verify_resume)
        .output()
        .unwrap();

    assert!(
        resume_out.status.success(),
        "pdd-codex resume --all failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&resume_out.stdout),
        String::from_utf8_lossy(&resume_out.stderr)
    );

    stop.store(true, Ordering::Relaxed);
    let _ = server.join();
}

// #4290 loopback catalog cache and analytics opt-out (kept in this binary to keep `tests/` narrow).
mod catalog_cache_and_telemetry;

// Wave 2 stable CODEX_HOME, lock healing, daemon fast path, warm lease and identity scope.
mod stable_home_locks_and_warm_lease;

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

#[path = "support/codex_exec_failover.rs"]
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
    let runtime_root = state_dir.join("pdd").join("codex-runtime");
    fs::create_dir_all(user_codex.join("sessions/2026/12/18")).unwrap();
    fs::create_dir_all(user_codex.join("sessions/2026/12/19")).unwrap();
    fs::create_dir_all(&runtime_root).unwrap();

    // Durable rollout for a previously closed Herdr pane (`pane-dead99` no longer exists).
    let old_durable = user_codex.join("sessions/2026/12/18/rollout-old.jsonl");
    fs::write(
        &old_durable,
        "{\"type\":\"session_meta\",\"id\":\"thr-old\"}\n",
    )
    .unwrap();
    let old_dead_pane_path = runtime_root
        .join("pane-dead99")
        .join("sessions/2026/12/18/rollout-old.jsonl");

    // Pre-existing Codex SQLite state DB with the dead pane path.
    let db_path = user_codex.join("state_5.sqlite");
    {
        let conn = Connection::open(&db_path).unwrap();
        conn.execute_batch(
            "CREATE TABLE threads (
                id TEXT PRIMARY KEY,
                rollout_path TEXT NOT NULL,
                title TEXT NOT NULL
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
    }

    // Fake codex binary that simulates codex-cli 0.179.0:
    // 1. Verifies CODEX_HOME is a Herdr `pane-*` runtime dir.
    // 2. Verifies `thr-old` was ALREADY healed on startup before codex ran.
    // 3. Writes a new rollout file through `$CODEX_HOME/sessions/...` and records the
    //    temporary `$CODEX_HOME/sessions/...` path into `$HOME/.codex/state_5.sqlite`.
    let observed_pane_file = tmp.path().join("observed_pane_home.txt");
    let fake_codex = write_executable_script(
        tmp.path(),
        "fake-codex-4257",
        &format!(
            r#"#!/bin/sh
set -eu
if [ "${{1:-}}" = "app-server" ]; then
  exit 0
fi
printf '%s' "$CODEX_HOME" > "{observed}"
python3 - "$CODEX_HOME" "{db}" "{old_durable}" <<'PY'
import os, sqlite3, sys
codex_home, db_path, expected_old = sys.argv[1], sys.argv[2], sys.argv[3]
assert "/pane-" in codex_home, f"expected Herdr pane-* CODEX_HOME, got {{codex_home}}"
conn = sqlite3.connect(db_path)
row = conn.execute("SELECT rollout_path FROM threads WHERE id = 'thr-old'").fetchone()
assert row and row[0] == expected_old, f"expected startup auto-heal to {{expected_old}}, got {{row}}"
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
PY
"#,
            observed = observed_pane_file.display(),
            db = db_path.display(),
            old_durable = old_durable.display(),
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

    // 1. Temporary pane dir was deleted on exit.
    let pane_dir_str = fs::read_to_string(&observed_pane_file).unwrap();
    assert!(
        !PathBuf::from(&pane_dir_str).exists(),
        "temporary Herdr pane dir should be deleted on exit: {pane_dir_str}"
    );

    // 2. New rollout file exists durably in ~/.codex/sessions/...
    let new_durable = user_codex.join("sessions/2026/12/19/rollout-new.jsonl");
    assert!(new_durable.is_file());

    // 3. BOTH old and new threads in state_5.sqlite point to durable ~/.codex/sessions/... paths!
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

    // 4. Simulate a SIGKILLed pane leaving a fresh dead row, then run `pdd-codex resume --all`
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
python3 - "{db}" "{expected}" <<'PY'
import sqlite3, sys
conn = sqlite3.connect(sys.argv[1])
row = conn.execute("SELECT rollout_path FROM threads WHERE id = 'thr-crash'").fetchone()
assert row and row[0] == sys.argv[2], f"expected crashed pane healed before resume --all to {{sys.argv[2]}}, got {{row}}"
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

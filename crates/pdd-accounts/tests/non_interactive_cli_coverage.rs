#![cfg(unix)]

//! Systematic non-interactive CLI test coverage for `pdd codex exec` (`pdd-codex`)
//! kept in a standalone test file so it remains strictly additive alongside other PRs.

use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

#[derive(Default)]
struct CodexCloudState {
    accounts: Vec<Value>,
    lease_requests: Vec<Value>,
    releases: Vec<String>,
    next_lease_seq: usize,
}

struct MockCodexCloud {
    origin: String,
    state: Arc<Mutex<CodexCloudState>>,
}

impl MockCodexCloud {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let state = Arc::new(Mutex::new(CodexCloudState {
            accounts,
            ..Default::default()
        }));
        let th_origin = origin.clone();
        let th_state = Arc::clone(&state);
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let origin = th_origin.clone();
                let state = Arc::clone(&th_state);
                thread::spawn(move || handle_codex_http(stream, &origin, &state));
            }
        });
        Self { origin, state }
    }
}

fn handle_codex_http(mut socket: TcpStream, origin: &str, state: &Mutex<CodexCloudState>) {
    let _ = socket.set_read_timeout(Some(Duration::from_secs(5)));
    let mut reader = BufReader::new(socket.try_clone().unwrap());
    let mut line = String::new();
    if reader.read_line(&mut line).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = line.split_whitespace().collect();
    if parts.len() < 2 {
        return;
    }
    let method = parts[0];
    let path = parts[1].split('?').next().unwrap_or(parts[1]);
    let mut content_length = 0usize;
    loop {
        let mut h = String::new();
        let n = reader.read_line(&mut h).unwrap_or(0);
        if n == 0 || h == "\r\n" {
            break;
        }
        if let Some((k, v)) = h.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_length = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = vec![0u8; content_length];
    if content_length > 0 && reader.read_exact(&mut body).is_err() {
        return;
    }

    let resp = if method == "GET" && path == "/v1/accounts" {
        let accounts = state.lock().unwrap().accounts.clone();
        json!({ "accounts": accounts, "pending_invites": [] })
    } else if method == "POST" && path == "/v1/accounts/lease" {
        let req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
        let mut st = state.lock().unwrap();
        st.lease_requests.push(req.clone());
        let preferred = req["preferred_label"].as_str();
        let skip: Vec<&str> = req["skip_account_ids"]
            .as_array()
            .map(|a| a.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();
        let picked = if let Some(label) = preferred {
            st.accounts
                .iter()
                .find(|a| a["label"].as_str() == Some(label))
        } else {
            st.accounts.iter().find(|a| {
                a["state"] == "ready"
                    && !a["account_id"]
                        .as_str()
                        .is_some_and(|id| skip.contains(&id))
            })
        }
        .cloned();
        if let Some(acc) = picked {
            st.next_lease_seq += 1;
            let lid = format!("lse_exec_{}", st.next_lease_seq);
            let label = acc["label"].as_str().unwrap_or("acc");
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
                    "auto_rotate": req["auto_rotate"].as_bool().unwrap_or(true),
                    "plan_type": "pro"
                }
            })
        } else {
            json!({ "state": "all_cooling", "wake_at": "2030-01-01T12:00:00Z" })
        }
    } else if method == "POST"
        && path.starts_with("/v1/accounts/leases/")
        && path.ends_with("/release")
    {
        let lid = path
            .trim_start_matches("/v1/accounts/leases/")
            .trim_end_matches("/release")
            .to_string();
        state.lock().unwrap().releases.push(lid);
        json!({ "released": true })
    } else if method == "POST"
        && path.starts_with("/v1/accounts/leases/")
        && path.ends_with("/heartbeat")
    {
        json!({ "expires_at": "2030-01-02T00:00:00Z" })
    } else {
        json!({ "detail": "not found" })
    };

    let data = resp.to_string();
    let _ = write!(
        socket,
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{data}",
        data.len()
    );
}

fn write_fake_codex(dir: &Path) -> PathBuf {
    let path = dir.join("fake-codex-exec");
    fs::write(
        &path,
        r#"#!/bin/sh
set -eu
if [ "${1:-}" = "app-server" ] && [ "${2:-}" = "daemon" ] && [ "${3:-}" = "stop" ]; then
    exit 0
fi
printf 'ARGS=%s\n' "$*"
printf 'PDD_TOKEN_LEAK=%s\n' "${PDD_TOKEN:-NONE}"
printf 'CODEX_HOME=%s\n' "${CODEX_HOME:-}"
if [ -n "${CODEX_HOME:-}" ] && [ -f "$CODEX_HOME/auth.json" ]; then
    printf 'AUTH_JSON=%s\n' "$(cat "$CODEX_HOME/auth.json")"
fi
"#,
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path
}

#[test]
fn pdd_codex_non_interactive_exec_covers_unpinned_pinned_help_and_flag_forwarding() {
    let cloud = MockCodexCloud::start(vec![
        json!({ "account_id": "cx_a", "label": "alpha", "provider": "codex", "state": "ready" }),
        json!({ "account_id": "cx_b", "label": "beta", "provider": "codex", "state": "ready" }),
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
        r#"{"tokens":{"access_token":"PERSONAL_SECRET","refresh_token":"PERSONAL_RT"}}"#,
    )
    .unwrap();
    fs::write(home.join(".codex/config.toml"), "model = \"gpt-5.4\"\n").unwrap();

    let fake_codex = write_fake_codex(tmp.path());
    let env = BTreeMap::from([
        ("HOME".to_string(), home.to_string_lossy().into_owned()),
        (
            "PDD_STATE_DIR".to_string(),
            state.to_string_lossy().into_owned(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), cloud.origin.clone()),
        ("PDD_TOKEN".to_string(), "ghp_codex_exec_secret".to_string()),
        (
            "PDD_CODEX_BIN".to_string(),
            fake_codex.to_string_lossy().into_owned(),
        ),
        (
            "PDD_CODEX_RUNTIME_ROOT".to_string(),
            rt_root.to_string_lossy().into_owned(),
        ),
        (
            "PATH".to_string(),
            std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
        ),
    ]);

    // 1. `pdd-codex exec --help` passes through without calling Cloud.
    let help = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
        .env_clear()
        .envs(&env)
        .stdin(Stdio::null())
        .args(["exec", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success(), "{help:?}");
    assert!(String::from_utf8_lossy(&help.stdout).contains("ARGS=exec --help"));
    assert!(cloud.state.lock().unwrap().lease_requests.is_empty());

    // 2. Unpinned `pdd-codex -m gpt-5.4 exec --json "Summarize diff"` leases, isolates auth, and releases.
    let exec_out = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
        .env_clear()
        .envs(&env)
        .stdin(Stdio::null())
        .args(["-m", "gpt-5.4", "exec", "--json", "Summarize diff"])
        .output()
        .unwrap();
    assert!(exec_out.status.success(), "{exec_out:?}");
    let stdout = String::from_utf8_lossy(&exec_out.stdout);
    assert!(stdout.contains("PDD_TOKEN_LEAK=NONE"));
    assert!(stdout.contains("-m gpt-5.4 exec --json Summarize diff"));
    assert!(stdout.contains("pddg_lse_exec_1_alpha_cx"));
    assert!(!stdout.contains("PERSONAL_SECRET"));

    // 3. Pinned `pdd-codex --account beta exec "Pinned check"` pins beta with auto_rotate=false.
    let pinned_out = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
        .env_clear()
        .envs(&env)
        .stdin(Stdio::null())
        .args(["--account", "beta", "exec", "Pinned check"])
        .output()
        .unwrap();
    assert!(pinned_out.status.success(), "{pinned_out:?}");
    let pinned_stdout = String::from_utf8_lossy(&pinned_out.stdout);
    assert!(pinned_stdout.contains("PDD_TOKEN_LEAK=NONE"));
    assert!(pinned_stdout.contains("exec Pinned check"));
    assert!(pinned_stdout.contains("pddg_lse_exec_2_beta_cx"));

    // Personal ~/.codex/auth.json stays untouched, and both leases were released cleanly.
    assert!(fs::read_to_string(home.join(".codex/auth.json"))
        .unwrap()
        .contains("PERSONAL_SECRET"));
    let st = cloud.state.lock().unwrap();
    assert_eq!(st.lease_requests.len(), 2);
    assert_eq!(st.lease_requests[0]["auto_rotate"], true);
    assert_eq!(st.lease_requests[1]["preferred_label"], "beta");
    assert_eq!(st.lease_requests[1]["auto_rotate"], false);
    assert_eq!(st.releases, ["lse_exec_1", "lse_exec_2"]);
}

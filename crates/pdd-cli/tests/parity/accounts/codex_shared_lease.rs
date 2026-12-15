//! CLI parity test for Issue #4157: redacted stderr warning when Codex shared
//! lease cache cleanup fails (e.g. symlink at lease.json) while Cloud pause succeeds.

use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
#[cfg(unix)]
use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};
use std::process::Command;
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

#[cfg(unix)]
#[test]
fn accounts_pause_codex_warns_to_stderr_and_exits_zero_when_lease_cache_is_symlink() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    thread::spawn(move || {
        for mut stream in listener.incoming().flatten() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                continue;
            }
            let mut parts = line.split_whitespace();
            let method = parts.next().unwrap_or("").to_string();
            let path = parts.next().unwrap_or("").to_string();
            let mut len = 0usize;
            loop {
                let mut h = String::new();
                if reader.read_line(&mut h).unwrap_or(0) == 0 || h.trim().is_empty() {
                    break;
                }
                if let Some((k, v)) = h.split_once(':') {
                    if k.trim().eq_ignore_ascii_case("content-length") {
                        len = v.trim().parse().unwrap_or(0);
                    }
                }
            }
            let mut buf = vec![0u8; len];
            let _ = reader.read_exact(&mut buf);
            let body = if method == "GET" && path.starts_with("/v1/accounts") {
                json!({
                    "accounts": [{
                        "account_id": "acc_cx_1",
                        "label": "cx-one",
                        "provider": "codex",
                        "state": "ready",
                        "status": "ready",
                        "is_owner": true,
                        "interpreter_enabled": true
                    }],
                    "pending_invites": []
                })
                .to_string()
            } else {
                "{}".to_string()
            };
            let _ = write!(
                stream,
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
        }
    });

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("codex-runtime");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&rt_root).unwrap();
    let uid = fs::metadata(&rt_root).unwrap().uid();
    let shared = rt_root.join(format!("pdd-codex-{uid}"));
    fs::create_dir_all(&shared).unwrap();
    fs::set_permissions(&state, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&rt_root, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&shared, fs::Permissions::from_mode(0o700)).unwrap();

    let outside_secret = tmp.path().join("private-secret-file.json");
    fs::write(&outside_secret, r#"{"keep":true}"#).unwrap();
    symlink(&outside_secret, shared.join("lease.json")).unwrap();

    let env = BTreeMap::from([
        ("HOME".to_string(), home.display().to_string()),
        ("PDD_STATE_DIR".to_string(), state.display().to_string()),
        (
            "PDD_CODEX_RUNTIME_ROOT".to_string(),
            rt_root.display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), origin),
        ("PDD_TOKEN".to_string(), "synthetic-gh-token".to_string()),
        (
            "PATH".to_string(),
            std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
        ),
    ]);

    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["accounts", "pause", "cx-one", "--provider", "codex"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();

    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stdout.contains("Paused account \"cx-one\"."),
        "stdout={stdout}"
    );
    assert!(
        stderr.contains("Warning: could not clear the shared codex lease cache.\n"),
        "stderr={stderr}"
    );
    assert!(
        !stderr.contains("private-secret-file"),
        "stderr leaked private path: {stderr}"
    );
    assert!(
        outside_secret.exists(),
        "symlink target must never be removed"
    );
}

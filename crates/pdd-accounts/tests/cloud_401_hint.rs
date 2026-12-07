//! Regression tests for HTTP 401 unauthorized diagnostics in Cloud Accounts:
//! - Preserves un-mangled `Invalid or expired bearer token.` server message.
//! - Reports exact resolved token source (`gh auth token` vs env var name) and
//!   actionable recovery hint without leaking token values.

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput};
use pdd_accounts::cloud::client::list_cloud_accounts;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::thread;
use tempfile::tempdir;

fn start_401_server() -> String {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { break };
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            loop {
                let mut line = String::new();
                if reader.read_line(&mut line).unwrap_or(0) == 0 || line.trim().is_empty() {
                    break;
                }
            }
            let body = json!({
                "code": "unauthorized",
                "message": "Invalid or expired bearer token."
            })
            .to_string();
            let resp = format!(
                "HTTP/1.1 401 Unauthorized\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });
    origin
}

#[cfg(unix)]
#[test]
fn http_401_with_gh_auth_token_reports_source_and_refresh_hint() {
    let origin = start_401_server();
    let temp = tempdir().unwrap();
    let bin_dir = temp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let gh_shim = bin_dir.join("gh");
    let fake_token = "gho_fake_gh_shim_token_98765";
    fs::write(&gh_shim, format!("#!/bin/sh\necho \"{fake_token}\"\n")).unwrap();
    fs::set_permissions(&gh_shim, fs::Permissions::from_mode(0o755)).unwrap();

    let env = BTreeMap::from([
        ("HOME".to_string(), temp.path().display().to_string()),
        (
            "PDD_STATE_DIR".to_string(),
            temp.path().display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".to_string(), origin),
        ("PATH".to_string(), bin_dir.display().to_string()),
    ]);

    let result = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: temp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_ne!(result.exit_code(), 0);
    let msg = result.message();
    assert!(
        msg.contains("Invalid or expired bearer token."),
        "401 server message must not be mangled: {msg}"
    );
    assert!(
        !msg.contains("[redacted]"),
        "401 message must not falsely redact prose: {msg}"
    );
    assert!(
        !msg.contains(fake_token),
        "401 message must never leak token value: {msg}"
    );
    assert!(
        msg.contains("gh auth token"),
        "401 message must identify gh auth token source: {msg}"
    );
    assert!(
        msg.contains("gh auth refresh -h github.com") && msg.contains("gh auth login"),
        "401 message must include gh auth recovery hint: {msg}"
    );
}

#[test]
fn http_401_with_env_var_reports_exact_var_and_never_leaks_value() {
    let origin = start_401_server();
    let temp = tempdir().unwrap();

    for var_name in [
        "PDD_TOKEN",
        "PDD_ACCOUNTS_TOKEN",
        "GH_TOKEN",
        "GITHUB_TOKEN",
    ] {
        let secret_val = format!("gho_fake_env_secret_{var_name}_12345");
        let env = BTreeMap::from([
            ("HOME".to_string(), temp.path().display().to_string()),
            (
                "PDD_STATE_DIR".to_string(),
                temp.path().display().to_string(),
            ),
            ("PDD_ACCOUNTS_URL".to_string(), origin.clone()),
            (var_name.to_string(), secret_val.clone()),
        ]);

        let err = list_cloud_accounts(false, temp.path(), &env, 5_000, Some(0)).unwrap_err();
        assert_eq!(err.status(), 401);
        let msg = err.message();
        assert!(
            msg.contains("Invalid or expired bearer token."),
            "{var_name}: server message mangled: {msg}"
        );
        assert!(
            !msg.contains("[redacted]"),
            "{var_name}: unexpected [redacted] in 401 message: {msg}"
        );
        assert!(
            msg.contains(var_name),
            "{var_name}: exact env var name missing from 401 hint: {msg}"
        );
        assert!(
            !msg.contains(&secret_val),
            "{var_name}: token value leaked in 401 message: {msg}"
        );
        assert!(
            msg.contains("gh auth login"),
            "{var_name}: recovery hint missing gh auth login: {msg}"
        );
    }
}

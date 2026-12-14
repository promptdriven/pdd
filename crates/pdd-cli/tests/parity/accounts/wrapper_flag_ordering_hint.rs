//! End-to-end regression tests for Issue #4158:
//! `pdd codex`, `pdd claude`, and `pdd agy` print a 1-line stderr hint when
//! the wrapped binary exits non-zero and a leading-only PDD wrapper flag
//! (`--account`, `--account=...`, `--allow-credits`, `--no-credits`, `--pdd-help`)
//! appeared in forwarded args before `--`.

use pdd_accounts::wrappers::codex::run_pdd_codex_cli_with_tty;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

struct FakeCloud {
    origin: String,
}

impl FakeCloud {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let origin_clone = origin.clone();
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let origin = origin_clone.clone();
                thread::spawn(move || handle_http(stream, &origin));
            }
        });
        Self { origin }
    }
}

fn handle_http(mut socket: TcpStream, origin: &str) {
    let _ = socket.set_read_timeout(Some(Duration::from_secs(5)));
    let mut reader = BufReader::new(socket.try_clone().unwrap());
    let mut request_line = String::new();
    if reader.read_line(&mut request_line).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = request_line.split_whitespace().collect();
    let method = parts.first().copied().unwrap_or("");
    let path = parts.get(1).copied().unwrap_or("");

    let mut content_length = 0usize;
    let mut line = String::new();
    loop {
        line.clear();
        if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                content_length = value.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = vec![0u8; content_length];
    if content_length > 0 {
        let _ = reader.read_exact(&mut body);
    }

    let payload = if method == "GET" && path.starts_with("/v1/accounts") {
        json!({
            "accounts": [
                {
                    "account_id": "acc_codex",
                    "provider": "codex",
                    "label": "team-a",
                    "state": "ready",
                    "status": "ready",
                    "is_owner": true
                },
                {
                    "account_id": "acc_claude",
                    "provider": "claude",
                    "label": "team-a",
                    "state": "ready",
                    "status": "ready",
                    "is_owner": true
                },
                {
                    "account_id": "acc_agy",
                    "provider": "agy",
                    "label": "team-a",
                    "state": "ready",
                    "status": "ready",
                    "is_owner": true,
                    "quota": {
                        "gemini": { "five_hour_left_pct": 90, "weekly_left_pct": 90 },
                        "claude_gpt": { "five_hour_left_pct": 90, "weekly_left_pct": 90 }
                    }
                }
            ]
        })
    } else if method == "POST" && path == "/v1/accounts/lease" {
        let req: Value = serde_json::from_slice(&body).unwrap_or(Value::Null);
        let provider = req["provider"].as_str().unwrap_or("codex");
        match provider {
            "claude" => json!({
                "state": "leased",
                "account": {
                    "account_id": "acc_claude",
                    "label": "team-a",
                    "provider": "claude",
                    "state": "ready",
                    "is_owner": true
                },
                "lease": {
                    "lease_id": "lse_claude_hint",
                    "delivery_mode": "gateway_grant",
                    "anthropic_base_url": format!("{origin}/v1/claude-gateway"),
                    "claude_oauth_token": "pddg_fake_claude_token",
                    "gateway_bearer_token": "pddg_fake_claude_token",
                    "expires_at": "2099-01-01T00:00:00Z",
                    "auto_rotate": true
                }
            }),
            "agy" => json!({
                "state": "leased",
                "account": {
                    "account_id": "acc_agy",
                    "label": "team-a",
                    "provider": "agy",
                    "state": "ready",
                    "email": "sam@example.com",
                    "is_owner": true
                },
                "lease": {
                    "lease_id": "lse_agy_hint",
                    "delivery_mode": "gateway_grant",
                    "agy_gateway_url": format!("{origin}/v1/agy-gateway/lse_agy_hint"),
                    "gateway_bearer_token": "pddg_fake_agy_token",
                    "expires_at": "2099-01-01T00:00:00Z",
                    "auto_rotate": true
                }
            }),
            _ => json!({
                "state": "leased",
                "account": {
                    "account_id": "acc_codex",
                    "label": "team-a",
                    "provider": "codex",
                    "state": "ready",
                    "is_owner": true
                },
                "lease": {
                    "lease_id": "lse_codex_hint",
                    "delivery_mode": "gateway_grant",
                    "codex_gateway_url": format!("{origin}/v1/codex-gateway"),
                    "gateway_bearer_token": "pddg_fake_codex_token",
                    "expires_at": "2099-01-01T00:00:00Z",
                    "auto_rotate": true
                }
            }),
        }
    } else {
        json!({ "ok": true })
    };

    let bytes = serde_json::to_vec(&payload).unwrap();
    let header = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        bytes.len()
    );
    let _ = socket.write_all(header.as_bytes());
    let _ = socket.write_all(&bytes);
}

fn write_fake_tool(dir: &Path, name: &str) -> PathBuf {
    let path = dir.join(name);
    let script = "#!/bin/sh\ncode=\"${FAKE_EXIT_CODE:-1}\"\nif [ \"$code\" -ne 0 ]; then\n  echo \"error: unexpected argument\" >&2\nfi\nexit \"$code\"\n";
    fs::write(&path, script).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn run_pdd_wrapper(
    home: &Path,
    state: &Path,
    origin: &str,
    fake_bin: &Path,
    bin_env_var: &str,
    exit_code: i32,
    args: &[&str],
) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(home)
        .env_clear()
        .env("HOME", home)
        .env("PATH", "/usr/bin:/bin")
        .env("PDD_STATE_DIR", state)
        .env("PDD_ACCOUNTS_URL", origin)
        .env("PDD_TOKEN", "fake-pdd-auth")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env(bin_env_var, fake_bin)
        .env("FAKE_EXIT_CODE", exit_code.to_string())
        .stdin(Stdio::null())
        .output()
        .unwrap()
}

#[test]
fn codex_wrapper_prints_hint_only_on_nonzero_with_misplaced_flag_before_separator() {
    let cloud = FakeCloud::start();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    let fake_codex = write_fake_tool(tmp.path(), "fake-codex");

    // 1. Misplaced `--account <label>` on normal `pdd codex` run -> hint without echoing label.
    let out = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &fake_codex,
        "PDD_CODEX_BIN",
        2,
        &[
            "codex",
            "--dangerously-bypass-approvals-and-sandbox",
            "--account",
            "secret-team-label",
        ],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "stderr={stderr}");
    assert!(
        stderr.contains("Hint: put --account <label> right after pdd codex, before codex flags."),
        "stderr={stderr}"
    );
    assert!(
        !stderr.contains("secret-team-label"),
        "hint must not echo account value: {stderr}"
    );

    // 2. Misplaced `--account=<value>` on `pdd codex exec` -> hint without echoing value.
    let out_exec = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &fake_codex,
        "PDD_CODEX_BIN",
        2,
        &["codex", "exec", "--full-auto", "--account=secret-token-42"],
    );
    let stderr_exec = String::from_utf8_lossy(&out_exec.stderr);
    assert_eq!(out_exec.status.code(), Some(2), "stderr={stderr_exec}");
    assert!(
        stderr_exec
            .contains("Hint: put --account <label> right after pdd codex, before codex flags."),
        "stderr={stderr_exec}"
    );
    assert!(
        !stderr_exec.contains("secret-token-42"),
        "hint must not echo value: {stderr_exec}"
    );

    // 3. Pass-through no-lease path (`--help --no-credits`) exiting non-zero -> hint.
    let out_help = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &fake_codex,
        "PDD_CODEX_BIN",
        2,
        &["codex", "--help", "--no-credits"],
    );
    let stderr_help = String::from_utf8_lossy(&out_help.stderr);
    assert_eq!(out_help.status.code(), Some(2), "stderr={stderr_help}");
    assert!(
        stderr_help.contains("Hint: put --no-credits right after pdd codex, before codex flags."),
        "stderr={stderr_help}"
    );

    // 4. Exit 0 -> NO hint even though `--account` was after tool flags.
    let out_ok = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &fake_codex,
        "PDD_CODEX_BIN",
        0,
        &["codex", "--full-auto", "--account", "team-a"],
    );
    let stderr_ok = String::from_utf8_lossy(&out_ok.stderr);
    assert_eq!(out_ok.status.code(), Some(0), "stderr={stderr_ok}");
    assert!(
        !stderr_ok.contains("Hint: put "),
        "exit 0 must not print hint: {stderr_ok}"
    );

    // 5. After `--` (both leading `--` and mid `--`) -> NO hint.
    for args in [
        &["codex", "--", "--account", "team-a"][..],
        &["codex", "--full-auto", "--", "--allow-credits"][..],
    ] {
        let out_sep = run_pdd_wrapper(
            &home,
            &state,
            &cloud.origin,
            &fake_codex,
            "PDD_CODEX_BIN",
            2,
            args,
        );
        let stderr_sep = String::from_utf8_lossy(&out_sep.stderr);
        assert_eq!(out_sep.status.code(), Some(2), "{args:?}: {stderr_sep}");
        assert!(
            !stderr_sep.contains("Hint: put "),
            "flag after -- must not print hint ({args:?}): {stderr_sep}"
        );
    }

    // 6. Leading wrapper flag -> NO hint on non-zero exit.
    let out_lead = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &fake_codex,
        "PDD_CODEX_BIN",
        2,
        &["codex", "--account", "team-a", "--full-auto"],
    );
    let stderr_lead = String::from_utf8_lossy(&out_lead.stderr);
    assert_eq!(out_lead.status.code(), Some(2), "stderr={stderr_lead}");
    assert!(
        !stderr_lead.contains("Hint: put "),
        "leading flag must not print hint: {stderr_lead}"
    );

    // 7. Standalone `pdd-codex --no-credits -- --account team-a` -> NO hint (consumed `--`).
    let env = BTreeMap::from([
        ("HOME".into(), home.to_string_lossy().into_owned()),
        ("PDD_STATE_DIR".into(), state.to_string_lossy().into_owned()),
        ("PDD_ACCOUNTS_URL".into(), cloud.origin.clone()),
        ("PDD_TOKEN".into(), "fake-pdd-auth".into()),
        (
            "PDD_CODEX_BIN".into(),
            fake_codex.to_string_lossy().into_owned(),
        ),
        ("FAKE_EXIT_CODE".into(), "2".into()),
        ("PATH".into(), "/usr/bin:/bin".into()),
    ]);
    let argv: Vec<String> = ["--no-credits", "--", "--account", "team-a"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let mut stdout = Vec::new();
    let mut stderr_buf = Vec::new();
    let code = run_pdd_codex_cli_with_tty(&argv, &home, &env, &mut stdout, &mut stderr_buf, false);
    let stderr_standalone = String::from_utf8(stderr_buf).unwrap();
    assert_eq!(code, 2, "stderr={stderr_standalone}");
    assert!(
        !stderr_standalone.contains("Hint: put "),
        "standalone consumed -- must not print hint: {stderr_standalone}"
    );
}

#[test]
fn claude_wrapper_prints_hint_only_on_nonzero_with_misplaced_flag_before_separator() {
    let cloud = FakeCloud::start();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    let fake_claude = write_fake_tool(tmp.path(), "fake-claude");

    for (args, expected_hint, secret) in [
        (
            &["claude", "--print", "--no-credits", "hi"][..],
            "Hint: put --no-credits right after pdd claude, before claude flags.",
            None,
        ),
        (
            &["claude", "--model", "opus", "--allow-credits"][..],
            "Hint: put --allow-credits right after pdd claude, before claude flags.",
            None,
        ),
        (
            &["claude", "--print", "--account=secret-claude-val"][..],
            "Hint: put --account <label> right after pdd claude, before claude flags.",
            Some("secret-claude-val"),
        ),
    ] {
        let out = run_pdd_wrapper(
            &home,
            &state,
            &cloud.origin,
            &fake_claude,
            "PDD_CLAUDE_BIN",
            1,
            args,
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {stderr}");
        assert!(stderr.contains(expected_hint), "{args:?}: {stderr}");
        if let Some(sec) = secret {
            assert!(!stderr.contains(sec), "must not leak value: {stderr}");
        }
    }

    // Exit 0 -> NO hint.
    let out_ok = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &fake_claude,
        "PDD_CLAUDE_BIN",
        0,
        &["claude", "--print", "--no-credits"],
    );
    assert_eq!(out_ok.status.code(), Some(0));
    assert!(
        !String::from_utf8_lossy(&out_ok.stderr).contains("Hint: put "),
        "exit 0 must not print hint"
    );

    // After `--` and leading flag -> NO hint.
    for args in [
        &["claude", "--", "--account", "team-a"][..],
        &["claude", "--print", "--", "--pdd-help"][..],
        &["claude", "--account", "team-a", "--print"][..],
    ] {
        let out = run_pdd_wrapper(
            &home,
            &state,
            &cloud.origin,
            &fake_claude,
            "PDD_CLAUDE_BIN",
            1,
            args,
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {stderr}");
        assert!(
            !stderr.contains("Hint: put "),
            "must not print hint ({args:?}): {stderr}"
        );
    }

    // Missing binary (spawn error ENOENT -> exit 127) -> NO hint.
    let missing = tmp.path().join("does-not-exist-claude");
    let out_missing = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &missing,
        "PDD_CLAUDE_BIN",
        1,
        &["claude", "--print", "--account", "team-a"],
    );
    let stderr_missing = String::from_utf8_lossy(&out_missing.stderr);
    assert_eq!(out_missing.status.code(), Some(127));
    assert!(
        !stderr_missing.contains("Hint: put "),
        "spawn error must not print hint: {stderr_missing}"
    );
}

#[test]
fn agy_wrapper_prints_hint_only_on_nonzero_with_misplaced_flag_before_separator() {
    let cloud = FakeCloud::start();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    let fake_agy = write_fake_tool(tmp.path(), "fake-agy");

    for (args, expected_hint, secret) in [
        (
            &["agy", "--conversation", "c-42", "--pdd-help"][..],
            "Hint: put --pdd-help right after pdd agy, before agy flags.",
            None,
        ),
        (
            &[
                "agy",
                "--conversation",
                "c-42",
                "--account",
                "secret-agy-val",
            ][..],
            "Hint: put --account <label> right after pdd agy, before agy flags.",
            Some("secret-agy-val"),
        ),
    ] {
        let out = run_pdd_wrapper(
            &home,
            &state,
            &cloud.origin,
            &fake_agy,
            "PDD_AGY_BIN",
            1,
            args,
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {stderr}");
        assert!(stderr.contains(expected_hint), "{args:?}: {stderr}");
        if let Some(sec) = secret {
            assert!(!stderr.contains(sec), "must not leak value: {stderr}");
        }
    }

    // Exit 0 -> NO hint.
    let out_ok = run_pdd_wrapper(
        &home,
        &state,
        &cloud.origin,
        &fake_agy,
        "PDD_AGY_BIN",
        0,
        &["agy", "--conversation", "c-42", "--account", "team-a"],
    );
    assert_eq!(out_ok.status.code(), Some(0));
    assert!(
        !String::from_utf8_lossy(&out_ok.stderr).contains("Hint: put "),
        "exit 0 must not print hint"
    );

    // After `--` and leading flag -> NO hint.
    for args in [
        &["agy", "--", "--account", "team-a"][..],
        &["agy", "--conversation", "c-42", "--", "--no-credits"][..],
        &["agy", "--account", "team-a", "--conversation", "c-42"][..],
    ] {
        let out = run_pdd_wrapper(
            &home,
            &state,
            &cloud.origin,
            &fake_agy,
            "PDD_AGY_BIN",
            1,
            args,
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {stderr}");
        assert!(
            !stderr.contains("Hint: put "),
            "must not print hint ({args:?}): {stderr}"
        );
    }
}

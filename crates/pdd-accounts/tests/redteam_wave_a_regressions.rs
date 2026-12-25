//! Permanent regression tests for Fix Wave A (`pdd-accounts`):
//! - [P0-01] Portable PTY open + `EINTR`/`EAGAIN` stdin/master read hardening
//! - [P1-3] `WrapperSignalGuard` on `pdd-codex` local offline subcommands (`features`, `mcp list`):
//!   `SIGTERM`/`SIGINT` forwards cleanly, exits `143`/`130`, leaves 0 orphans & 0 leaked dirs
//! - [P1-4] `WrapperSignalGuard` on `pdd-codex` & `pdd-claude` fail-open passthrough:
//!   interactive `Ctrl-C` (`\x03`) when child traps `SIGINT` does NOT kill wrapper or orphan child
//! - [P2-1] `create_claude_step_settings_overlay` creates `0o700` atomically and NEVER chmods `/tmp` or shared parent

#![cfg(unix)]

use pdd_accounts::config::claude_gateway::create_claude_step_settings_overlay;
use pdd_accounts::core::pty::{
    classify_pty_read_result, open_pty_pair, query_tty_winsize, run_command_in_pty, PtyHandle,
    PtyReadAction, PtyRunRequest,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[path = "../../test-support/executable.rs"]
mod test_executable;

fn write_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let path = dir.join(name);
    test_executable::write_executable(&path, body, 0o755);
    path
}

fn read_pty_until(pty: &PtyHandle, needle: &str, timeout_ms: u64) -> String {
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut acc = String::new();
    while Instant::now() < deadline {
        if let Ok(chunk) = pty.read_available(50) {
            if !chunk.is_empty() {
                acc.push_str(&String::from_utf8_lossy(&chunk));
                if acc.contains(needle) {
                    return acc;
                }
            }
        }
    }
    acc
}

fn pid_alive(pid: i32) -> bool {
    unsafe { libc::kill(pid, 0) == 0 }
}

#[test]
fn p0_01_pty_pair_opens_and_transient_eintr_eagain_classify_as_retry() {
    let (master, slave) = open_pty_pair(30, 100).unwrap();
    assert!(master >= 0 && slave >= 0);
    assert_eq!(query_tty_winsize(slave), (30, 100));
    unsafe {
        libc::close(slave);
        libc::close(master);
    }

    assert_eq!(
        classify_pty_read_result(-1, Some(libc::EINTR)),
        PtyReadAction::Retry
    );
    assert_eq!(
        classify_pty_read_result(-1, Some(libc::EAGAIN)),
        PtyReadAction::Retry
    );
    assert_eq!(
        classify_pty_read_result(-1, Some(libc::EWOULDBLOCK)),
        PtyReadAction::Retry
    );
    assert_eq!(classify_pty_read_result(0, None), PtyReadAction::EofOrError);
    assert_eq!(
        classify_pty_read_result(-1, Some(libc::EIO)),
        PtyReadAction::EofOrError
    );
    assert_eq!(classify_pty_read_result(12, None), PtyReadAction::Bytes(12));

    // Verify run_command_in_pty survives SIGWINCH signals without prematurely killing child.
    let tmp = tempdir().unwrap();
    let script = write_script(
        tmp.path(),
        "sleep-and-echo",
        "#!/bin/sh\nsleep 0.15\necho PTY_ALIVE_OK\nexit 0\n",
    );
    let mut env = BTreeMap::new();
    env.insert("PATH".to_string(), "/usr/bin:/bin".to_string());
    let self_pid = std::process::id() as libc::pid_t;
    let winch_thread = thread::spawn(move || {
        for _ in 0..4 {
            thread::sleep(Duration::from_millis(20));
            unsafe {
                libc::kill(self_pid, libc::SIGWINCH);
            }
        }
    });
    let mut captured = Vec::new();
    let outcome = run_command_in_pty(
        &PtyRunRequest {
            command: script.to_str().unwrap(),
            args: &[],
            cwd: tmp.path(),
            env: &env,
            forward_stdout: false,
            settle_ms: 0,
        },
        |chunk| captured.extend_from_slice(chunk),
        || false,
    )
    .unwrap();
    winch_thread.join().unwrap();
    assert_eq!(outcome.exit_code(), 0);
    assert!(
        String::from_utf8_lossy(&captured).contains("PTY_ALIVE_OK"),
        "child output missing after SIGWINCH burst: {}",
        String::from_utf8_lossy(&captured)
    );
}

#[test]
fn p1_3_pdd_codex_local_offline_subcommands_forward_signals_and_clean_temp_dirs() {
    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    for (sub_args, sig, expected_rc) in [
        (vec!["features"], libc::SIGTERM, 143),
        (vec!["mcp", "list"], libc::SIGINT, 130),
    ] {
        let tmp = tempdir().unwrap();
        let home = tmp.path().join("home");
        let state = tmp.path().join("state");
        let rt_root = state.join("codex-runtime");
        fs::create_dir_all(home.join(".codex")).unwrap();
        fs::create_dir_all(&rt_root).unwrap();
        fs::set_permissions(&rt_root, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(home.join(".codex/config.toml"), "model = \"gpt-5\"\n").unwrap();

        let fake_codex = write_script(
            tmp.path(),
            "fake-codex-offline",
            "#!/bin/sh\necho \"READY $$\"\nexec sleep 15\n",
        );

        let mut cmd = Command::new(pdd_codex_bin);
        cmd.args(&sub_args)
            .current_dir(tmp.path())
            .env_clear()
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_CODEX_BIN", &fake_codex)
            .env("PATH", "/usr/bin:/bin")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        unsafe {
            cmd.pre_exec(|| {
                if libc::setsid() < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        let mut child = cmd.spawn().unwrap();
        let mut reader = BufReader::new(child.stdout.take().unwrap());
        let mut ready_line = String::new();
        reader.read_line(&mut ready_line).unwrap();
        let child_pid: i32 = ready_line
            .trim()
            .strip_prefix("READY ")
            .unwrap_or_else(|| panic!("expected READY <pid>, got {ready_line:?}"))
            .parse()
            .unwrap();

        unsafe {
            libc::kill(child.id() as libc::pid_t, sig);
        }

        let deadline = Instant::now() + Duration::from_secs(5);
        let status = loop {
            if let Some(st) = child.try_wait().unwrap() {
                break st;
            }
            assert!(
                Instant::now() < deadline,
                "pdd-codex {:?} hung after signal {sig}",
                sub_args
            );
            thread::sleep(Duration::from_millis(20));
        };
        assert_eq!(
            status.code(),
            Some(expected_rc),
            "expected exit {expected_rc} for {:?}, got {:?}",
            sub_args,
            status
        );

        // Give OS a brief moment to reap child, then verify zero orphans.
        let reap_deadline = Instant::now() + Duration::from_secs(2);
        while pid_alive(child_pid) && Instant::now() < reap_deadline {
            thread::sleep(Duration::from_millis(20));
        }
        if pid_alive(child_pid) {
            unsafe {
                libc::kill(child_pid, libc::SIGKILL);
            }
            panic!("orphan child process {child_pid} survived signal {sig} on {sub_args:?}");
        }

        let leaked: Vec<String> = fs::read_dir(&rt_root)
            .unwrap()
            .flatten()
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .filter(|n| n.starts_with("pdd-codex-mcp-"))
            .collect();
        assert!(
            leaked.is_empty(),
            "leaked pdd-codex-mcp-* dirs after signal {sig}: {leaked:?}"
        );
    }
}

#[test]
fn p1_4_fail_open_passthrough_survives_interactive_ctrl_c_when_child_traps_sigint() {
    let cases = [
        (
            "pdd-codex",
            env!("CARGO_BIN_EXE_pdd-codex"),
            "PDD_CODEX_BIN",
            "PDD_CODEX_AUTO_FAIL_OPEN",
        ),
        (
            "pdd-claude",
            env!("CARGO_BIN_EXE_pdd-claude"),
            "PDD_CLAUDE_BIN",
            "PDD_CLAUDE_AUTO_FAIL_OPEN",
        ),
    ];

    for (label, wrapper_bin, bin_env_key, fail_open_key) in cases {
        let tmp = tempdir().unwrap();
        let home = tmp.path().join("home");
        let state = tmp.path().join("state");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&state).unwrap();

        let trapping_agent = write_script(
            tmp.path(),
            &format!("trap-int-{label}"),
            r#"#!/usr/bin/env bash
trap 'echo "TRAPPED_SIGINT_ALIVE"' INT
echo "AGENT_READY"
buf=""
while true; do
  line=""
  if IFS= read -t 0.2 -r line; then
    buf="${buf}${line}"
    buf=$(printf '%s' "$buf" | tr -d '\r')
    if [ "$buf" = "quit" ]; then
      echo "CLEAN_EXIT_AFTER_INT"
      exit 0
    fi
    buf=""
  else
    rc=$?
    buf="${buf}${line}"
    buf=$(printf '%s' "$buf" | tr -d '\r')
    if [ "$buf" = "quit" ]; then
      echo "CLEAN_EXIT_AFTER_INT"
      exit 0
    fi
    if [ "$rc" -gt 128 ]; then
      continue
    fi
    break
  fi
done
exit 0
"#,
        );

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state.to_string_lossy().into_owned(),
        );
        env.insert(
            bin_env_key.to_string(),
            trapping_agent.to_string_lossy().into_owned(),
        );
        env.insert(fail_open_key.to_string(), "1".to_string());
        env.insert(
            "PATH".to_string(),
            "/usr/local/bin:/usr/bin:/bin".to_string(),
        );

        let mut pty = PtyHandle::spawn(wrapper_bin, &[], tmp.path(), &env, 24, 80).unwrap();
        let boot = read_pty_until(&pty, "AGENT_READY", 4000);
        assert!(
            boot.contains("AGENT_READY"),
            "{label}: agent did not boot: {boot}"
        );

        // Send interactive Ctrl-C (\x03): child traps SIGINT and stays alive; wrapper must NOT die!
        pty.write_all(b"\x03").unwrap();
        let trapped = read_pty_until(&pty, "TRAPPED_SIGINT_ALIVE", 3000);
        assert!(
            trapped.contains("TRAPPED_SIGINT_ALIVE"),
            "{label}: child did not trap SIGINT: {trapped}"
        );
        assert!(
            pty.try_wait().unwrap().is_none(),
            "{label}: wrapper died on interactive Ctrl-C while child stayed alive!"
        );

        pty.write_all(b"quit\n").unwrap();
        let done = read_pty_until(&pty, "CLEAN_EXIT_AFTER_INT", 3000);
        assert!(
            done.contains("CLEAN_EXIT_AFTER_INT"),
            "{label}: child did not finish cleanly after Ctrl-C: {done}"
        );
        assert_eq!(pty.wait_exit().unwrap(), 0);
    }
}

#[test]
fn p2_1_claude_overlay_creates_0700_atomically_and_never_chmods_shared_parent() {
    let tmp = tempdir().unwrap();
    let state = tmp.path().join("state");
    let shared_parent = tmp.path().join("shared-parent");
    fs::create_dir_all(&shared_parent).unwrap();
    fs::set_permissions(&shared_parent, fs::Permissions::from_mode(0o755)).unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        tmp.path().join("home").to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );

    let lease = json!({
        "delivery_mode": "gateway_grant",
        "claude_oauth_token": "pddg_test_atomic_overlay_tok",
        "anthropic_base_url": "https://gateway.promptdriven.ai/v1/claude"
    });

    // 1. Explicit shared parent: must NOT chmod shared_parent to 0o700, while overlay_dir IS 0o700!
    let mut overlay_in_shared =
        create_claude_step_settings_overlay(&lease, &env, Some(&shared_parent), None, false)
            .unwrap();
    let parent_mode = fs::metadata(&shared_parent).unwrap().permissions().mode() & 0o777;
    assert_eq!(
        parent_mode, 0o755,
        "shared parent directory permissions must never be modified"
    );
    let overlay_mode = fs::metadata(overlay_in_shared.overlay_dir())
        .unwrap()
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(overlay_mode, 0o700);
    let file_mode = fs::metadata(overlay_in_shared.settings_path())
        .unwrap()
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(file_mode, 0o600);
    overlay_in_shared.cleanup();

    // 2. Default tmp_root = None: uses PDD_STATE_DIR/claude-runtime (NEVER /tmp)!
    let mut overlay_default =
        create_claude_step_settings_overlay(&lease, &env, None, None, false).unwrap();
    assert!(
        overlay_default
            .overlay_dir()
            .starts_with(state.join("claude-runtime")),
        "default overlay root should live under PDD_STATE_DIR/claude-runtime, got {}",
        overlay_default.overlay_dir().display()
    );
    let default_overlay_mode = fs::metadata(overlay_default.overlay_dir())
        .unwrap()
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(default_overlay_mode, 0o700);
    overlay_default.cleanup();
}

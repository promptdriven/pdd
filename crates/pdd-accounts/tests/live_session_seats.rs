//! `pdd accounts` marks the seats that live wrapper sessions really use. Each
//! runtime `lease.json` already follows Cloud rebinds through the heartbeat.
//! Reading them must not write `accounts-state.json`.

#![cfg(unix)]

use pdd_accounts::wrappers::codex::apply_pinned_codex_heartbeat_refresh;
use pdd_accounts::wrappers::live_seats::live_session_seats;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use tempfile::tempdir;

#[path = "../../test-support/executable.rs"]
mod test_executable;

const NOW: i64 = 1_800_000_000_000; // 2027-01-15
const FUTURE: &str = "2027-02-01T00:00:00Z";
const PAST: &str = "2026-01-01T00:00:00Z";

fn write_lease(dir: &Path, account_id: &str, expires_at: &str, live_pid: bool) {
    fs::create_dir_all(dir).unwrap();
    let lease =
        json!({ "lease_id": "lease-1", "account_id": account_id, "expires_at": expires_at });
    fs::write(dir.join("lease.json"), lease.to_string()).unwrap();
    if live_pid {
        fs::create_dir_all(dir.join("pids")).unwrap();
        fs::write(dir.join("pids").join(std::process::id().to_string()), "").unwrap();
    }
}

fn uid() -> u32 {
    unsafe { libc::getuid() }
}

#[test]
fn rebound_codex_lease_names_the_new_seat_without_touching_state() {
    let tmp = tempdir().unwrap();
    let state = tmp.path().join("state");
    let codex_root = tmp.path().join("codex-runtime");
    let env = BTreeMap::from([
        ("PDD_STATE_DIR".to_string(), state.display().to_string()),
        (
            "PDD_CODEX_RUNTIME_ROOT".to_string(),
            codex_root.display().to_string(),
        ),
        (
            "PDD_CLAUDE_RUNTIME_ROOT".to_string(),
            tmp.path().join("cr").display().to_string(),
        ),
    ]);
    // The heartbeat already rewrote the shared lease to the rebound seat.
    write_lease(
        &codex_root.join(format!("pdd-codex-{}", uid())),
        "acc-new",
        FUTURE,
        true,
    );
    // A pinned session on a second seat.
    write_lease(
        &codex_root.join("pdd-codex-pin-abc"),
        "acc-pin",
        FUTURE,
        true,
    );
    // A pinned dir whose process is gone is not live.
    write_lease(
        &codex_root.join("pdd-codex-pin-dead"),
        "acc-dead",
        FUTURE,
        false,
    );

    let seats = live_session_seats(&env, NOW);
    let codex: Vec<&str> = seats["codex"].iter().map(String::as_str).collect();
    assert_eq!(codex, ["acc-new", "acc-pin"]);
    assert!(!state.join("accounts-state.json").exists());
}

/// A PID that no process uses (beyond the default macOS and Linux PID limits).
const DEAD_PID: u32 = 4_000_000;

fn write_claude_pin(
    dir: &Path,
    account_id: &str,
    pid_in_lease: Option<u32>,
    settings_pid: Option<u32>,
) {
    fs::create_dir_all(dir.join("sessions")).unwrap();
    let mut lease =
        json!({ "lease_id": "lease-c", "account_id": account_id, "expires_at": FUTURE });
    if let Some(pid) = pid_in_lease {
        lease["pid"] = json!(pid);
    }
    fs::write(dir.join("lease.json"), lease.to_string()).unwrap();
    if let Some(pid) = settings_pid {
        fs::write(
            dir.join("sessions")
                .join(format!("settings-{pid}-abc123.json")),
            "{}",
        )
        .unwrap();
    }
}

#[test]
fn expired_leases_and_dead_pinned_sessions_are_not_live() {
    let tmp = tempdir().unwrap();
    let codex_root = tmp.path().join("codex-runtime");
    let claude_root = tmp.path().join("claude-runtime");
    let env = BTreeMap::from([
        (
            "PDD_STATE_DIR".to_string(),
            tmp.path().join("state").display().to_string(),
        ),
        (
            "PDD_CODEX_RUNTIME_ROOT".to_string(),
            codex_root.display().to_string(),
        ),
        (
            "PDD_CLAUDE_RUNTIME_ROOT".to_string(),
            claude_root.display().to_string(),
        ),
    ]);
    write_lease(
        &codex_root.join(format!("pdd-codex-{}", uid())),
        "acc-old",
        PAST,
        true,
    );
    let me = std::process::id();
    write_claude_pin(
        &claude_root.join("pdd-claude-pin-a"),
        "claude-live",
        Some(me),
        None,
    );
    // Crashed pinned session: unexpired lease, but its process is gone.
    write_claude_pin(
        &claude_root.join("pdd-claude-pin-b"),
        "claude-crashed",
        Some(DEAD_PID),
        None,
    );
    // Older pdd-claude wrote no pid: fall back to the session settings file name.
    write_claude_pin(
        &claude_root.join("pdd-claude-pin-c"),
        "claude-legacy",
        None,
        Some(me),
    );
    write_claude_pin(
        &claude_root.join("pdd-claude-pin-d"),
        "claude-legacy-dead",
        None,
        Some(DEAD_PID),
    );
    write_claude_pin(
        &claude_root.join("pdd-claude-pin-e"),
        "claude-no-record",
        None,
        None,
    );

    let seats = live_session_seats(&env, NOW);
    assert!(!seats.contains_key("codex"));
    let claude: Vec<&str> = seats["claude"].iter().map(String::as_str).collect();
    assert_eq!(claude, ["claude-legacy", "claude-live"]);
}

#[test]
fn pinned_codex_heartbeat_refreshes_only_expiry() {
    let tmp = tempdir().unwrap();
    let path = tmp.path().join("lease.json");
    let lease = json!({ "lease_id": "lease-p", "account_id": "acc-pin", "label": "glt-oai1", "expires_at": PAST });
    fs::write(&path, lease.to_string()).unwrap();
    let reply =
        json!({ "expires_at": FUTURE, "account": { "account_id": "acc-other", "label": "x" } });

    apply_pinned_codex_heartbeat_refresh(&path, "lease-other", &reply);
    let read =
        || serde_json::from_str::<serde_json::Value>(&fs::read_to_string(&path).unwrap()).unwrap();
    assert_eq!(read()["expires_at"], PAST);

    apply_pinned_codex_heartbeat_refresh(&path, "lease-p", &reply);
    let after = read();
    assert_eq!(after["expires_at"], FUTURE);
    assert_eq!(after["account_id"], "acc-pin");
    assert_eq!(after["label"], "glt-oai1");
}

#[test]
fn live_agy_lease_groups_report_live_seats_and_skip_invalidated_or_dead() {
    let tmp = tempdir().unwrap();
    let state = tmp.path().join("state");
    let agy_root = state.join("agy-runtime");
    let env = BTreeMap::from([
        ("PDD_STATE_DIR".to_string(), state.display().to_string()),
        (
            "PDD_CODEX_RUNTIME_ROOT".to_string(),
            tmp.path().join("cx").display().to_string(),
        ),
        (
            "PDD_CLAUDE_RUNTIME_ROOT".to_string(),
            tmp.path().join("cl").display().to_string(),
        ),
    ]);
    // Live agy lease group.
    write_lease(&agy_root.join("lease-live-1"), "agy-live", FUTURE, true);
    // Invalidated agy lease group must not show `*`.
    let inv_dir = agy_root.join("lease-invalidated");
    fs::create_dir_all(inv_dir.join("pids")).unwrap();
    fs::write(
        inv_dir.join("lease.json"),
        json!({
            "lease_id": "lease-inv",
            "account_id": "agy-inv",
            "expires_at": FUTURE,
            "invalidated": true
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        inv_dir.join("pids").join(std::process::id().to_string()),
        "",
    )
    .unwrap();
    // Dead-PID agy lease group must not show `*`.
    let dead_dir = agy_root.join("lease-dead");
    fs::create_dir_all(dead_dir.join("pids")).unwrap();
    fs::write(
        dead_dir.join("lease.json"),
        json!({ "lease_id": "lease-dead", "account_id": "agy-dead", "expires_at": FUTURE })
            .to_string(),
    )
    .unwrap();
    fs::write(dead_dir.join("pids").join(DEAD_PID.to_string()), "").unwrap();
    // Expired agy lease group must not show `*`.
    write_lease(&agy_root.join("lease-expired"), "agy-expired", PAST, true);

    let seats = live_session_seats(&env, NOW);
    let agy: Vec<&str> = seats["agy"].iter().map(String::as_str).collect();
    assert_eq!(agy, ["agy-live"]);
    assert!(!state.join("accounts-state.json").exists());
}

const HOLD_LOCK_DIR_ENV: &str = "PDD_TEST_HOLD_LOCK_DIR";
const HOLD_LOCK_READY: &str = "PDD_TEST_FLOCK_ACQUIRED";

/// Self-reexec helper that acquires `pids/<pid>.lock` in an isolated child
/// process so sibling test threads calling `fork()` cannot transiently inherit
/// the `flock` open file description past `drop`. Runs as a no-op under normal
/// `cargo test` when `PDD_TEST_HOLD_LOCK_DIR` is unset.
#[test]
fn hold_flock_child() {
    let Some(dir) = std::env::var_os(HOLD_LOCK_DIR_ENV) else {
        return;
    };
    let lock_path = PathBuf::from(dir).join(format!("{}.lock", std::process::id()));
    let lock = fs::File::create(lock_path).unwrap();
    lock.lock().unwrap();
    let mut stdout = std::io::stdout().lock();
    writeln!(stdout, "{HOLD_LOCK_READY}").unwrap();
    stdout.flush().unwrap();
    let mut buf = Vec::new();
    let _ = std::io::stdin().read_to_end(&mut buf);
    drop(lock);
}

struct LockHolder {
    child: Option<Child>,
    stdin: Option<ChildStdin>,
    stdout: Option<ChildStdout>,
}

impl LockHolder {
    fn spawn(pids: &Path, lease_id: &str) -> Self {
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "hold_flock_child", "--nocapture"])
            .env(HOLD_LOCK_DIR_ENV, pids)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let pid = child.id();
        let stdin = child.stdin.take();
        let stdout = child.stdout.take().unwrap();
        let mut reader = BufReader::new(stdout);
        let mut line = String::new();
        let mut locked = false;
        while reader.read_line(&mut line).unwrap() > 0 {
            if line.trim() == HOLD_LOCK_READY {
                locked = true;
                break;
            }
            line.clear();
        }
        let stdout = reader.into_inner();
        if !locked {
            child.stdout = Some(stdout);
            let output = child.wait_with_output().unwrap();
            panic!(
                "lock holder child exited before acquiring lock: status={:?}, stderr={}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            );
        }
        let record = pids.join(pid.to_string());
        fs::write(
            &record,
            json!({"pid": pid, "lease_id": lease_id}).to_string(),
        )
        .unwrap();
        Self {
            child: Some(child),
            stdin,
            stdout: Some(stdout),
        }
    }

    fn release(mut self) {
        drop(self.stdin.take());
        let mut child = self.child.take().unwrap();
        child.stdout = self.stdout.take();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "lock holder child failed: status={:?}, stdout={}, stderr={}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }
}

impl Drop for LockHolder {
    fn drop(&mut self) {
        drop(self.stdin.take());
        drop(self.stdout.take());
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

#[test]
fn orphaned_claude_v2_replacement_is_not_attributed_to_the_previous_holder() {
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("claude-runtime");
    let env = BTreeMap::from([
        (
            "PDD_STATE_DIR".to_string(),
            tmp.path().join("state").display().to_string(),
        ),
        (
            "PDD_CLAUDE_RUNTIME_ROOT".to_string(),
            root.display().to_string(),
        ),
    ]);
    let current = root.join(format!("pdd-claude-{}/v2", uid()));
    let pids = current.join("pids");
    fs::create_dir_all(&pids).unwrap();
    fs::write(
        current.join("lease.json"),
        json!({
            "lease_id": "lease-b", "account_id": "seat-b", "expires_at": FUTURE,
        })
        .to_string(),
    )
    .unwrap();
    let previous = LockHolder::spawn(&pids, "lease-a");
    let replacement = LockHolder::spawn(&pids, "lease-b");
    assert_eq!(
        live_session_seats(&env, NOW)["claude"],
        ["seat-b".to_string()].into()
    );
    replacement.release();
    assert!(!live_session_seats(&env, NOW).contains_key("claude"));
    assert!(current.join("lease.json").exists());
    previous.release();
}

#[cfg(unix)]
#[path = "support/codex_shared_lease_invalidation.rs"]
mod codex_shared_lease_invalidation;

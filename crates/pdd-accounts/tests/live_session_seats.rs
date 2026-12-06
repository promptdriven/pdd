//! `pdd accounts` marks the seats that live wrapper sessions really use. Each
//! runtime `lease.json` already follows Cloud rebinds through the heartbeat.
//! Reading them must not write `accounts-state.json`.

use pdd_accounts::wrappers::session::live_session_seats;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use tempfile::tempdir;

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

#[test]
fn expired_leases_are_not_live() {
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
    // Pinned Claude dirs keep no PID record; an unexpired lease counts as live.
    write_lease(
        &claude_root.join("pdd-claude-pin-a"),
        "claude-live",
        FUTURE,
        false,
    );
    write_lease(
        &claude_root.join("pdd-claude-pin-b"),
        "claude-gone",
        PAST,
        false,
    );

    let seats = live_session_seats(&env, NOW);
    assert!(!seats.contains_key("codex"));
    let claude: Vec<&str> = seats["claude"].iter().map(String::as_str).collect();
    assert_eq!(claude, ["claude-live"]);
}

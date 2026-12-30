// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Machine-wide concurrency cap of 2 live runs (`slot-0.lock` & `slot-1.lock`)
//! and post-`kill -9` orphan resource sweeping.
//!
//! Uses OS advisory file locks (`File::try_lock`) so the kernel immediately
//! releases a slot if the controller dies abruptly (`kill -9`). Active runs
//! register their `run_id`, PID, scratch directory, and spawned container/process
//! metadata under `<state_dir>/live-local/runs/<run_id>.json`. On startup,
//! dead-PID orphaned runs have ONLY their own labeled containers, processes,
//! and scratch directories reclaimed without touching live concurrent peers.

use pdd_core::live_local::{resolve_live_local_state_dir, sha256_hex};
use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::subprocess::{find_executable_on_path, run_direct_command, signal_process_group};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const MAX_CONCURRENT_LIVE_RUNS: usize = 2;
const DEFAULT_SLOT_WAIT_MS: u64 = 30_000;
static RUN_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Generate a collision-free run identifier tagged onto containers, processes,
/// and short `/tmp/pdd-<short>` scratch directories.
pub fn generate_run_id() -> String {
    let seq = RUN_COUNTER.fetch_add(1, Ordering::SeqCst);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seed = format!("{}-{nanos}-{seq}", std::process::id());
    sha256_hex(seed.as_bytes())[..12].to_string()
}

/// Persistent record of an active run used for post-`kill -9` recovery.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ActiveRunRecord {
    pub run_id: String,
    pub pid: u32,
    pub slot: usize,
    pub scratch_dir: String,
    #[serde(default)]
    pub child_pids: Vec<u32>,
    #[serde(default)]
    pub child_start_ticks: BTreeMap<u32, u64>,
}

/// Exclusive machine-wide live run slot (`0` or `1`). Released automatically on Drop
/// (and by the OS kernel immediately on `kill -9`).
pub struct LiveRunSlot {
    slot_index: usize,
    run_id: String,
    _lock_file: File,
    run_record_path: PathBuf,
}

impl LiveRunSlot {
    /// Acquire one of two machine-wide live slots, sweeping dead orphans first.
    pub fn acquire(
        env: &BTreeMap<String, String>,
        wait_timeout_ms: Option<u64>,
    ) -> Result<Self, String> {
        let state_dir = resolve_live_local_state_dir(env);
        let slots_dir = state_dir.join("slots");
        let runs_dir = state_dir.join("runs");
        fs::create_dir_all(&slots_dir)
            .map_err(|e| format!("Failed to create live-local slots dir: {e}"))?;
        fs::create_dir_all(&runs_dir)
            .map_err(|e| format!("Failed to create live-local runs dir: {e}"))?;

        // Sweep any dead-PID orphaned runs before admitting new work.
        sweep_orphaned_runs(&state_dir, env);

        let timeout = Duration::from_millis(wait_timeout_ms.unwrap_or(DEFAULT_SLOT_WAIT_MS));
        let start = Instant::now();
        let run_id = generate_run_id();

        loop {
            for slot_idx in 0..MAX_CONCURRENT_LIVE_RUNS {
                let lock_path = slots_dir.join(format!("slot-{slot_idx}.lock"));
                let Ok(mut file) = OpenOptions::new()
                    .read(true)
                    .write(true)
                    .create(true)
                    .truncate(false)
                    .open(&lock_path)
                else {
                    continue;
                };
                if file.try_lock().is_ok() {
                    let _ = file.set_len(0);
                    let _ = writeln!(
                        file,
                        "{{\"run_id\":\"{run_id}\",\"pid\":{}}}",
                        std::process::id()
                    );
                    let _ = file.flush();
                    let run_record_path = runs_dir.join(format!("{run_id}.json"));
                    return Ok(Self {
                        slot_index: slot_idx,
                        run_id,
                        _lock_file: file,
                        run_record_path,
                    });
                }
            }

            if start.elapsed() >= timeout {
                return Err(format!(
                    "Timed out waiting for one of {MAX_CONCURRENT_LIVE_RUNS} live-local run slots."
                ));
            }
            thread::sleep(Duration::from_millis(40));
        }
    }

    pub const fn slot_index(&self) -> usize {
        self.slot_index
    }

    pub fn run_id(&self) -> &str {
        &self.run_id
    }

    /// Persist active run metadata so a future run can reclaim resources after `kill -9`.
    pub fn record_active_resources(&self, scratch_dir: &Path, child_pids: &[u32]) {
        let mut child_start_ticks = BTreeMap::new();
        for &cpid in child_pids {
            if let Some(ticks) = read_pid_start_ticks(cpid) {
                child_start_ticks.insert(cpid, ticks);
            }
        }
        let rec = ActiveRunRecord {
            run_id: self.run_id.clone(),
            pid: std::process::id(),
            slot: self.slot_index,
            scratch_dir: scratch_dir.to_string_lossy().into_owned(),
            child_pids: child_pids.to_vec(),
            child_start_ticks,
        };
        if let Ok(json) = serde_json::to_string_pretty(&rec) {
            let _ = write_atomic_private(&self.run_record_path, json.as_bytes(), 0o700, 0o600);
        }
    }
}

impl Drop for LiveRunSlot {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.run_record_path);
        let _ = self._lock_file.unlock();
    }
}

/// Reclaim ONLY positively identified dead-PID orphaned runs without affecting
/// concurrently running peer processes.
pub fn sweep_orphaned_runs(state_dir: &Path, env: &BTreeMap<String, String>) -> usize {
    let runs_dir = state_dir.join("runs");
    let Ok(entries) = fs::read_dir(&runs_dir) else {
        return 0;
    };
    let mut swept = 0usize;

    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let Ok(raw) = fs::read_to_string(&path) else {
            continue;
        };
        let Ok(rec) = serde_json::from_str::<ActiveRunRecord>(&raw) else {
            let _ = fs::remove_file(&path);
            continue;
        };
        if rec.pid == std::process::id() || is_pid_alive(rec.pid) {
            continue;
        }
        // Owner controller PID is dead: reclaim its labeled containers, child processes, and scratch dir.
        for &child_pid in &rec.child_pids {
            if child_pid > 1
                && is_safe_owned_child_pid(
                    child_pid,
                    rec.child_start_ticks.get(&child_pid).copied(),
                )
            {
                signal_process_group(child_pid, true);
            }
        }
        reclaim_docker_containers_for_run(&rec.run_id, env);
        let scratch = Path::new(&rec.scratch_dir);
        let is_pdd_scratch = scratch
            .parent()
            .is_some_and(|p| p == Path::new("/tmp") || p == Path::new("/private/tmp"))
            && scratch
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("pdd-"))
            && fs::symlink_metadata(scratch)
                .map(|m| !m.file_type().is_symlink() && m.file_type().is_dir())
                .unwrap_or(false);
        if is_pdd_scratch {
            let _ = fs::remove_dir_all(scratch);
        }
        let _ = fs::remove_file(&path);
        swept += 1;
    }
    swept
}

/// Remove any Docker containers tagged with `pdd.managed=true` and `pdd.run_id=<run_id>`.
pub fn reclaim_docker_containers_for_run(run_id: &str, env: &BTreeMap<String, String>) {
    let Some(docker) = find_executable_on_path("docker", env) else {
        return;
    };
    let ps = run_direct_command(
        &docker.to_string_lossy(),
        &[
            "ps".to_string(),
            "-aq".to_string(),
            "--filter".to_string(),
            "label=pdd.managed=true".to_string(),
            "--filter".to_string(),
            format!("label=pdd.run_id={run_id}"),
        ],
        Path::new("/"),
        env,
        4_000,
    );
    if ps.ok() {
        let ids: Vec<String> = ps
            .stdout()
            .lines()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        if !ids.is_empty() {
            let mut rm_args = vec!["rm".to_string(), "-f".to_string()];
            rm_args.extend(ids);
            let _ = run_direct_command(
                &docker.to_string_lossy(),
                &rm_args,
                Path::new("/"),
                env,
                6_000,
            );
        }
    }
    // P1 #6: Also sweep any per-run egress-blocked Docker `--internal` networks owned by the
    // dead run so crashed/SIGKILLed sessions never exhaust Docker's bridge address pool.
    let nets = run_direct_command(
        &docker.to_string_lossy(),
        &[
            "network".to_string(),
            "ls".to_string(),
            "-q".to_string(),
            "--filter".to_string(),
            "label=pdd.managed=true".to_string(),
            "--filter".to_string(),
            format!("label=pdd.run_id={run_id}"),
        ],
        Path::new("/"),
        env,
        4_000,
    );
    if nets.ok() {
        for nid in nets
            .stdout()
            .lines()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            let _ = run_direct_command(
                &docker.to_string_lossy(),
                &["network".to_string(), "rm".to_string(), nid.to_string()],
                Path::new("/"),
                env,
                4_000,
            );
        }
    }
}

#[cfg(unix)]
fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    // Check via /proc on Linux or `kill -0` fallback on macOS without requiring extra crates.
    #[cfg(target_os = "linux")]
    {
        if Path::new(&format!("/proc/{pid}")).exists() {
            // Treat zombie processes as dead.
            if let Ok(stat) = fs::read_to_string(format!("/proc/{pid}/stat")) {
                if let Some(after_comm) = stat.rsplit_once(')') {
                    let state = after_comm.1.trim().chars().next();
                    if state == Some('Z') {
                        return false;
                    }
                }
            }
            return true;
        }
        false
    }
    #[cfg(not(target_os = "linux"))]
    {
        let status = std::process::Command::new("/bin/kill")
            .args(["-0", &pid.to_string()])
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status();
        status.is_ok_and(|s| s.success())
    }
}

#[cfg(not(unix))]
fn is_pid_alive(_pid: u32) -> bool {
    false
}

#[cfg(target_os = "linux")]
fn read_pid_start_ticks(pid: u32) -> Option<u64> {
    let stat = fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let after_comm = stat.rsplit_once(')')?.1.trim();
    after_comm.split_whitespace().nth(19)?.parse::<u64>().ok()
}

#[cfg(not(target_os = "linux"))]
fn read_pid_start_ticks(_pid: u32) -> Option<u64> {
    None
}

#[cfg(target_os = "linux")]
fn is_safe_owned_child_pid(pid: u32, expected_ticks: Option<u64>) -> bool {
    let Ok(status) = fs::read_to_string(format!("/proc/{pid}/status")) else {
        return false;
    };
    let my_uid = pdd_infra::fs_safe::current_uid();
    let uid_matches = status
        .lines()
        .find(|l| l.starts_with("Uid:"))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|u| u.parse::<u32>().ok())
        .is_some_and(|u| u == my_uid);
    if !uid_matches {
        return false;
    }
    if let Some(exp) = expected_ticks {
        if read_pid_start_ticks(pid) != Some(exp) {
            return false;
        }
    }
    true
}

#[cfg(not(target_os = "linux"))]
fn is_safe_owned_child_pid(pid: u32, _expected_ticks: Option<u64>) -> bool {
    is_pid_alive(pid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn enforces_concurrency_cap_of_two_and_sweeps_dead_orphans_without_touching_live_peer() {
        let dir = tempdir().unwrap();
        let mut env = BTreeMap::new();
        env.insert(
            "PDD_STATE_DIR".to_string(),
            dir.path().to_string_lossy().into_owned(),
        );

        let s1 = LiveRunSlot::acquire(&env, Some(200)).unwrap();
        let s2 = LiveRunSlot::acquire(&env, Some(200)).unwrap();
        assert_ne!(s1.slot_index(), s2.slot_index());

        // Third concurrent acquisition times out cleanly
        let s3 = LiveRunSlot::acquire(&env, Some(120));
        assert!(s3.is_err());

        // Dropping s1 frees a slot immediately
        drop(s1);
        let s3_ok = LiveRunSlot::acquire(&env, Some(200)).unwrap();
        assert_ne!(s3_ok.slot_index(), s2.slot_index());

        // Plant a dead-PID orphan record + scratch dir; live peer stays untouched
        let state_dir = resolve_live_local_state_dir(&env);
        let orphan_scratch = PathBuf::from(format!("/tmp/pdd-orp{}", std::process::id()));
        fs::create_dir_all(&orphan_scratch).unwrap();
        let live_scratch = PathBuf::from(format!("/tmp/pdd-liv{}", std::process::id()));
        fs::create_dir_all(&live_scratch).unwrap();

        s2.record_active_resources(&live_scratch, &[]);
        let dead_rec = ActiveRunRecord {
            run_id: "dead9999".to_string(),
            pid: 999_999,
            slot: 0,
            scratch_dir: orphan_scratch.to_string_lossy().into_owned(),
            child_pids: vec![],
            child_start_ticks: BTreeMap::new(),
        };
        fs::write(
            state_dir.join("runs/dead9999.json"),
            serde_json::to_string(&dead_rec).unwrap(),
        )
        .unwrap();

        let swept = sweep_orphaned_runs(&state_dir, &env);
        assert_eq!(swept, 1);
        assert!(!orphan_scratch.exists());
        assert!(live_scratch.exists());
        let _ = fs::remove_dir_all(&live_scratch);
    }
}

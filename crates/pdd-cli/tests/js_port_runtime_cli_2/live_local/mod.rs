//! Real end-to-end Live-Local P0 + P1 + P2 integration tests and security regression probes.

use std::sync::{Condvar, Mutex, OnceLock};

mod attack_probes;
mod cli_flows;
mod default_live_and_mock;
mod p1_access_and_proxy;
mod p2_real_vm_and_agent;
mod prompt_space_and_spawns;
mod prompt_space_hardening;
mod security_hardening;

const MAX_CONCURRENT_DOCKER_TESTS: usize = 2;

pub(super) struct DockerSlotGuard;

fn docker_slot_pool() -> &'static (Mutex<usize>, Condvar) {
    static POOL: OnceLock<(Mutex<usize>, Condvar)> = OnceLock::new();
    POOL.get_or_init(|| (Mutex::new(0), Condvar::new()))
}

/// Bound concurrent Docker/sandbox integration tests within this test binary so high-core Linux
/// hosts using `LockedDocker` do not stampede `dockerd` with ~100 simultaneous `docker run` calls.
pub(super) fn acquire_docker_test_slot() -> DockerSlotGuard {
    let (lock, cvar) = docker_slot_pool();
    let mut active = lock.lock().unwrap_or_else(|e| e.into_inner());
    while *active >= MAX_CONCURRENT_DOCKER_TESTS {
        active = cvar.wait(active).unwrap_or_else(|e| e.into_inner());
    }
    *active += 1;
    DockerSlotGuard
}

impl Drop for DockerSlotGuard {
    fn drop(&mut self) {
        let (lock, cvar) = docker_slot_pool();
        let mut active = lock.lock().unwrap_or_else(|e| e.into_inner());
        *active = active.saturating_sub(1);
        cvar.notify_one();
    }
}

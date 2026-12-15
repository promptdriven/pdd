// Prompt: prompts/cli/prove.prompt.md

use pdd_infra::git::git_exec;
use pdd_infra::subprocess::write_stderr_safe;
use std::fs::{self, File, TryLockError};
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, Instant};

const LOCK_WAIT: Duration = Duration::from_secs(10);
const LOCK_POLL: Duration = Duration::from_millis(100);

pub(crate) struct WorktreeLock {
    _lock: File,
    pub(crate) wait_ms: u128,
    holder_path: PathBuf,
}

impl WorktreeLock {
    pub(crate) fn acquire(root: &Path) -> Result<Self, String> {
        let output = git_exec(root, &["rev-parse", "--absolute-git-dir"]);
        if !output.ok() {
            return Err("Could not resolve this worktree's Git metadata directory".to_string());
        }
        let git_dir = output.stdout_utf8();
        let git_dir = Path::new(git_dir.trim_end_matches(['\n', '\r']));
        Self::acquire_at(git_dir, LOCK_WAIT)
    }

    fn acquire_at(git_dir: &Path, wait: Duration) -> Result<Self, String> {
        let lock = File::options()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(git_dir.join("pdd-prove.lock"))
            .map_err(|err| format!("Could not open pdd-prove.lock: {err}"))?;
        // Keep the PID separately so Git metadata stays readable even on operating systems
        // that require mandatory access control on locked byte ranges.
        let holder_path = git_dir.join("pdd-prove.lock.holder");
        let start = Instant::now();
        let mut waiting = false;
        loop {
            match lock.try_lock() {
                Ok(()) => {
                    fs::write(&holder_path, std::process::id().to_string()).map_err(|err| {
                        format!("Could not record the pdd prove lock holder: {err}")
                    })?;
                    return Ok(Self {
                        _lock: lock,
                        wait_ms: if waiting {
                            start.elapsed().as_millis()
                        } else {
                            0
                        },
                        holder_path,
                    });
                }
                Err(TryLockError::WouldBlock) => {
                    if !waiting {
                        let holder = fs::read_to_string(&holder_path)
                            .ok()
                            .and_then(|value| value.parse::<u32>().ok());
                        let holder = holder.map_or_else(
                            || "pdd prove (PID unavailable)".to_string(),
                            |pid| format!("pdd prove (PID {pid})"),
                        );
                        write_stderr_safe(&format!(
                            "Waiting for the worktree lock held by {holder}.\n"
                        ));
                        waiting = true;
                    }
                    let elapsed = start.elapsed();
                    if elapsed >= wait {
                        return Err(format!(
                            "pdd-prove.lock is still held after {} seconds",
                            wait.as_secs()
                        ));
                    }
                    thread::sleep(LOCK_POLL.min(wait - elapsed));
                }
                Err(TryLockError::Error(err)) => {
                    return Err(format!("Could not acquire pdd-prove.lock: {err}"));
                }
            }
        }
    }
}

impl Drop for WorktreeLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.holder_path);
        // Explicitly unlock before closing so a child forked on another thread before
        // execve cannot keep the flock held past Drop. Keep the file so every waiter
        // locks the same inode, including a waiter that opened it before exit.
        let _ = self._lock.unlock();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_worktree_lock_blocks_another_acquisition_until_drop() {
        let dir = tempfile::tempdir().unwrap();
        let first = WorktreeLock::acquire_at(dir.path(), Duration::ZERO).unwrap();
        assert!(matches!(
            WorktreeLock::acquire_at(dir.path(), Duration::from_millis(20)),
            Err(message) if message.contains("still held")
        ));
        drop(first);
        assert!(WorktreeLock::acquire_at(dir.path(), Duration::ZERO).is_ok());
    }
}

// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use pdd_core::code_jit::{Snapshot, Workspace};
use serde::{de::DeserializeOwned, Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct FlightFailure {
    pub reason: String,
    #[serde(default)]
    pub requires_package_approval: bool,
    /// When `Some(ws_id)`, this failure is workspace-local (e.g. a concurrent edit conflict in
    /// one checkout) and MUST NOT be replayed to waiting callers in a different checkout (P1-11).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub workspace_id: Option<String>,
}
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    thread,
    time::{Duration, Instant},
};

const DEFAULT_FLIGHT_WAIT_SECS: u64 = 360;

fn flight_wait_timeout() -> Duration {
    std::env::var("PDD_JIT_FLIGHT_WAIT_SECS")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .map(|s| Duration::from_secs(s.clamp(1, 3600)))
        .unwrap_or_else(|| Duration::from_secs(DEFAULT_FLIGHT_WAIT_SECS))
}
use tempfile::NamedTempFile;

pub(super) fn hash(bytes: impl AsRef<[u8]>) -> String {
    hex::encode(Sha256::digest(bytes))
}
pub fn revision(pin: &Snapshot) -> String {
    // prompt_hash includes the contract map, proof_hash includes owned files and toolchain.
    hash(format!("{}:{}", pin.prompt_hash, pin.proof_hash))
}
pub(super) fn directory(path: PathBuf) -> io::Result<PathBuf> {
    fs::create_dir_all(&path)?;
    if path.canonicalize()? != path {
        return Err(io::Error::other("linked state directory"));
    }
    Ok(path)
}
pub(super) fn lock(path: &Path) -> io::Result<File> {
    let file = File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)?;
    file.lock()?;
    Ok(file)
}
pub(super) fn read<T: DeserializeOwned>(path: &Path) -> io::Result<Option<T>> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(serde_json::from_slice(&bytes)?)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}
pub(super) fn save(path: &Path, data: &impl Serialize) -> io::Result<()> {
    let mut tmp = NamedTempFile::new_in(path.parent().unwrap())?;
    serde_json::to_writer(&mut tmp, data)?;
    tmp.as_file().sync_all()?;
    tmp.persist(path)?;
    Ok(())
}

/// Keep this guard through admission so waiters never see a half-installed build.
/// Waiters joining an already-active flight receive the leader's outcome (success
/// or failure) instead of repeating a broken build.
pub struct Flight {
    _guard: File,
    dir: PathBuf,
    waited: bool,
}

impl Drop for Flight {
    fn drop(&mut self) {
        // Explicitly release the kernel open-file-description flock before closing the FD so a
        // concurrent thread calling `fork()` before `exec()` (O_CLOEXEC) cannot transiently extend
        // lock ownership into a subsequent caller.
        let _ = self._guard.unlock();
    }
}
impl Flight {
    pub(super) fn waited(&self) -> bool {
        self.waited
    }

    /// Non-blocking probe indicating whether another process currently holds this flight's lock.
    /// Does not create any cache directories when the flight has not been started.
    pub fn is_active(ws: &Workspace, key: &str) -> io::Result<bool> {
        let lock_path = ws
            .state_dir()
            .join("cache")
            .join(hash(key))
            .join("flight.lock");
        let file = match File::options().read(true).write(true).open(&lock_path) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(e) => return Err(e),
        };
        match file.try_lock() {
            Ok(()) => {
                let _ = file.unlock();
                Ok(false)
            }
            Err(fs::TryLockError::WouldBlock) => Ok(true),
            Err(fs::TryLockError::Error(e)) => Err(e),
        }
    }

    pub fn acquire(ws: &Workspace, key: &str) -> io::Result<Self> {
        let dir = directory(ws.state_dir().join("cache").join(hash(key)))?;
        let file = File::options()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(dir.join("flight.lock"))?;
        let waited = match file.try_lock() {
            Ok(()) => false,
            Err(fs::TryLockError::WouldBlock) => {
                let deadline = Instant::now() + flight_wait_timeout();
                loop {
                    match file.try_lock() {
                        Ok(()) => break true,
                        Err(fs::TryLockError::WouldBlock) => {
                            if Instant::now() >= deadline {
                                return Err(io::Error::other("flight lock timed out"));
                            }
                            thread::sleep(Duration::from_millis(25));
                        }
                        Err(fs::TryLockError::Error(e)) => return Err(e),
                    }
                }
            }
            Err(fs::TryLockError::Error(e)) => return Err(e),
        };
        Ok(Self {
            _guard: file,
            dir,
            waited,
        })
    }

    pub fn get<T: DeserializeOwned>(&self) -> io::Result<Option<T>> {
        let Some((checksum, bytes)) = read::<(String, String)>(&self.dir.join("verified.json"))?
        else {
            return Ok(None);
        };
        if hash(&bytes) != checksum {
            return Err(io::Error::other("corrupt build cache"));
        }
        Ok(Some(serde_json::from_str(&bytes)?))
    }

    pub(super) fn put(&self, artifact: &impl Serialize) -> io::Result<()> {
        let bytes = serde_json::to_string(artifact)?;
        save(&self.dir.join("verified.json"), &(hash(&bytes), bytes))?;
        self.clear_failure()?;
        Ok(())
    }

    pub(super) fn get_failure(&self) -> io::Result<Option<String>> {
        Ok(self.get_failure_info()?.map(|f| f.reason))
    }

    pub(super) fn get_failure_info(&self) -> io::Result<Option<FlightFailure>> {
        let path = self.dir.join("failed.json");
        let Ok(bytes) = fs::read(&path) else {
            return Ok(None);
        };
        if let Ok((checksum, payload)) = serde_json::from_slice::<(String, String)>(&bytes) {
            if hash(&payload) != checksum {
                return Ok(None);
            }
            if let Ok(info) = serde_json::from_str::<FlightFailure>(&payload) {
                return Ok(Some(info));
            }
            return Ok(Some(FlightFailure {
                requires_package_approval: payload == "package approval required",
                workspace_id: None,
                reason: payload,
            }));
        }
        Ok(None)
    }

    pub(super) fn put_failure(&self, reason: &str) -> io::Result<()> {
        self.put_failure_info(&FlightFailure {
            requires_package_approval: reason == "package approval required",
            workspace_id: None,
            reason: reason.to_owned(),
        })
    }

    pub(super) fn put_failure_info(&self, failure: &FlightFailure) -> io::Result<()> {
        let payload = serde_json::to_string(failure)?;
        save(&self.dir.join("failed.json"), &(hash(&payload), payload))
    }

    pub(super) fn clear_failure(&self) -> io::Result<()> {
        match fs::remove_file(self.dir.join("failed.json")) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    }
}

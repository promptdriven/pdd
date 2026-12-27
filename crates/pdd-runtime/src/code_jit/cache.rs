// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use pdd_core::code_jit::{Snapshot, Workspace};
use serde::{de::DeserializeOwned, Serialize};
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
impl Flight {
    pub(super) fn dir(&self) -> &Path {
        &self.dir
    }

    pub(super) fn waited(&self) -> bool {
        self.waited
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
        let Some((checksum, reason)) = read::<(String, String)>(&self.dir.join("failed.json"))?
        else {
            return Ok(None);
        };
        if hash(&reason) != checksum {
            return Ok(None);
        }
        Ok(Some(reason))
    }

    pub(super) fn put_failure(&self, reason: &str) -> io::Result<()> {
        save(&self.dir.join("failed.json"), &(hash(reason), reason))
    }

    pub(super) fn clear_failure(&self) -> io::Result<()> {
        match fs::remove_file(self.dir.join("failed.json")) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    }
}

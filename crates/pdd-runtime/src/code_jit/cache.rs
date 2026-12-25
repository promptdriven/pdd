// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use pdd_core::code_jit::{Snapshot, Workspace};
use serde::{de::DeserializeOwned, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io,
    path::{Path, PathBuf},
};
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
    tmp.persist(path)?;
    Ok(())
}

/// Keep this guard through admission so waiters never see a half-installed build.
pub struct Flight {
    _guard: File,
    dir: PathBuf,
}
impl Flight {
    pub(super) fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn acquire(ws: &Workspace, key: &str) -> io::Result<Self> {
        let dir = directory(ws.state_dir().join("cache").join(hash(key)))?;
        Ok(Self {
            _guard: lock(&dir.join("flight.lock"))?,
            dir,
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
        save(&self.dir.join("verified.json"), &(hash(&bytes), bytes))
    }
}

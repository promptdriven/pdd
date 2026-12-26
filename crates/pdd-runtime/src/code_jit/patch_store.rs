// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::cache::{directory, hash, lock, read, save};
use pdd_core::code_jit::{Binding, Origin, Snapshot, Unit, Workspace};
use pdd_infra::path::is_canonical_repo_path;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::Command,
};
use tempfile::NamedTempFile;

pub type Files = BTreeMap<String, String>;

fn artifact_dir(part: &str) -> bool {
    matches!(
        part,
        ".venv" | "venv" | "__pycache__" | ".pytest_cache" | "dist" | "build"
    )
}

pub(super) fn safe(path: &str) -> bool {
    is_canonical_repo_path(path)
        && !path.contains(':')
        && !path
            .split('/')
            .any(|part| matches!(part, ".git" | ".pdd" | "target" | "node_modules"))
}

fn paths(unit: &Unit) -> impl Iterator<Item = &str> {
    unit.has_owner()
        .then_some(unit.owner())
        .into_iter()
        .chain(
            unit.contracts()
                .iter()
                .chain(unit.owned())
                .chain(unit.inputs())
                .map(String::as_str),
        )
        .chain(["pdd.json"])
}

/// Copy project context without making it all part of the proof.
pub(super) fn copy_workspace(root: &Path, copy: &Path, unit: &Unit) -> io::Result<()> {
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        // Logs and other unrelated files may rotate while the copy is made.
        let entries = match fs::read_dir(root.join(&dir)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound && !dir.as_os_str().is_empty() => {
                continue
            }
            result => result?,
        };
        for entry in entries {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            if !safe(&name.replace(std::path::MAIN_SEPARATOR, "/")) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                fs::create_dir(copy.join(&rel))?;
                dirs.push(rel);
            } else if ty.is_file() {
                if let Err(e) = fs::copy(entry.path(), copy.join(rel)) {
                    if e.kind() != io::ErrorKind::NotFound {
                        return Err(e);
                    }
                }
            }
        }
    }
    // A declared helper such as tools/build/version.py is still an input.
    // Copy it directly without walking the rest of the excluded directory.
    for path in paths(unit) {
        copy_declared(root, copy, path)?;
    }
    Ok(())
}

pub(super) fn copy_declared(root: &Path, copy: &Path, path: &str) -> io::Result<()> {
    if Path::new(path)
        .parent()
        .is_some_and(|p| p.iter().any(|s| s.to_str().is_some_and(artifact_dir)))
        && file_hash(copy, path)?.is_none()
        && file_hash(root, path)?.is_some()
    {
        let dst = copy.join(path);
        fs::create_dir_all(dst.parent().unwrap())?;
        fs::copy(root.join(path), dst)?;
    }
    Ok(())
}

/// Absence is distinct from a dangling link, including at a missing file's parent.
fn file_hash(root: &Path, path: &str) -> io::Result<Option<String>> {
    if !safe(path) {
        return Err(io::Error::other("unsafe target"));
    }
    let mut file = root.to_path_buf();
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        file.push(part);
        let meta = match file.symlink_metadata() {
            Ok(meta) => meta,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        if parts.peek().is_some() {
            if !meta.is_dir() {
                return Err(io::Error::other("conflict"));
            }
        } else if !meta.is_file() {
            return Err(io::Error::other("conflict"));
        }
    }
    Ok(Some(hash(fs::read(file)?)))
}

pub(super) fn scoped(root: &Path, unit: &Unit) -> io::Result<Files> {
    let mut files = Files::new();
    for path in paths(unit) {
        if files.contains_key(path) {
            continue;
        }
        if let Some(digest) = file_hash(root, path)? {
            files.insert(path.to_owned(), digest);
        }
    }
    Ok(files)
}

pub(super) fn diff(path: &str, before: &str, after: &str) -> io::Result<String> {
    let mut a = NamedTempFile::new()?;
    let mut b = NamedTempFile::new()?;
    a.write_all(before.as_bytes())?;
    b.write_all(after.as_bytes())?;
    let output = Command::new("diff")
        .args(["-u", "-L", &format!("a/{path}"), "-L", &format!("b/{path}")])
        .arg(a.path())
        .arg(b.path())
        .output()?;
    if !matches!(output.status.code(), Some(0 | 1)) {
        return Err(io::Error::other("diff failed"));
    }
    String::from_utf8(output.stdout).map_err(io::Error::other)
}
#[derive(Debug, Serialize, Deserialize)]
pub struct Candidate {
    pub(super) before: Files,
    pub(super) outputs: Files,
    pub(super) pin: Snapshot,
    pub(super) binding: Binding,
    pub(super) prompt: String,
    pub(super) prior_prompt: Option<String>,
}
#[derive(Serialize, Deserialize)]
pub(super) struct Pending {
    pub live: Snapshot,
    pub candidate: Candidate,
}
#[derive(Debug, Serialize)]
pub struct ResultInfo {
    pub action: &'static str,
    pub written: Vec<String>,
    pub saved: Vec<String>,
    pub patch: Option<PathBuf>,
}
impl ResultInfo {
    pub(super) fn new(action: &'static str) -> Self {
        Self {
            action,
            written: vec![],
            saved: vec![],
            patch: None,
        }
    }
}
pub fn patch_dir(ws: &Workspace, owner: &str) -> io::Result<PathBuf> {
    directory(
        ws.state_dir()
            .join("patches")
            .join(ws.id())
            .join(hash(owner)),
    )
}
fn install(root: &Path, path: &str, content: &str, old: Option<&String>) -> io::Result<()> {
    if file_hash(root, path)?.as_ref() != old {
        return Err(io::Error::other("conflict"));
    }
    let target = root.join(path);
    let parent = target.parent().unwrap();
    fs::create_dir_all(parent)?;
    if parent.canonicalize()? != parent {
        return Err(io::Error::other("conflict"));
    }
    let mut tmp = NamedTempFile::new_in(parent)?;
    tmp.write_all(content.as_bytes())?;
    if let Some(expected) = old {
        tmp.as_file()
            .set_permissions(target.metadata()?.permissions())?;
        if raw_hash(root, path).as_ref() != Some(expected) {
            return Err(io::Error::other("conflict"));
        }
        // Keep the displaced inode until its bytes have been checked. A save
        // between the last read and the rename must survive the exchange.
        #[cfg(target_os = "linux")]
        {
            use std::{ffi::CString, os::unix::ffi::OsStrExt};
            let a = CString::new(tmp.path().as_os_str().as_bytes())?;
            let b = CString::new(target.as_os_str().as_bytes())?;
            let exchange = || {
                // Static musl builds lack the renameat2 wrapper.
                const RENAME_EXCHANGE: libc::c_uint = 2;
                // Both C strings are live and the paths share a filesystem.
                let rc = unsafe {
                    libc::syscall(
                        libc::SYS_renameat2,
                        libc::AT_FDCWD,
                        a.as_ptr(),
                        libc::AT_FDCWD,
                        b.as_ptr(),
                        RENAME_EXCHANGE,
                    )
                };
                if rc == 0 {
                    Ok(())
                } else {
                    Err(io::Error::last_os_error())
                }
            };
            exchange()?;
            if fs::read(tmp.path()).map(hash).ok().as_ref() != Some(expected) {
                if raw_hash(root, path) != Some(hash(content)) || exchange().is_err() {
                    let _ = tmp.keep();
                }
                return Err(io::Error::other("conflict"));
            }
        }
        #[cfg(not(target_os = "linux"))]
        tmp.persist(target)?;
    } else {
        tmp.persist_noclobber(target)
            .map_err(|_| io::Error::other("conflict"))?;
    }
    Ok(())
}
impl Candidate {
    pub(super) fn live(&self, root: &Path) -> io::Result<Files> {
        let unit = self.pin.unit();
        if self.outputs.keys().any(|p| {
            p != "pdd.json"
                && !unit.owned().contains(p)
                && !(self.before.contains_key(p) && unit.inputs().contains(p))
        }) {
            return Err(io::Error::other("unsafe target"));
        }
        scoped(root, unit)
    }
    // Older pending patches included unrelated project files in their baseline.
    pub(super) fn narrow(&mut self) {
        let scope: std::collections::BTreeSet<_> = paths(self.pin.unit()).collect();
        self.before.retain(|p, _| scope.contains(p.as_str()));
    }

    pub(super) fn expected(&self, accepted: bool) -> Files {
        let mut files = self.before.clone();
        for (path, content) in &self.outputs {
            if accepted || !files.contains_key(path) {
                files.insert(path.clone(), hash(content));
            }
        }
        files
    }
    pub(super) fn publish(&self, ws: &Workspace, accept: bool) -> io::Result<ResultInfo> {
        let owner = self.pin.unit().owner();
        let root = ws.root();
        let dir = patch_dir(ws, owner)?;
        let pending = dir.join("candidate.json");
        let patch = dir.join("verified.diff");
        let _guard = lock(&ws.state_dir().join(format!("{}.lock", ws.id())))?;
        let live = self.live(root)?;
        let (existing, new): (Vec<_>, Vec<_>) = self
            .outputs
            .keys()
            .cloned()
            .partition(|p| self.before.contains_key(p));
        let mut info = ResultInfo::new("publish");
        let review = !accept && !existing.is_empty();
        if accept {
            if live != self.expected(false)
                || read::<Pending>(&pending)?.is_none_or(|c| {
                    c.candidate.pin != self.pin || c.candidate.outputs != self.outputs
                })
            {
                return Err(io::Error::other("conflict"));
            }
        } else if live != self.before {
            if live == self.expected(true) && self.pin.current(root) {
                return Ok(ResultInfo::new("reuse"));
            }
            if review && live == self.expected(false) && pending.exists() {
                return Ok(ResultInfo::new("review"));
            }
            return Err(io::Error::other("conflict"));
        }
        let mut originals = Files::new();
        let mut unified = String::new();
        for path in &existing {
            let old = fs::read_to_string(root.join(path))?;
            if self.before[path] != hash(&old) {
                return Err(io::Error::other("conflict"));
            }
            unified.push_str(&diff(path, &old, &self.outputs[path])?);
            originals.insert(path.clone(), old);
        }
        if review {
            info.action = "review";
            info.patch = Some(patch.clone());
            info.saved = existing.clone();
            fs::write(&patch, unified)?;
        }
        let mut installed: Vec<String> = vec![];
        let result = (|| {
            if self.live(root)? != live {
                return Err(io::Error::other("conflict"));
            }
            for path in if accept { &existing } else { &new } {
                install(root, path, &self.outputs[path], self.before.get(path))?;
                installed.push(path.clone());
            }
            if self.live(root)? != self.expected(!review) {
                return Err(io::Error::other("conflict"));
            }
            if review {
                let live = self
                    .pin
                    .unit()
                    .capture(root)
                    .map_err(|_| io::Error::other("conflict"))?;
                save(&pending, &serde_json::json!({"live":live,"candidate":self}))?;
                ws.invalidate(&[owner.into()])?;
            } else {
                let bound = ws.rebound(owner, self.binding.clone())?;
                bound.record_pass(owner, &self.pin, Origin::LocalPddBuild)?;
                if pending.exists() {
                    let _ = fs::remove_file(&pending);
                    let _ = fs::remove_file(patch);
                }
            }
            Ok::<_, io::Error>(())
        })();
        if let Err(e) = result {
            for path in installed.iter().rev() {
                let ours = hash(&self.outputs[path]);
                if raw_hash(root, path) == Some(ours.clone()) {
                    if let Some(old) = originals.get(path) {
                        let _ = install(root, path, old, Some(&ours));
                    } else {
                        let _ = fs::remove_file(root.join(path));
                    }
                }
            }
            return Err(e);
        }
        info.written = new;
        if accept {
            info.written.extend(existing);
        }
        Ok(info)
    }
}
pub fn accept_pending_patch(ws: &Workspace, owner: &str) -> io::Result<ResultInfo> {
    let mut candidate = read::<Pending>(&patch_dir(ws, owner)?.join("candidate.json"))?
        .ok_or_else(|| io::Error::other("no pending patch"))?
        .candidate;
    if !candidate.pin.unit().has_owner() || candidate.pin.unit().owner() != owner {
        return Err(io::Error::other("wrong patch"));
    }
    candidate.narrow();
    candidate.publish(ws, true)
}

fn raw_hash(root: &Path, path: &str) -> Option<String> {
    file_hash(root, path).ok().flatten()
}

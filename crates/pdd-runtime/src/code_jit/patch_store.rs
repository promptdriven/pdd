// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::cache::{directory, hash, lock, read, save};
use pdd_core::code_jit::{Binding, Origin, Snapshot, Workspace};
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

pub(super) fn safe(path: &str) -> bool {
    is_canonical_repo_path(path)
        && !path.contains(['\\', '\n', '\r', ':'])
        && !path
            .split('/')
            .any(|part| matches!(part, ".git" | ".pdd" | "target" | "node_modules"))
}

/// Hash the bytes actually copied. A concurrent writer cannot change a file
/// between a separate hash pass and the copy without tripping the fence.
pub(super) fn tree(root: &Path, copy: Option<&Path>) -> io::Result<Files> {
    let mut dirs = vec![PathBuf::new()];
    let mut files = Files::new();
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(root.join(&dir))? {
            let e = e?;
            let rel = dir.join(e.file_name());
            let path = rel
                .to_str()
                .ok_or_else(|| io::Error::other("invalid path"))?
                .replace(std::path::MAIN_SEPARATOR, "/");
            if matches!(
                e.file_name().to_str(),
                Some(".git" | ".pdd" | "target" | "node_modules")
            ) {
                continue;
            }
            if !safe(&path) {
                return Err(io::Error::other("unsafe project path"));
            }
            let ty = e.file_type()?;
            if ty.is_dir() {
                if let Some(dst) = copy {
                    fs::create_dir(dst.join(&rel))?;
                }
                dirs.push(rel);
            } else if ty.is_file() {
                let source = if let Some(dst) = copy {
                    fs::copy(e.path(), dst.join(&rel))?;
                    dst
                } else {
                    root
                };
                files.insert(
                    path.clone(),
                    raw_hash(source, &path)
                        .ok_or_else(|| io::Error::other("unreadable project file"))?,
                );
            } else {
                return Err(io::Error::other("unsupported link or special file"));
            }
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
    if !safe(path) {
        return Err(io::Error::other("unsafe target"));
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
                // Both C strings are live and the paths share a filesystem.
                let rc = unsafe {
                    libc::renameat2(
                        libc::AT_FDCWD,
                        a.as_ptr(),
                        libc::AT_FDCWD,
                        b.as_ptr(),
                        libc::RENAME_EXCHANGE,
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
        let owner = self.pin.unit().owner.as_deref().unwrap();
        let root = ws.root();
        let dir = patch_dir(ws, owner)?;
        let pending = dir.join("candidate.json");
        let patch = dir.join("verified.diff");
        let _guard = lock(&ws.state_dir().join(format!("{}.lock", ws.id())))?;
        let live = tree(root, None)?;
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
            if tree(root, None)? != live {
                return Err(io::Error::other("conflict"));
            }
            for path in if accept { &existing } else { &new } {
                install(root, path, &self.outputs[path], self.before.get(path))?;
                installed.push(path.clone());
            }
            if tree(root, None)? != self.expected(!review) {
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
    let candidate = read::<Pending>(&patch_dir(ws, owner)?.join("candidate.json"))?
        .ok_or_else(|| io::Error::other("no pending patch"))?
        .candidate;
    if candidate.pin.unit().owner.as_deref() != Some(owner) {
        return Err(io::Error::other("wrong patch"));
    }
    candidate.publish(ws, true)
}

fn raw_hash(root: &Path, path: &str) -> Option<String> {
    let file = root.join(path);
    if file.canonicalize().ok()? != file {
        return None;
    }
    Some(hash(fs::read(file).ok()?))
}

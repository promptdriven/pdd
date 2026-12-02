use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[derive(Debug, Clone)]
pub struct GitOutput {
    status: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    spawn_error: Option<String>,
}

impl GitOutput {
    pub fn ok(&self) -> bool {
        self.status == Some(0) && self.spawn_error.is_none()
    }

    pub fn status_code(&self) -> Option<i32> {
        self.status
    }

    pub fn stdout_utf8(&self) -> String {
        String::from_utf8_lossy(&self.stdout).into_owned()
    }

    pub fn stderr_utf8(&self) -> String {
        String::from_utf8_lossy(&self.stderr).into_owned()
    }

    pub fn spawn_error(&self) -> Option<&str> {
        self.spawn_error.as_deref()
    }
}

pub fn git_exec(cwd: &Path, args: &[&str]) -> GitOutput {
    match Command::new("git")
        .args(args)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
    {
        Ok(out) => GitOutput {
            status: out.status.code(),
            stdout: out.stdout,
            stderr: out.stderr,
            spawn_error: None,
        },
        Err(err) => GitOutput {
            status: None,
            stdout: Vec::new(),
            stderr: Vec::new(),
            spawn_error: Some(err.to_string()),
        },
    }
}

pub fn git_root(cwd: &Path) -> Option<PathBuf> {
    let out = git_exec(cwd, &["rev-parse", "--show-toplevel"]);
    if !out.ok() {
        return None;
    }
    let raw = out.stdout_utf8();
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let path = PathBuf::from(trimmed);
    Some(fs::canonicalize(&path).unwrap_or(path))
}

#[derive(Debug, Clone)]
pub struct GitContext {
    pub toplevel: PathBuf,
    pub common_dir: PathBuf,
}

pub fn git_context(cwd: &Path) -> Option<GitContext> {
    let toplevel = git_root(cwd)?;
    let out = git_exec(cwd, &["rev-parse", "--git-common-dir"]);
    if !out.ok() {
        return None;
    }
    let raw = out.stdout_utf8();
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let common_raw = PathBuf::from(trimmed);
    let common_abs = if common_raw.is_absolute() {
        common_raw
    } else {
        cwd.join(common_raw)
    };
    let common_dir = fs::canonicalize(&common_abs).unwrap_or(common_abs);
    Some(GitContext {
        toplevel,
        common_dir,
    })
}

pub fn git_files(root: &Path) -> Result<Vec<String>, String> {
    let out = git_exec(root, &["ls-files", "-z", "-co", "--exclude-standard"]);
    if !out.ok() {
        return Err("pdd could not list the Git files of this repository.".to_string());
    }
    Ok(split_null_sorted(&out.stdout_utf8()))
}

pub fn git_tracked_files(root: &Path) -> Result<Vec<String>, String> {
    let out = git_exec(
        root,
        &[
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "ls-files",
            "-z",
        ],
    );
    if !out.ok() {
        return Err("pdd could not list tracked Git files.".to_string());
    }
    Ok(split_null_sorted(&out.stdout_utf8()))
}

pub fn has_git_head(root: &Path) -> bool {
    git_exec(root, &["rev-parse", "--verify", "HEAD"]).ok()
}

pub fn resolve_default_base_ref(cwd: &Path) -> Option<String> {
    for candidate in [
        "origin/HEAD",
        "origin/main",
        "origin/master",
        "main",
        "master",
    ] {
        let spec = format!("{candidate}^{{commit}}");
        let out = git_exec(cwd, &["rev-parse", "--verify", &spec]);
        if out.ok() && !out.stdout_utf8().trim().is_empty() {
            return Some(candidate.to_string());
        }
    }
    None
}

pub fn resolve_commit(root: &Path, git_ref: &str) -> Option<String> {
    let spec = format!("{git_ref}^{{commit}}");
    let out = git_exec(root, &["rev-parse", "--verify", &spec]);
    if !out.ok() {
        return None;
    }
    let s = out.stdout_utf8().trim().to_string();
    if s.is_empty() {
        None
    } else {
        Some(s)
    }
}

pub fn merge_base(root: &Path, a: &str, b: &str) -> Option<String> {
    let out = git_exec(root, &["merge-base", a, b]);
    if !out.ok() {
        return None;
    }
    let s = out.stdout_utf8().trim().to_string();
    if s.is_empty() {
        None
    } else {
        Some(s)
    }
}

pub fn git_show(root: &Path, spec: &str) -> Result<String, String> {
    let out = git_exec(root, &["show", spec]);
    if out.ok() {
        Ok(out.stdout_utf8())
    } else {
        Err(out.stderr_utf8())
    }
}

pub fn split_null_tokens(text: &str) -> Vec<String> {
    let mut parts: Vec<String> = text.split('\0').map(String::from).collect();
    if parts.last().is_some_and(String::is_empty) {
        parts.pop();
    }
    parts
}

fn split_null_sorted(text: &str) -> Vec<String> {
    let set: BTreeSet<String> = text
        .split('\0')
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();
    set.into_iter().collect()
}

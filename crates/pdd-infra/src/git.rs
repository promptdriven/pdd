use crate::glob_regex::{compile_glob_matcher, GlobMatcher};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const DEFAULT_IGNORED_DIRS: &[&str] = &[
    ".git",
    "node_modules",
    "build",
    "dist",
    "__pycache__",
    ".pytest_cache",
    ".venv",
    "venv",
    "target",
];
const MAX_GITIGNORE_BYTES: u64 = 512 * 1024;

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

/// True when `start` or an ancestor carries a real `.git` marker (a worktree
/// gitfile or a Git directory with `HEAD`). Used only to keep Git semantics when
/// `git rev-parse` cannot decide, so a corrupt repository is never silently
/// treated as a plain directory. A stray `.git/config` placeholder is not enough.
fn has_git_marker(start: &Path) -> bool {
    let mut cursor = Some(canonical_dir(start));
    while let Some(dir) = cursor {
        let marker = dir.join(".git");
        match fs::symlink_metadata(&marker) {
            Ok(meta) if meta.file_type().is_file() => return true,
            Ok(meta) if meta.file_type().is_dir() && marker.join("HEAD").exists() => return true,
            _ => {}
        }
        cursor = dir.parent().map(Path::to_path_buf);
    }
    false
}

pub fn git_root(cwd: &Path) -> Option<PathBuf> {
    let out = git_exec(cwd, &["rev-parse", "--show-toplevel"]);
    if out.ok() {
        let raw = out.stdout_utf8();
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return None;
        }
        let path = PathBuf::from(trimmed);
        return Some(fs::canonicalize(&path).unwrap_or(path));
    }
    if out.spawn_error().is_some() {
        // No Git executable to ask. A repository marker still means Git semantics
        // (listing will report the failure); otherwise this is a plain directory.
        return has_git_marker(cwd).then(|| canonical_dir(cwd));
    }
    let stderr = out.stderr_utf8();
    if stderr.contains("not a git repository") && !has_git_marker(cwd) {
        return None;
    }
    // Git is present but the repository is corrupt, unreadable, or blocked
    // (for example a dubious-ownership error). Keep Git semantics so the
    // filesystem walk cannot silently include ignored files.
    Some(canonical_dir(cwd))
}

/// Which file-listing semantics a project root uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProjectKind {
    /// A Git worktree: list tracked plus untracked non-ignored files with `git ls-files`.
    Git,
    /// A plain directory: list files with the symlink-safe, `.gitignore`-aware walk.
    Directory,
}

/// A resolved project root plus the file-listing semantics that belong to it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectRoot {
    path: PathBuf,
    kind: ProjectKind,
}

impl ProjectRoot {
    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn kind(&self) -> ProjectKind {
        self.kind
    }

    pub fn is_git(&self) -> bool {
        self.kind == ProjectKind::Git
    }
}

fn canonical_dir(start: &Path) -> PathBuf {
    fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf())
}

/// Resolve the project root for `start`: the Git worktree top level when `start` is inside a
/// Git repository, otherwise the canonicalized directory itself. A linked worktree resolves to
/// that worktree's own top level, and a nested folder of a non-Git project resolves to itself
/// unless a caller passes the intended root explicitly.
pub fn resolve_project_root(start: &Path) -> ProjectRoot {
    match git_root(start) {
        Some(root) => ProjectRoot {
            path: root,
            kind: ProjectKind::Git,
        },
        None => ProjectRoot {
            path: canonical_dir(start),
            kind: ProjectKind::Directory,
        },
    }
}

/// Resolve `start` as a plain directory even when it is inside Git. This is the `--no-git`
/// path: it keeps the caller's folder as the root instead of widening to the Git top level.
pub fn resolve_project_directory_root(start: &Path) -> ProjectRoot {
    ProjectRoot {
        path: canonical_dir(start),
        kind: ProjectKind::Directory,
    }
}

/// Why a project file list could not be produced. The code is stable for callers that
/// serialize it (`git-files-unavailable` keeps its existing meaning).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectFilesError {
    kind: ProjectKind,
    path: PathBuf,
    detail: String,
}

impl ProjectFilesError {
    pub fn code(&self) -> &'static str {
        match self.kind {
            ProjectKind::Git => "git-files-unavailable",
            ProjectKind::Directory => "project-files-unavailable",
        }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }
}

impl std::fmt::Display for ProjectFilesError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.detail)
    }
}

impl std::error::Error for ProjectFilesError {}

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

/// List a project's files according to its resolved kind. Git projects keep the exact
/// tracked-plus-untracked, ignored-excluded `git ls-files` semantics and never fall back to the
/// filesystem walk (a failure is reported, not widened to ignored files). Plain directories use
/// the same symlink-safe walk as `pdd lint --no-git`.
pub fn list_project_files(project: &ProjectRoot) -> Result<Vec<String>, ProjectFilesError> {
    let listed = match project.kind {
        ProjectKind::Git => git_files(&project.path),
        ProjectKind::Directory => walk_workspace_files(&project.path),
    };
    listed.map_err(|detail| ProjectFilesError {
        kind: project.kind,
        path: project.path.clone(),
        detail,
    })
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

#[derive(Clone)]
struct GitignoreRule {
    negated: bool,
    dir_only: bool,
    matcher: Option<GlobMatcher>,
    direct_matcher: Option<GlobMatcher>,
}

fn trim_trailing_unescaped_ws(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut end = bytes.len();
    while end > 0 && (bytes[end - 1] == b' ' || bytes[end - 1] == b'\t' || bytes[end - 1] == b'\r')
    {
        if end >= 2 && bytes[end - 2] == b'\\' {
            break;
        }
        end -= 1;
    }
    &line[..end]
}

fn parse_gitignore_file(abs_path: &Path, base_rel_dir: &str) -> Vec<GitignoreRule> {
    let Ok(meta) = fs::symlink_metadata(abs_path) else {
        return Vec::new();
    };
    if meta.file_type().is_symlink() || !meta.is_file() || meta.len() > MAX_GITIGNORE_BYTES {
        return Vec::new();
    }
    let Ok(raw) = fs::read_to_string(abs_path) else {
        return Vec::new();
    };
    let mut rules = Vec::new();
    for raw_line in raw.split('\n') {
        let line = trim_trailing_unescaped_ws(raw_line.strip_suffix('\r').unwrap_or(raw_line));
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut pattern = line;
        let mut negated = false;
        if let Some(rest) = pattern.strip_prefix('!') {
            negated = true;
            pattern = rest;
        } else if let Some(rest) = pattern.strip_prefix("\\#") {
            pattern = &line[1..];
            let _ = rest;
        } else if let Some(rest) = pattern.strip_prefix("\\!") {
            pattern = &line[1..];
            let _ = rest;
        }
        if pattern.is_empty() {
            continue;
        }
        let mut dir_only = false;
        if pattern.ends_with('/') {
            dir_only = true;
            pattern = pattern.trim_end_matches('/');
        }
        if pattern.is_empty() {
            continue;
        }
        let leading_slash = pattern.starts_with('/');
        if leading_slash {
            pattern = pattern.trim_start_matches('/');
        }
        if pattern.is_empty() {
            continue;
        }
        let anchored = leading_slash || pattern.contains('/');
        let glob_spec = if anchored {
            if base_rel_dir.is_empty() {
                pattern.to_string()
            } else {
                format!("{base_rel_dir}/{pattern}")
            }
        } else if base_rel_dir.is_empty() {
            format!("**/{pattern}")
        } else {
            format!("{base_rel_dir}/**/{pattern}")
        };
        let matcher = compile_glob_matcher(&glob_spec);
        let direct_matcher = if !anchored {
            let direct_spec = if base_rel_dir.is_empty() {
                pattern.to_string()
            } else {
                format!("{base_rel_dir}/{pattern}")
            };
            compile_glob_matcher(&direct_spec)
        } else {
            None
        };
        if matcher.is_none() && direct_matcher.is_none() {
            continue;
        }
        rules.push(GitignoreRule {
            negated,
            dir_only,
            matcher,
            direct_matcher,
        });
    }
    rules
}

fn is_ignored_by_rules(rel_path: &str, is_dir: bool, rules: &[GitignoreRule]) -> bool {
    let mut ignored = false;
    for rule in rules {
        if rule.dir_only && !is_dir {
            continue;
        }
        let matched = rule.matcher.as_ref().is_some_and(|m| m.matches(rel_path))
            || rule
                .direct_matcher
                .as_ref()
                .is_some_and(|m| m.matches(rel_path));
        if matched {
            ignored = !rule.negated;
        }
    }
    ignored
}

fn walk_dir_recursive(
    abs_dir: &Path,
    rel_dir: &str,
    inherited: &[GitignoreRule],
    out: &mut BTreeSet<String>,
) -> std::io::Result<()> {
    let local = parse_gitignore_file(&abs_dir.join(".gitignore"), rel_dir);
    let merged: Vec<GitignoreRule>;
    let rules: &[GitignoreRule] = if local.is_empty() {
        inherited
    } else {
        merged = inherited.iter().cloned().chain(local).collect();
        &merged
    };
    let rd = fs::read_dir(abs_dir)?;
    let mut entries: Vec<(String, PathBuf, fs::FileType)> = rd
        .filter_map(|e| e.ok())
        .filter_map(|e| {
            let ft = e.file_type().ok()?;
            let name = e.file_name().into_string().ok()?;
            Some((name, e.path(), ft))
        })
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, path, ft) in entries {
        if ft.is_symlink() {
            continue;
        }
        let rel = if rel_dir.is_empty() {
            name.clone()
        } else {
            format!("{rel_dir}/{name}")
        };
        if ft.is_dir() {
            if DEFAULT_IGNORED_DIRS.contains(&name.as_str()) {
                continue;
            }
            if is_ignored_by_rules(&rel, true, rules) {
                continue;
            }
            // An unreadable subdirectory is skipped rather than failing the whole listing;
            // the root itself still reports its error to the caller.
            let _ = walk_dir_recursive(&path, &rel, rules, out);
        } else if ft.is_file() {
            if name != ".gitignore" && is_ignored_by_rules(&rel, false, rules) {
                continue;
            }
            out.insert(rel);
        }
    }
    Ok(())
}

/// Symlink-safe, `.gitignore`-aware filesystem walk fallback for non-`.git` / air-gapped
/// workspaces. Entries are repo-relative POSIX paths in deterministic sorted order. Symlinks
/// are never followed. An unreadable root is an error; unreadable subdirectories are skipped.
pub fn walk_workspace_files(root: &Path) -> Result<Vec<String>, String> {
    let real_root = fs::canonicalize(root).map_err(|e| {
        format!(
            "pdd could not open the project directory {}: {e}",
            root.display()
        )
    })?;
    let mut out = BTreeSet::new();
    walk_dir_recursive(&real_root, "", &[], &mut out).map_err(|e| {
        format!(
            "pdd could not read the project directory {}: {e}",
            root.display()
        )
    })?;
    Ok(out.into_iter().collect())
}

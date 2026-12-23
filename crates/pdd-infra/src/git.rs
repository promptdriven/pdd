// Prompt: prompts/cli/infra-git.prompt.md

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
    let mut git = Command::new("git");
    let mut args = args;
    // Keep Git's global options before the hardening overrides and the verb.
    loop {
        let count = match args {
            ["--literal-pathspecs", ..] => 1,
            [opt, ..] if opt.starts_with("--attr-source=") => 1,
            ["-c", _, ..] => 2,
            _ => break,
        };
        git.args(&args[..count]);
        args = &args[count..];
    }
    match args.split_first() {
        Some((&verb @ ("diff" | "show" | "log"), options)) => {
            git.args([
                "-c",
                "core.hooksPath=/dev/null",
                "-c",
                "core.fsmonitor=false",
                verb,
                "--no-ext-diff",
                "--no-textconv",
            ])
            .args(options);
        }
        Some((
            &("rev-parse" | "ls-files" | "grep" | "merge-base" | "rev-list" | "status"
            | "symbolic-ref" | "ls-tree" | "cat-file" | "for-each-ref" | "name-rev"),
            _,
        )) => {
            git.args([
                "-c",
                "core.hooksPath=/dev/null",
                "-c",
                "core.fsmonitor=false",
            ])
            .args(args);
        }
        _ => {
            git.args(args);
        }
    }
    match git
        .current_dir(cwd)
        .env("LC_ALL", "C")
        .env("LANGUAGE", "C")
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

#[derive(Debug, Default)]
pub struct GitWorkspaceFiles {
    pub files: Vec<String>,
    pub sparse_exclusions: BTreeSet<String>,
}

pub fn git_workspace_files(root: &Path) -> Result<GitWorkspaceFiles, String> {
    let out = git_exec(root, &["ls-files", "-v", "-z", "-co", "--exclude-standard"]);
    if !out.ok() {
        return Err("pdd could not list the Git files of this repository.".to_string());
    }

    // With --sparse omitted, Git expands sparse-directory index entries to file records.
    let mut files = BTreeSet::new();
    let mut sparse_exclusions = BTreeSet::new();
    for record in out.stdout.split(|byte| *byte == 0) {
        let [tag, b' ', name @ ..] = record else {
            continue;
        };
        let Ok(path) = std::str::from_utf8(name) else {
            continue;
        };
        if matches!(tag, b'S' | b's')
            && fs::symlink_metadata(root.join(path))
                .is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound)
        {
            sparse_exclusions.insert(path.to_owned());
        } else {
            files.insert(path.to_owned());
        }
    }
    sparse_exclusions.retain(|path| !files.contains(path));
    Ok(GitWorkspaceFiles {
        files: files.into_iter().collect(),
        sparse_exclusions,
    })
}

pub const SPARSE_PATH_GUIDANCE: &str =
    "Expand the sparse checkout to include this path, or rerun in a full checkout.";

pub fn sparse_scope_note(excluded: usize, scope: &str) -> Option<String> {
    (excluded > 0).then(|| {
        let noun = if excluded == 1 { "path" } else { "paths" };
        format!("Sparse checkout: {scope} ({excluded} tracked {noun} excluded). Rerun in a full checkout for a repository-wide check.")
    })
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
    descend: &impl Fn(&str) -> bool,
) {
    let local = parse_gitignore_file(&abs_dir.join(".gitignore"), rel_dir);
    let merged: Vec<GitignoreRule>;
    let rules: &[GitignoreRule] = if local.is_empty() {
        inherited
    } else {
        merged = inherited.iter().cloned().chain(local).collect();
        &merged
    };
    let Ok(rd) = fs::read_dir(abs_dir) else {
        return;
    };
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
            if DEFAULT_IGNORED_DIRS.contains(&name.as_str()) || !descend(&rel) {
                continue;
            }
            if is_ignored_by_rules(&rel, true, rules) {
                continue;
            }
            walk_dir_recursive(&path, &rel, rules, out, descend);
        } else if ft.is_file() {
            if name != ".gitignore" && is_ignored_by_rules(&rel, false, rules) {
                continue;
            }
            out.insert(rel);
        }
    }
}

/// Symlink-safe, `.gitignore`-aware filesystem walk fallback for non-`.git` / air-gapped workspaces.
pub fn walk_workspace_files(root: &Path) -> Result<Vec<String>, String> {
    walk_workspace_files_filtered(root, |_| true)
}

pub fn walk_workspace_files_filtered(
    root: &Path,
    descend: impl Fn(&str) -> bool,
) -> Result<Vec<String>, String> {
    let real_root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let mut out = BTreeSet::new();
    walk_dir_recursive(&real_root, "", &[], &mut out, &descend);
    Ok(out.into_iter().collect())
}

#[cfg(all(test, unix))]
#[test]
fn workspace_listing_distinguishes_skip_flags_from_missing_files() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let files = ["excluded\npath", "materialized path", "removed", "regular"];
    assert!(git_exec(root, &["init", "-q"]).ok());
    for path in files {
        fs::write(root.join(path), "fixture\n").unwrap();
    }
    assert!(git_exec(root, &["add", "."]).ok());
    assert!(git_exec(
        root,
        &["update-index", "--skip-worktree", files[0], files[1]]
    )
    .ok());
    assert!(git_exec(
        root,
        &["update-index", "--assume-unchanged", files[0], files[3]]
    )
    .ok());
    for path in [files[0], files[2]] {
        fs::remove_file(root.join(path)).unwrap();
    }
    fs::write(root.join("untracked"), "fixture\n").unwrap();

    let listing = git_workspace_files(root).unwrap();
    assert_eq!(listing.files, [files[1], files[3], files[2], "untracked"]);
    assert_eq!(
        listing.sparse_exclusions,
        BTreeSet::from([files[0].to_owned()])
    );
    assert!(git_files(root).unwrap().iter().any(|path| path == files[0]));
}

#[cfg(test)]
#[test]
fn workspace_listing_uses_the_linked_worktrees_sparse_index() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("repo");
    let linked = dir.path().join("linked");
    fs::create_dir(&root).unwrap();
    fs::create_dir(root.join("catalog")).unwrap();
    fs::create_dir(root.join("game")).unwrap();
    fs::write(root.join("catalog/rules.md"), "fixture\n").unwrap();
    fs::write(root.join("game/rules.md"), "fixture\n").unwrap();
    for args in [
        &["init", "-q"][..],
        &["add", "."],
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "fixture",
        ],
        &["worktree", "add", "--detach", linked.to_str().unwrap()],
    ] {
        assert!(git_exec(&root, args).ok(), "git {args:?}");
    }
    assert!(git_exec(
        &linked,
        &[
            "sparse-checkout",
            "set",
            "--cone",
            "--sparse-index",
            "catalog"
        ]
    )
    .ok());
    let sparse_index = git_exec(&linked, &["ls-files", "--sparse"]);
    assert!(sparse_index
        .stdout_utf8()
        .lines()
        .any(|path| path == "game/"));
    let listing = git_workspace_files(&linked).unwrap();
    assert_eq!(listing.files, ["catalog/rules.md"]);
    assert_eq!(
        listing.sparse_exclusions,
        BTreeSet::from(["game/rules.md".to_owned()])
    );
    assert!(git_workspace_files(&root)
        .unwrap()
        .sparse_exclusions
        .is_empty());
}

#[cfg(test)]
#[test]
fn audit_literal_diff_disables_external_converters_and_monitors() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for args in [
        &["init", "-q"][..],
        &["config", "diff.demo.textconv", "false"],
    ] {
        assert!(git_exec(root, args).ok());
    }
    std::fs::write(root.join(".gitattributes"), "demo diff=demo\n").unwrap();
    std::fs::write(root.join("demo"), "before\n").unwrap();
    assert!(git_exec(root, &["add", "demo"]).ok());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let monitor = root.join("monitor");
        std::fs::write(&monitor, "#!/bin/sh\ntouch monitor-ran\n").unwrap();
        std::fs::set_permissions(&monitor, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert!(git_exec(root, &["config", "core.fsmonitor", "./monitor"]).ok());
    }
    std::fs::write(root.join("demo"), "after\n").unwrap();
    for prefix in [
        &["--literal-pathspecs"][..],
        &[
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "-c",
            "diff.noprefix=false",
        ],
    ] {
        let args = [prefix, &["diff", "--", "demo"]].concat();
        let output = git_exec(root, &args);
        assert!(output.ok() && output.stdout_utf8().contains("+after"));
        let status = git_exec(root, &[prefix, &["status", "--porcelain"]].concat());
        assert!(status.ok() && !root.join("monitor-ran").exists());
    }
}

#[cfg(test)]
#[test]
fn git_exec_preserves_attr_source_global_option_before_diff() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["config", "user.name", "Test"],
        &["config", "user.email", "test@example.com"],
    ] {
        assert!(git_exec(root, args).ok());
    }
    std::fs::write(root.join("app.rs"), "fn main() { println!(\"v1\"); }\n").unwrap();
    assert!(git_exec(root, &["add", "app.rs"]).ok());
    assert!(git_exec(root, &["commit", "-q", "-m", "base"]).ok());
    let base_sha = git_exec(root, &["rev-parse", "HEAD"])
        .stdout_utf8()
        .trim()
        .to_string();

    // Candidate marks *.rs as binary in .gitattributes.
    std::fs::write(root.join(".gitattributes"), "*.rs binary\n").unwrap();
    std::fs::write(root.join("app.rs"), "fn main() { println!(\"v2\"); }\n").unwrap();

    let attr_arg = format!("--attr-source={base_sha}");
    let out = git_exec(
        root,
        &[&attr_arg, "diff", "--numstat", &base_sha, "--", "app.rs"],
    );
    if !out.ok()
        && out
            .stderr_utf8()
            .to_ascii_lowercase()
            .contains("unknown option")
    {
        // Git < 2.40 does not support --attr-source.
        return;
    }
    assert!(out.ok(), "stderr: {}", out.stderr_utf8());
    assert!(
        out.stdout_utf8().starts_with("1\t1\tapp.rs"),
        "expected text numstat with --attr-source={base_sha}, got: {:?}",
        out.stdout_utf8()
    );
}

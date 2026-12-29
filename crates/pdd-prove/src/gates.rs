// Prompt: prompts/cli/prove.prompt.md

use pdd_core::discovery::parse_prompt_frontmatter;
use pdd_core::ownership::{header_entries_for_path, prompt_claims, HEAD_LIMIT};
use pdd_core::prompt_meta::is_native_only_prompt;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, split_null_tokens};
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::format_teaching_detail;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;

const SHADOW_RUNTIME_BINS: &[&str] = &[
    "node", "npm", "python", "python3", "pytest", "go", "cargo", "sh", "bash",
];

const SHADOW_BIN_ALL_PATHSPECS: &[&str] = &[
    ":(glob)**/node_modules/.bin/**",
    ":(glob)**/.venv/bin/**",
    ":(glob)**/venv/bin/**",
];
const SHADOW_BIN_VENV_PATHSPECS: &[&str] = &[":(glob)**/.venv/bin/**", ":(glob)**/venv/bin/**"];

#[derive(Clone, Copy, PartialEq, Eq)]
enum BinarySource {
    Tracked,
    Untracked,
    OnDisk,
    Diff,
}

struct ShadowPath<'a> {
    prefix: String,
    root_dir: String,
    ignore_dir: String,
    is_venv: bool,
    binary_name: &'a str,
}

fn match_shadow_path(rel_path: &str) -> Option<ShadowPath<'_>> {
    let parts: Vec<_> = rel_path.split('/').collect();
    let (position, pair) = parts
        .windows(2)
        .take(parts.len().saturating_sub(2))
        .enumerate()
        .find(|(_, pair)| matches!(pair, ["node_modules", ".bin"] | [".venv" | "venv", "bin"]))?;
    let binary_name = parts[position + 2..].iter().rev().find(|s| !s.is_empty())?;
    let dir = pair[0];
    Some(ShadowPath {
        prefix: format!("{}/", parts[..=position + 1].join("/")),
        root_dir: format!("{}/", parts[..=position].join("/")),
        ignore_dir: format!("{dir}/"),
        is_venv: dir != "node_modules",
        binary_name,
    })
}

fn format_shadow_binary_error(
    rel_path: &str,
    matched: &ShadowPath<'_>,
    source: BinarySource,
) -> String {
    let prefix = &matched.prefix;
    let ignore_dir = &matched.ignore_dir;
    let root_dir = &matched.root_dir;
    let cached_rm_arg = if root_dir
        .chars()
        .any(|c| c.is_whitespace() || matches!(c, '"' | '\'' | '$' | '`' | '\\'))
    {
        format!("'{}'", root_dir.replace('\'', "'\\''"))
    } else {
        root_dir.clone()
    };
    let is_venv = matched.is_venv;
    let is_core_runtime_bin =
        !matched.is_venv && SHADOW_RUNTIME_BINS.contains(&matched.binary_name);

    let (invariant, fix) = if is_venv {
        match source {
            BinarySource::Untracked => (
                format!("Untracked shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore for a local Python virtual environment, or remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
            ),
            BinarySource::Tracked => (
                format!("Git-tracked shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Remove \"{rel_path}\" from git tracking (for example `git rm -r --cached {cached_rm_arg}`) and add \"{ignore_dir}\" to .gitignore"),
            ),
            _ => (
                format!("Shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore if this is an untracked local Python virtual environment, or remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
            ),
        }
    } else if source == BinarySource::OnDisk {
        let bin_label = matched.binary_name;
        (
            format!("Shadow binary \"{rel_path}\" under {prefix} shadows core runtime binary \"{bin_label}\" on PATH during test commands"),
            format!("Remove \"{rel_path}\" so repository commands execute the authentic host toolchain"),
        )
    } else if source == BinarySource::Untracked {
        let fix = if is_core_runtime_bin {
            format!(
                "Remove \"{rel_path}\" so repository commands execute the authentic host toolchain"
            )
        } else {
            format!("Add \"{ignore_dir}\" to .gitignore for local dependencies, or remove \"{rel_path}\" so host toolchain binaries are not shadowed")
        };
        (
            format!("Untracked shadow binary \"{rel_path}\" under {prefix} can intercept repository test commands"),
            fix,
        )
    } else if source == BinarySource::Tracked {
        let fix = if is_core_runtime_bin {
            format!("Remove \"{rel_path}\" from git tracking and disk so repository commands execute the authentic host toolchain")
        } else {
            format!("Remove \"{rel_path}\" from git tracking (for example `git rm -r --cached {cached_rm_arg}`) and add \"{ignore_dir}\" to .gitignore")
        };
        (
            format!("Git-tracked shadow binary \"{rel_path}\" under {prefix} can intercept repository test commands"),
            fix,
        )
    } else {
        (
            format!("Shadow binary \"{rel_path}\" under {prefix} can intercept repository test commands"),
            format!("Remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
        )
    };

    let detail = format_teaching_detail(&invariant, &fix, "pdd prove");
    format!("Error: diff gate: {rel_path}:1 [diff-shadow-bin] {detail}")
}

pub(crate) fn shadow_binary_errors(
    root: &Path,
    touched_files: &[String],
    base_sha: &str,
) -> Vec<String> {
    let mut errors = Vec::new();
    let mut seen = HashSet::new();
    let mut add_hit = |rel_path: &str, source: BinarySource| {
        if let Some(matched) = match_shadow_path(rel_path) {
            if seen.insert(rel_path.to_owned()) {
                errors.push(format_shadow_binary_error(rel_path, &matched, source));
            }
        }
    };

    for (source, args, paths) in [
        (
            BinarySource::Tracked,
            &["ls-files", "-z", "--"][..],
            SHADOW_BIN_VENV_PATHSPECS,
        ),
        (
            BinarySource::Tracked,
            &[
                "diff",
                "--diff-filter=d",
                "--name-only",
                "-z",
                base_sha,
                "--",
            ],
            SHADOW_BIN_ALL_PATHSPECS,
        ),
        (
            BinarySource::Untracked,
            &["ls-files", "--others", "--exclude-standard", "-z", "--"],
            SHADOW_BIN_ALL_PATHSPECS,
        ),
    ] {
        let args = [args, paths].concat();
        let found = git_exec(root, &args);
        if found.ok() {
            for rel_path in split_null_tokens(&found.stdout_utf8()) {
                add_hit(&rel_path, source);
            }
        }
    }

    for bin in SHADOW_RUNTIME_BINS {
        let rel_path = format!("node_modules/.bin/{bin}");
        if fs::symlink_metadata(root.join(&rel_path))
            .is_ok_and(|meta| meta.file_type().is_file() || meta.file_type().is_symlink())
        {
            add_hit(&rel_path, BinarySource::OnDisk);
        }
    }

    for rel_path in touched_files {
        add_hit(rel_path, BinarySource::Diff);
    }

    errors
}

pub(crate) fn untrusted_lint_config_reason(
    base_raw: Option<&str>,
    worktree_raw: Option<&str>,
    ignored_overrides: &[String],
) -> Option<String> {
    fn lint_section(raw: Option<&str>) -> Option<Value> {
        let mut config = serde_json::from_str::<Value>(raw?).ok()?;
        let lint = config.as_object_mut()?.remove("lint")?;
        (!lint.is_null()).then_some(lint)
    }

    if lint_section(base_raw) == lint_section(worktree_raw) && ignored_overrides.is_empty() {
        return None;
    }
    let details = if ignored_overrides.is_empty() {
        String::new()
    } else {
        format!(" ({})", ignored_overrides.join(", "))
    };
    Some(format!(
        "[lint-config-untrusted] Working-tree/branch lint overrides{details} differ from the merge base; human review required before execution."
    ))
}

const GIT_PATHSPEC_BATCH_SIZE: usize = 256;

/// Returns `true` when `path_bytes` lies inside a non-project directory (`.pdd/`, `.git/`,
/// `fixtures/`, `__fixtures__/`, `testdata/`, `examples/`, `mocks/`, `__mocks__/`, `snapshots/`,
/// `__snapshots__/`, or `node_modules/`), matching fixture/example exclusions in `pdd-core` and
/// `pdd-lint`. Only directory segments (not the filename) are checked, and operating on raw bytes
/// avoids failing on negative test fixtures with non-UTF-8 filenames.
fn is_non_project_prompt_path_bytes(path_bytes: &[u8]) -> bool {
    let mut segments = path_bytes.split(|&b| b == b'/');
    let _filename = segments.next_back();
    segments.any(|seg| {
        seg.eq_ignore_ascii_case(b".pdd")
            || seg.eq_ignore_ascii_case(b".git")
            || seg.eq_ignore_ascii_case(b"fixtures")
            || seg.eq_ignore_ascii_case(b"__fixtures__")
            || seg.eq_ignore_ascii_case(b"testdata")
            || seg.eq_ignore_ascii_case(b"examples")
            || seg.eq_ignore_ascii_case(b"mocks")
            || seg.eq_ignore_ascii_case(b"__mocks__")
            || seg.eq_ignore_ascii_case(b"snapshots")
            || seg.eq_ignore_ascii_case(b"__snapshots__")
            || seg.eq_ignore_ascii_case(b"node_modules")
    })
}

fn is_excluded_prompt_path(path: &str, ignore_paths: &[GlobMatcher]) -> bool {
    is_non_project_prompt_path_bytes(path.as_bytes())
        || ignore_paths.iter().any(|matcher| matcher.matches(path))
}

enum OwnsPattern {
    ExactOrDir(String),
    Glob(GlobMatcher),
}

impl OwnsPattern {
    fn parse(raw: &str) -> Result<Self, String> {
        let normalized = raw.trim().replace('\\', "/");
        let pat = normalized.strip_prefix("./").unwrap_or(&normalized);
        if pat.is_empty() || pat.starts_with('/') || pat.split('/').any(|s| s == "..") {
            return Err(format!("invalid owns pattern \"{raw}\""));
        }
        if pat.contains('*') || pat.contains('?') || pat.contains('[') || pat.contains('{') {
            compile_glob_matcher(pat)
                .map(Self::Glob)
                .ok_or_else(|| format!("unsupported or oversized owns glob \"{raw}\""))
        } else {
            Ok(Self::ExactOrDir(pat.trim_end_matches('/').to_string()))
        }
    }

    fn matches(&self, path: &str) -> bool {
        match self {
            Self::ExactOrDir(prefix) => {
                !prefix.is_empty() && (path == prefix || path.starts_with(&format!("{prefix}/")))
            }
            Self::Glob(matcher) => matcher.matches(path),
        }
    }
}

/// Configure a `git` command for strictly offline, hook-free, non-interactive local object access.
///
/// Sets `GIT_NO_LAZY_FETCH=1`, `GIT_ALLOW_PROTOCOL=""` (overrides every `protocol.<name>.allow`
/// config and inherited env var across all Git versions), `GIT_TERMINAL_PROMPT=0`, and
/// `-c protocol.allow=never` so no remote transport can execute and partial clones fail closed.
fn offline_git_command(root: &Path) -> std::process::Command {
    let mut cmd = std::process::Command::new("git");
    cmd.args([
        "-c",
        "core.hooksPath=/dev/null",
        "-c",
        "core.fsmonitor=false",
        "-c",
        "protocol.allow=never",
    ])
    .env("LC_ALL", "C")
    .env("GIT_NO_LAZY_FETCH", "1")
    .env("GIT_ALLOW_PROTOCOL", "")
    .env("GIT_TERMINAL_PROMPT", "0")
    .current_dir(root);
    cmd
}

/// Stream up to `max_bytes` of each requested blob OID in bounded offline `git cat-file --batch`
/// chunks (`GIT_PATHSPEC_BATCH_SIZE` OIDs per process), invoking `on_blob(oid, total_size, bytes)`
/// incrementally so blob buffers and stdin payloads remain strictly bounded.
///
/// Uses a dedicated stdin writer thread and a full-drain stderr reader thread (keeping a 4 KiB
/// diagnostic excerpt) so pipes cannot deadlock, discards bytes past `max_bytes` into `io::sink()`
/// without allocating them, verifies exact framing and EOF, and enforces `status.success()`.
fn visit_git_blobs_batch<F>(
    root: &Path,
    unique_oids: &[String],
    max_bytes: usize,
    mut on_blob: F,
) -> Result<(), String>
where
    F: FnMut(&str, u64, &[u8]) -> Result<(), String>,
{
    for chunk in unique_oids.chunks(GIT_PATHSPEC_BATCH_SIZE) {
        visit_git_blobs_chunk(root, chunk, max_bytes, &mut on_blob)?;
    }
    Ok(())
}

fn visit_git_blobs_chunk<F>(
    root: &Path,
    unique_oids: &[String],
    max_bytes: usize,
    on_blob: &mut F,
) -> Result<(), String>
where
    F: FnMut(&str, u64, &[u8]) -> Result<(), String>,
{
    use std::io::{BufRead, BufReader, Read, Write};
    use std::process::Stdio;

    if unique_oids.is_empty() {
        return Ok(());
    }

    let mut child = offline_git_command(root)
        .args(["cat-file", "--batch"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("failed to spawn git cat-file --batch: {err}"))?;

    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| "git cat-file --batch stdin unavailable".to_string())?;
    let input_payload: Vec<u8> = {
        let mut buf = Vec::with_capacity(unique_oids.len() * 41);
        for oid in unique_oids {
            buf.extend_from_slice(oid.as_bytes());
            buf.push(b'\n');
        }
        buf
    };
    let writer_handle = std::thread::spawn(move || {
        let res = stdin.write_all(&input_payload);
        drop(stdin);
        res
    });

    let stderr_handle = child.stderr.take().map(|mut err_stream| {
        std::thread::spawn(move || {
            let mut excerpt = Vec::new();
            let mut scratch = [0u8; 4096];
            loop {
                match err_stream.read(&mut scratch) {
                    Ok(0) => break,
                    Ok(n) => {
                        if excerpt.len() < 4096 {
                            let take = (4096 - excerpt.len()).min(n);
                            excerpt.extend_from_slice(&scratch[..take]);
                        }
                    }
                    Err(_) => break,
                }
            }
            excerpt
        })
    });

    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "git cat-file --batch stdout unavailable".to_string())?;
    let mut reader = BufReader::new(stdout);
    let mut parse_err: Option<String> = None;
    let mut bytes: Vec<u8> = Vec::new();

    for expected_oid in unique_oids {
        let mut header = String::new();
        match reader.read_line(&mut header) {
            Ok(0) => {
                parse_err = Some(format!(
                    "git cat-file --batch ended early while reading {expected_oid}"
                ));
                break;
            }
            Ok(_) => {}
            Err(err) => {
                parse_err = Some(format!(
                    "failed reading git cat-file header for {expected_oid}: {err}"
                ));
                break;
            }
        }
        let line = header.trim_end_matches(['\r', '\n']);
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() != 3 || parts[0] != expected_oid || parts[1] != "blob" {
            parse_err = Some(format!(
                "unexpected git cat-file --batch response for {expected_oid}: \"{line}\""
            ));
            break;
        }
        let Ok(total_size) = parts[2].parse::<u64>() else {
            parse_err = Some(format!(
                "invalid blob size in git cat-file --batch for {expected_oid}: \"{line}\""
            ));
            break;
        };
        let to_read = (total_size.min(max_bytes as u64)) as usize;
        bytes.resize(to_read, 0);
        if let Err(err) = reader.read_exact(&mut bytes) {
            parse_err = Some(format!(
                "failed reading git blob payload for {expected_oid}: {err}"
            ));
            break;
        }
        let remaining = total_size - to_read as u64;
        if remaining > 0 {
            match std::io::copy(&mut reader.by_ref().take(remaining), &mut std::io::sink()) {
                Ok(copied) if copied == remaining => {}
                Ok(copied) => {
                    parse_err = Some(format!(
                        "truncated git blob tail for {expected_oid}: drained {copied} of {remaining} bytes"
                    ));
                    break;
                }
                Err(err) => {
                    parse_err = Some(format!(
                        "failed draining git blob tail for {expected_oid}: {err}"
                    ));
                    break;
                }
            }
        }
        let mut nl = [0u8; 1];
        if let Err(err) = reader.read_exact(&mut nl) {
            parse_err = Some(format!(
                "missing git cat-file record terminator for {expected_oid}: {err}"
            ));
            break;
        }
        if nl[0] != b'\n' {
            parse_err = Some(format!(
                "unexpected git cat-file record terminator byte {} for {expected_oid}",
                nl[0]
            ));
            break;
        }
        if let Err(err) = on_blob(expected_oid, total_size, &bytes) {
            parse_err = Some(err);
            break;
        }
    }
    if parse_err.is_none() {
        let mut trailing = [0u8; 1];
        match reader.read(&mut trailing) {
            Ok(0) => {}
            Ok(_) => {
                parse_err =
                    Some("unexpected trailing output from git cat-file --batch".to_string());
            }
            Err(err) => {
                parse_err = Some(format!(
                    "failed checking EOF on git cat-file --batch stdout: {err}"
                ));
            }
        }
    }

    drop(reader);
    let writer_res = writer_handle
        .join()
        .map_err(|_| "git cat-file stdin writer panicked".to_string())?;
    let status = child
        .wait()
        .map_err(|err| format!("failed waiting on git cat-file --batch: {err}"))?;
    let err_buf = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();

    if let Some(err) = parse_err {
        return Err(err);
    }
    if let Err(err) = writer_res {
        return Err(format!(
            "failed writing to git cat-file --batch stdin: {err}"
        ));
    }
    if !status.success() {
        return Err(format!(
            "git cat-file --batch failed (exit {:?}): {}",
            status.code(),
            String::from_utf8_lossy(&err_buf).trim()
        ));
    }
    Ok(())
}

fn is_valid_git_oid(oid: &str) -> bool {
    matches!(oid.len(), 40 | 64) && oid.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Stream NUL-delimited records from an offline `git ls-tree ... -z` command without buffering
/// the entire repository tree in memory. Strictly validates record framing (`<mode> <type> <oid>\t<path>\0`)
/// and invokes `on_blob(oid, raw_path)` only for regular-file blobs (`100644`/`100755`).
fn stream_ls_tree_regular_blobs<F>(root: &Path, args: &[&str], mut on_blob: F) -> Result<(), String>
where
    F: FnMut(&str, &[u8]) -> Result<(), String>,
{
    use std::io::{BufRead, BufReader, Read};
    use std::process::Stdio;

    let mut child = offline_git_command(root)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("failed to spawn git ls-tree at merge base: {err}"))?;

    let stderr_handle = child.stderr.take().map(|mut err_stream| {
        std::thread::spawn(move || {
            let mut excerpt = Vec::new();
            let mut scratch = [0u8; 4096];
            loop {
                match err_stream.read(&mut scratch) {
                    Ok(0) => break,
                    Ok(n) => {
                        if excerpt.len() < 4096 {
                            let take = (4096 - excerpt.len()).min(n);
                            excerpt.extend_from_slice(&scratch[..take]);
                        }
                    }
                    Err(_) => break,
                }
            }
            excerpt
        })
    });

    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "git ls-tree stdout unavailable".to_string())?;
    let mut reader = BufReader::new(stdout);
    let mut record = Vec::new();
    let mut parse_err: Option<String> = None;

    loop {
        record.clear();
        match reader.read_until(b'\0', &mut record) {
            Ok(0) => break,
            Ok(_) => {}
            Err(err) => {
                parse_err = Some(format!("failed reading git ls-tree output: {err}"));
                break;
            }
        }
        if record.last() != Some(&b'\0') {
            parse_err = Some("truncated git ls-tree -z record missing NUL terminator".to_string());
            break;
        }
        record.pop();
        let Some(tab_pos) = record.iter().position(|&b| b == b'\t') else {
            parse_err = Some("malformed git ls-tree -z record missing tab separator".to_string());
            break;
        };
        let (meta_bytes, rest) = record.split_at(tab_pos);
        let path_bytes = &rest[1..];
        let Ok(meta) = std::str::from_utf8(meta_bytes) else {
            parse_err = Some("malformed git ls-tree -z record with non-UTF-8 metadata".to_string());
            break;
        };
        let parts: Vec<&str> = meta.split_whitespace().collect();
        if parts.len() != 3 || !is_valid_git_oid(parts[2]) {
            parse_err = Some(format!("malformed git ls-tree -z metadata: \"{meta}\""));
            break;
        }
        if matches!(parts[0], "100644" | "100755") && parts[1] == "blob" {
            if let Err(err) = on_blob(parts[2], path_bytes) {
                parse_err = Some(err);
                break;
            }
        }
    }

    drop(reader);
    let status = child
        .wait()
        .map_err(|err| format!("failed waiting on git ls-tree at merge base: {err}"))?;
    let err_buf = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();

    if let Some(err) = parse_err {
        return Err(err);
    }
    if !status.success() {
        return Err(format!(
            "git ls-tree at merge base failed (exit {:?}): {}",
            status.code(),
            String::from_utf8_lossy(&err_buf).trim()
        ));
    }
    Ok(())
}

/// Stream `git ls-tree -r -z` at `base_sha` offline in a single pass, collecting:
/// 1. All regular-file `*.prompt.md` blobs (failing closed on non-UTF-8 or non-canonical paths).
/// 2. Regular-file blobs whose path is in `scope_paths` (avoiding pathspec `ARG_MAX` limits).
type BaseTreeBlobs = (BTreeMap<String, String>, BTreeMap<String, String>);

fn list_base_prompt_and_scope_blobs(
    root: &Path,
    base_sha: &str,
    scope_paths: &HashSet<&str>,
    ignore_paths: &[GlobMatcher],
) -> Result<BaseTreeBlobs, String> {
    let mut prompt_blobs = BTreeMap::new();
    let mut scope_blobs = BTreeMap::new();
    stream_ls_tree_regular_blobs(
        root,
        &["ls-tree", "-r", "-z", base_sha],
        |oid, path_bytes| {
            if path_bytes.ends_with(b".prompt.md") {
                if is_non_project_prompt_path_bytes(path_bytes) {
                    return Ok(());
                }
                let path = std::str::from_utf8(path_bytes).map_err(|_| {
                    "merge-base contains a non-UTF-8 .prompt.md path that cannot be reliably inspected"
                        .to_string()
                })?;
                if !is_canonical_repo_path(path) {
                    return Err(format!(
                        "merge-base contains a non-canonical .prompt.md path: {path}"
                    ));
                }
                if ignore_paths.iter().any(|matcher| matcher.matches(path)) {
                    return Ok(());
                }
                prompt_blobs.insert(path.to_string(), oid.to_string());
            } else if let Ok(path) = std::str::from_utf8(path_bytes) {
                if scope_paths.contains(path) {
                    scope_blobs.insert(path.to_string(), oid.to_string());
                }
            }
            Ok(())
        },
    )?;
    Ok((prompt_blobs, scope_blobs))
}

/// Stream `git ls-files -v -s -z` offline without buffering the entire repository path list.
///
type WorkingTreeIndexEntries = (
    BTreeSet<String>,
    BTreeMap<String, String>,
    BTreeMap<String, String>,
);

/// Returns `(disk_prompts, sparse_prompt_blobs, sparse_file_blobs)`:
/// - `disk_prompts`: tracked regular-file `*.prompt.md` paths checked out on disk.
/// - `sparse_prompt_blobs`: tracked regular-file `*.prompt.md` paths marked skip-worktree (`S`/`s`)
///   by sparse checkout, paired with their indexed blob OIDs so discovery inspects them offline.
/// - `sparse_file_blobs`: tracked regular-file skip-worktree (`S`/`s`) paths in `scope_paths`,
///   paired with their indexed blob OIDs so `Prompt:` headers on sparse-excluded files are checked.
///
/// Fails closed on malformed records, unmerged `.prompt.md` stages, or non-UTF-8/non-canonical paths.
fn list_working_tree_prompt_entries(
    root: &Path,
    scope_paths: &HashSet<&str>,
    ignore_paths: &[GlobMatcher],
) -> Result<WorkingTreeIndexEntries, String> {
    use std::io::{BufRead, BufReader, Read};
    use std::process::Stdio;

    let mut child = offline_git_command(root)
        .args(["ls-files", "-v", "-s", "-z"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| format!("failed to spawn git ls-files: {err}"))?;

    let stderr_handle = child.stderr.take().map(|mut err_stream| {
        std::thread::spawn(move || {
            let mut excerpt = Vec::new();
            let mut scratch = [0u8; 4096];
            loop {
                match err_stream.read(&mut scratch) {
                    Ok(0) => break,
                    Ok(n) => {
                        if excerpt.len() < 4096 {
                            let take = (4096 - excerpt.len()).min(n);
                            excerpt.extend_from_slice(&scratch[..take]);
                        }
                    }
                    Err(_) => break,
                }
            }
            excerpt
        })
    });

    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "git ls-files stdout unavailable".to_string())?;
    let mut reader = BufReader::new(stdout);
    let mut record = Vec::new();
    let mut disk_prompts = BTreeSet::new();
    let mut sparse_prompt_blobs = BTreeMap::new();
    let mut sparse_file_blobs = BTreeMap::new();
    let mut parse_err: Option<String> = None;

    loop {
        record.clear();
        match reader.read_until(b'\0', &mut record) {
            Ok(0) => break,
            Ok(_) => {}
            Err(err) => {
                parse_err = Some(format!("failed reading git ls-files output: {err}"));
                break;
            }
        }
        if record.last() != Some(&b'\0') {
            parse_err =
                Some("truncated git ls-files -v -s -z record missing NUL terminator".to_string());
            break;
        }
        record.pop();
        let Some(tab_pos) = record.iter().position(|&b| b == b'\t') else {
            parse_err =
                Some("malformed git ls-files -v -s -z record missing tab separator".to_string());
            break;
        };
        let (meta_bytes, rest) = record.split_at(tab_pos);
        let path_bytes = &rest[1..];
        let Ok(meta) = std::str::from_utf8(meta_bytes) else {
            parse_err =
                Some("malformed git ls-files -v -s -z record with non-UTF-8 metadata".to_string());
            break;
        };
        let parts: Vec<&str> = meta.split_whitespace().collect();
        if parts.len() != 4 || parts[0].len() != 1 || !is_valid_git_oid(parts[2]) {
            parse_err = Some(format!(
                "malformed git ls-files -v -s -z metadata: \"{meta}\""
            ));
            break;
        }
        let tag = parts[0];
        let mode = parts[1];
        let oid = parts[2];
        let stage = parts[3];
        // Skip tracked symlinks (`120000`) and submodules (`160000`), matching merge-base rules.
        if !matches!(mode, "100644" | "100755") {
            continue;
        }
        if !path_bytes.ends_with(b".prompt.md") {
            if matches!(tag, "S" | "s") && stage == "0" {
                if let Ok(path) = std::str::from_utf8(path_bytes) {
                    if scope_paths.contains(path) {
                        sparse_file_blobs.insert(path.to_string(), oid.to_string());
                    }
                }
            }
            continue;
        }
        if is_non_project_prompt_path_bytes(path_bytes) {
            continue;
        }
        let Ok(path) = std::str::from_utf8(path_bytes) else {
            parse_err = Some(
                "working-tree index contains a non-UTF-8 .prompt.md path that cannot be reliably inspected"
                    .to_string(),
            );
            break;
        };
        if !is_canonical_repo_path(path) {
            parse_err = Some(format!(
                "working-tree index contains a non-canonical .prompt.md path: {path}"
            ));
            break;
        }
        if ignore_paths.iter().any(|matcher| matcher.matches(path)) {
            continue;
        }
        if stage != "0" {
            parse_err = Some(format!(
                "working-tree index has an unmerged conflict for prompt {path}"
            ));
            break;
        }
        if matches!(tag, "S" | "s") {
            sparse_prompt_blobs.insert(path.to_string(), oid.to_string());
        } else {
            disk_prompts.insert(path.to_string());
        }
    }

    drop(reader);
    let status = child
        .wait()
        .map_err(|err| format!("failed waiting on git ls-files: {err}"))?;
    let err_buf = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();

    if let Some(err) = parse_err {
        return Err(err);
    }
    if !status.success() {
        return Err(format!(
            "git ls-files failed (exit {:?}): {}",
            status.code(),
            String::from_utf8_lossy(&err_buf).trim()
        ));
    }
    Ok((disk_prompts, sparse_prompt_blobs, sparse_file_blobs))
}

/// Collect modified non-Prompt-Space files owned by at least one `kind: native-only` prompt.
///
/// Evaluates `kind: native-only` classification and all three ownership forms (`Prompt:` headers,
/// opening `Own` claims, and YAML `owns:` patterns) independently within each snapshot:
/// - Working-tree snapshot applies only to existing (non-deleted) touched files.
/// - Merge-base snapshot applies to all touched files under `trust_base`, and strictly to
///   deleted touched files under `--trust-worktree`, preventing cross-snapshot leakage and
///   blocking branch-side stripping of `kind: native-only`, `Own`, `owns:`, or `Prompt:` headers.
pub(crate) fn collect_native_only_boundaries<F>(
    root: &Path,
    base_sha: &str,
    trust_base: bool,
    touched_files: &[String],
    deleted_set: &HashSet<&str>,
    ignore_paths: &[GlobMatcher],
    is_prompt_space: F,
) -> Result<Vec<(String, Vec<String>)>, String>
where
    F: Fn(&str, bool) -> bool,
{
    let non_prompt_touched: Vec<String> = touched_files
        .iter()
        .filter(|path| !is_prompt_space(path, deleted_set.contains(path.as_str())))
        .cloned()
        .collect();
    if non_prompt_touched.is_empty() {
        return Ok(Vec::new());
    }

    let existing_touched: Vec<String> = non_prompt_touched
        .iter()
        .filter(|path| !deleted_set.contains(path.as_str()))
        .cloned()
        .collect();
    let deleted_touched: Vec<String> = non_prompt_touched
        .iter()
        .filter(|path| deleted_set.contains(path.as_str()))
        .cloned()
        .collect();

    let mut owners_by_file: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    // --- Snapshot 1: working tree (applies strictly to non-deleted touched files) ---
    if !existing_touched.is_empty() {
        let existing_set: HashSet<&str> = existing_touched.iter().map(String::as_str).collect();
        let (mut wt_candidate_prompts, wt_sparse_prompt_blobs, wt_sparse_file_blobs) =
            list_working_tree_prompt_entries(root, &existing_set, ignore_paths)?;
        for prompt_path in wt_sparse_prompt_blobs.keys() {
            wt_candidate_prompts.insert(prompt_path.clone());
        }
        for path in touched_files {
            if !deleted_set.contains(path.as_str())
                && path.ends_with(".prompt.md")
                && !is_excluded_prompt_path(path, ignore_paths)
            {
                if !is_canonical_repo_path(path) {
                    return Err(format!(
                        "touched working-tree prompt path is non-canonical: {path}"
                    ));
                }
                wt_candidate_prompts.insert(path.clone());
            }
        }

        let mut wt_native_prompts: HashSet<String> = HashSet::new();
        let mut absent_sparse_prompts: BTreeMap<String, Vec<String>> = BTreeMap::new();

        for prompt_path in &wt_candidate_prompts {
            // Try the safe on-disk reader FIRST so materialized skip-worktree prompts are never
            // masked by stale index entries; fall back to indexed blobs ONLY when absent on disk.
            let bytes = match read_regular_bytes(root, prompt_path, DEFAULT_MAX_FILE_BYTES, false) {
                ReadStatus::Ok(bytes) => bytes,
                ReadStatus::Missing => {
                    if let Some(oid) = wt_sparse_prompt_blobs.get(prompt_path) {
                        absent_sparse_prompts
                            .entry(oid.clone())
                            .or_default()
                            .push(prompt_path.clone());
                    }
                    continue;
                }
                ReadStatus::Symlink | ReadStatus::NonFile => continue,
                ReadStatus::TooLarge => {
                    return Err(format!(
                        "working-tree prompt {prompt_path} exceeds safe {DEFAULT_MAX_FILE_BYTES}-byte read limit"
                    ));
                }
                ReadStatus::IoError(err) => {
                    return Err(format!(
                        "failed to read working-tree prompt {prompt_path}: {err}"
                    ));
                }
            };
            let wt_text = std::str::from_utf8(&bytes)
                .map_err(|_| format!("working-tree prompt {prompt_path} is not valid UTF-8"))?;
            if !is_native_only_prompt(wt_text) {
                continue;
            }
            wt_native_prompts.insert(prompt_path.clone());
            // Source C: evaluate opening `Own` claims immediately against touched files.
            for claim in prompt_claims(prompt_path, wt_text) {
                if existing_set.contains(claim.as_str()) {
                    owners_by_file
                        .entry(claim)
                        .or_default()
                        .insert(prompt_path.clone());
                }
            }
            // Source D: evaluate YAML frontmatter `owns:` patterns immediately against touched files.
            for entry in parse_prompt_frontmatter(wt_text).owns {
                let pattern =
                    OwnsPattern::parse(&entry.path).map_err(|e| format!("{prompt_path}: {e}"))?;
                for path in &existing_touched {
                    if pattern.matches(path) {
                        owners_by_file
                            .entry(path.clone())
                            .or_default()
                            .insert(prompt_path.clone());
                    }
                }
            }
        }

        // Inspect genuinely absent sparse-checkout prompts from their indexed blobs offline.
        if !absent_sparse_prompts.is_empty() {
            let sparse_oids: Vec<String> = absent_sparse_prompts.keys().cloned().collect();
            visit_git_blobs_batch(
                root,
                &sparse_oids,
                DEFAULT_MAX_FILE_BYTES,
                |oid, total_size, bytes| {
                    let paths = &absent_sparse_prompts[oid];
                    if total_size > DEFAULT_MAX_FILE_BYTES as u64 {
                        return Err(format!(
                            "sparse working-tree prompt {} exceeds safe {DEFAULT_MAX_FILE_BYTES}-byte read limit ({total_size} bytes)",
                            paths[0]
                        ));
                    }
                    let wt_text = std::str::from_utf8(bytes).map_err(|_| {
                        format!("sparse working-tree prompt {} is not valid UTF-8", paths[0])
                    })?;
                    if !is_native_only_prompt(wt_text) {
                        return Ok(());
                    }
                    let raw_owns = parse_prompt_frontmatter(wt_text).owns;
                    let mut matched_by_owns: BTreeSet<&str> = BTreeSet::new();
                    for entry in &raw_owns {
                        let pattern = OwnsPattern::parse(&entry.path)
                            .map_err(|e| format!("{}: {e}", paths[0]))?;
                        for path in &existing_touched {
                            if pattern.matches(path) {
                                matched_by_owns.insert(path.as_str());
                            }
                        }
                    }
                    for prompt_path in paths {
                        wt_native_prompts.insert(prompt_path.clone());
                        for claim in prompt_claims(prompt_path, wt_text) {
                            if existing_set.contains(claim.as_str()) {
                                owners_by_file
                                    .entry(claim)
                                    .or_default()
                                    .insert(prompt_path.clone());
                            }
                        }
                        for path in &matched_by_owns {
                            owners_by_file
                                .entry((*path).to_string())
                                .or_default()
                                .insert(prompt_path.clone());
                        }
                    }
                    Ok(())
                },
            )?;
        }

        if !wt_native_prompts.is_empty() {
            // Source B: working-tree `Prompt:` headers (uses the exact same `header_entries_for_path`
            // helper as merge-base discovery and `pdd lint`). Try on-disk content FIRST so materialized
            // skip-worktree files are respected, falling back to indexed blobs only when absent.
            let mut absent_sparse_files: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for path in &existing_touched {
                match read_regular_bytes(root, path, HEAD_LIMIT + 1, true) {
                    ReadStatus::Ok(bytes) => {
                        for entry in header_entries_for_path(path, &bytes) {
                            let prompt = entry.prompt();
                            if wt_native_prompts.contains(prompt) {
                                owners_by_file
                                    .entry(path.clone())
                                    .or_default()
                                    .insert(prompt.to_string());
                            }
                        }
                    }
                    ReadStatus::Missing => {
                        if let Some(oid) = wt_sparse_file_blobs.get(path) {
                            absent_sparse_files
                                .entry(oid.clone())
                                .or_default()
                                .push(path.clone());
                        }
                    }
                    ReadStatus::Symlink | ReadStatus::NonFile | ReadStatus::TooLarge => {}
                    ReadStatus::IoError(err) => {
                        return Err(format!("failed to read working-tree file {path}: {err}"));
                    }
                }
            }
            if !absent_sparse_files.is_empty() {
                let sparse_file_oids: Vec<String> = absent_sparse_files.keys().cloned().collect();
                visit_git_blobs_batch(
                    root,
                    &sparse_file_oids,
                    HEAD_LIMIT + 1,
                    |oid, _size, bytes| {
                        for path in &absent_sparse_files[oid] {
                            for entry in header_entries_for_path(path, bytes) {
                                let prompt = entry.prompt();
                                if wt_native_prompts.contains(prompt) {
                                    owners_by_file
                                        .entry(path.clone())
                                        .or_default()
                                        .insert(prompt.to_string());
                                }
                            }
                        }
                        Ok(())
                    },
                )?;
            }
        }
    }

    // --- Snapshot 2: merge base (all touched under `trust_base`; deleted touched under `--trust-worktree`) ---
    let base_scope: &[String] = if trust_base {
        &non_prompt_touched
    } else {
        &deleted_touched
    };
    if !base_scope.is_empty() {
        let base_scope_set: HashSet<&str> = base_scope.iter().map(String::as_str).collect();
        let (base_prompt_blobs, base_file_blobs) =
            list_base_prompt_and_scope_blobs(root, base_sha, &base_scope_set, ignore_paths)?;
        let mut prompt_oid_to_paths: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (prompt_path, oid) in base_prompt_blobs {
            prompt_oid_to_paths
                .entry(oid)
                .or_default()
                .push(prompt_path);
        }
        let prompt_oids: Vec<String> = prompt_oid_to_paths.keys().cloned().collect();

        let mut base_native_prompts: HashSet<String> = HashSet::new();

        // Stream unique merge-base prompts in bounded offline batches, evaluating `Own` claims and
        // `owns:` patterns immediately against `base_scope` without retaining repo-wide matchers.
        visit_git_blobs_batch(
            root,
            &prompt_oids,
            DEFAULT_MAX_FILE_BYTES,
            |oid, total_size, bytes| {
                let paths = &prompt_oid_to_paths[oid];
                if total_size > DEFAULT_MAX_FILE_BYTES as u64 {
                    return Err(format!(
                        "merge-base prompt {} exceeds safe {DEFAULT_MAX_FILE_BYTES}-byte read limit ({total_size} bytes)",
                        paths[0]
                    ));
                }
                let full_text = std::str::from_utf8(bytes)
                    .map_err(|_| format!("merge-base prompt {} is not valid UTF-8", paths[0]))?;
                if !is_native_only_prompt(full_text) {
                    return Ok(());
                }
                let raw_owns = parse_prompt_frontmatter(full_text).owns;
                let mut matched_by_owns: BTreeSet<&str> = BTreeSet::new();
                for entry in &raw_owns {
                    let pattern = OwnsPattern::parse(&entry.path)
                        .map_err(|e| format!("merge-base {}: {e}", paths[0]))?;
                    for path in base_scope {
                        if pattern.matches(path) {
                            matched_by_owns.insert(path.as_str());
                        }
                    }
                }
                for prompt_path in paths {
                    base_native_prompts.insert(prompt_path.clone());
                    // Source C: merge-base opening `Own` claims matched immediately against `base_scope`.
                    for claim in prompt_claims(prompt_path, full_text) {
                        if base_scope_set.contains(claim.as_str()) {
                            owners_by_file
                                .entry(claim)
                                .or_default()
                                .insert(prompt_path.clone());
                        }
                    }
                    // Source D: merge-base YAML frontmatter `owns:` patterns matched against `base_scope`.
                    for path in &matched_by_owns {
                        owners_by_file
                            .entry((*path).to_string())
                            .or_default()
                            .insert(prompt_path.clone());
                    }
                }
                Ok(())
            },
        )?;

        if !base_native_prompts.is_empty() {
            // Source B: merge-base `Prompt:` headers streamed in bounded offline batches.
            let mut file_oid_to_paths: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for (path, oid) in base_file_blobs {
                file_oid_to_paths.entry(oid).or_default().push(path);
            }
            let file_oids: Vec<String> = file_oid_to_paths.keys().cloned().collect();
            visit_git_blobs_batch(root, &file_oids, HEAD_LIMIT + 1, |oid, _size, bytes| {
                for path in &file_oid_to_paths[oid] {
                    for entry in header_entries_for_path(path, bytes) {
                        let prompt = entry.prompt();
                        if base_native_prompts.contains(prompt) {
                            owners_by_file
                                .entry(path.clone())
                                .or_default()
                                .insert(prompt.to_string());
                        }
                    }
                }
                Ok(())
            })?;
        }
    }

    Ok(owners_by_file
        .into_iter()
        .map(|(path, prompts)| (path, prompts.into_iter().collect()))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinguishes_tracked_and_untracked_venvs_once_each() {
        let repo = tempfile::tempdir().unwrap();
        let root = repo.path();
        assert!(git_exec(root, &["init", "-q"]).ok());
        let tracked = ".venv/bin/pytest";
        let untracked = "services/api/venv/bin/python";
        for path in [tracked, untracked] {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();
        }
        assert!(git_exec(root, &["add", "--force", "--", tracked]).ok());
        assert!(git_exec(
            root,
            &[
                "-c",
                "user.name=Tester",
                "-c",
                "user.email=test@example.com",
                "commit",
                "-qm",
                "Add tracked virtualenv",
            ],
        )
        .ok());

        let errors = shadow_binary_errors(root, &[untracked.to_owned()], "HEAD");
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors[0].contains("[diff-shadow-bin] Git-tracked shadow binary"));
        assert!(errors[0].contains("git rm -r --cached .venv/"));
        assert!(errors[1].contains("[diff-shadow-bin] Untracked shadow binary"));
        assert!(errors[1].contains("under services/api/venv/bin/"));
        assert!(errors[1].contains("Add \"venv/\" to .gitignore"));
    }

    #[test]
    fn strict_trust_compares_lint_settings_with_or_without_ignored_overrides() {
        let base = Some(r#"{"lint":{"deny":["broken-relative-link"]},"verify":{"test":"true"}}"#);
        let verify_edit =
            Some(r#"{"verify":{"test":"false"}, "lint": {"deny": ["broken-relative-link"]}}"#);
        assert!(untrusted_lint_config_reason(base, verify_edit, &[]).is_none());

        let removed = Some(r#"{"verify":{"test":"true"}}"#);
        assert!(untrusted_lint_config_reason(base, removed, &[])
            .unwrap()
            .contains("[lint-config-untrusted]"));

        let overrides = ["lint.disable:broken-relative-link".to_string()];
        let changed = Some(r#"{"lint":{"disable":["broken-relative-link"]}}"#);
        assert!(untrusted_lint_config_reason(base, changed, &overrides)
            .unwrap()
            .contains(&overrides[0]));
    }

    #[test]
    fn collect_native_only_boundaries_fails_closed_on_oversized_working_tree_prompt() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::write(root.join("src/app.sh"), "echo v1\n").unwrap();
        fs::write(
            root.join("prompts/huge.prompt.md"),
            "# Huge\n\nSmall at base.\n",
        )
        .unwrap();
        assert!(git_exec(root, &["add", "."]).ok());
        assert!(git_exec(root, &["commit", "-qm", "init"]).ok());
        let base_sha = git_exec(root, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        let oversized = "x".repeat(DEFAULT_MAX_FILE_BYTES + 64);
        fs::write(root.join("prompts/huge.prompt.md"), oversized).unwrap();
        fs::write(root.join("src/app.sh"), "echo v2\n").unwrap();

        let touched = vec!["src/app.sh".to_string()];
        let deleted = HashSet::new();
        let err = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .expect_err("oversized working-tree prompt must fail closed");
        assert!(err.contains("exceeds safe"), "unexpected error: {err}");
    }

    #[test]
    fn collect_native_only_boundaries_fails_closed_on_invalid_utf8_working_tree_prompt() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::write(root.join("src/app.sh"), "echo v1\n").unwrap();
        fs::write(
            root.join("prompts/bad.prompt.md"),
            "# Bad\n\nValid at base.\n",
        )
        .unwrap();
        assert!(git_exec(root, &["add", "."]).ok());
        assert!(git_exec(root, &["commit", "-qm", "init"]).ok());
        let base_sha = git_exec(root, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        // Valid native-only frontmatter followed by invalid UTF-8 byte must fail closed.
        let mut raw = b"---\nkind: native-only\n---\n# Bad\n".to_vec();
        raw.push(0xff);
        fs::write(root.join("prompts/bad.prompt.md"), raw).unwrap();
        fs::write(root.join("src/app.sh"), "echo v2\n").unwrap();

        let touched = vec!["src/app.sh".to_string()];
        let deleted = HashSet::new();
        let err = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .expect_err("invalid UTF-8 working-tree prompt must fail closed");
        assert!(err.contains("not valid UTF-8"), "unexpected error: {err}");
    }

    #[test]
    fn collect_native_only_boundaries_stays_offline_on_partial_clone_missing_blob() {
        let dir = tempfile::tempdir().unwrap();
        let origin = dir.path().join("origin.git");
        let seed = dir.path().join("seed");
        let partial = dir.path().join("partial");
        fs::create_dir_all(&origin).unwrap();
        fs::create_dir_all(&seed).unwrap();

        assert!(git_exec(&origin, &["init", "-q", "--bare", "-b", "main"]).ok());
        assert!(git_exec(&origin, &["config", "uploadpack.allowFilter", "true"]).ok());
        assert!(git_exec(&seed, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(&seed, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(&seed, &["config", "user.email", "test@example.com"]).ok());
        fs::create_dir_all(seed.join("prompts")).unwrap();
        fs::create_dir_all(seed.join("src")).unwrap();
        fs::write(
            seed.join("prompts/native.prompt.md"),
            "---\nkind: native-only\n---\n# Native\n\nOwns src/app.sh.\n",
        )
        .unwrap();
        fs::write(
            seed.join("src/app.sh"),
            "# Prompt: prompts/native.prompt.md\necho v1\n",
        )
        .unwrap();
        assert!(git_exec(&seed, &["add", "."]).ok());
        assert!(git_exec(&seed, &["commit", "-qm", "init"]).ok());
        assert!(git_exec(&seed, &["push", "-q", origin.to_str().unwrap(), "main"]).ok());

        let origin_url = format!("file://{}", origin.display());
        let clone_out = std::process::Command::new("git")
            .args([
                "clone",
                "-q",
                "--filter=blob:none",
                "--no-checkout",
                &origin_url,
                partial.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            clone_out.status.success(),
            "partial clone failed: {}",
            String::from_utf8_lossy(&clone_out.stderr)
        );
        let base_sha = git_exec(&partial, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        let list_missing = || -> BTreeSet<String> {
            let out = std::process::Command::new("git")
                .args(["rev-list", "--objects", "--missing=print", "HEAD"])
                .env("GIT_NO_LAZY_FETCH", "1")
                .current_dir(&partial)
                .output()
                .unwrap();
            assert!(out.status.success());
            String::from_utf8_lossy(&out.stdout)
                .lines()
                .filter(|l| l.starts_with('?'))
                .map(str::to_string)
                .collect()
        };
        let missing_before = list_missing();
        assert!(
            !missing_before.is_empty(),
            "partial clone must start with missing promisor blobs"
        );

        // Deleted touched file forces merge-base snapshot against the unfetched promisor blob.
        let touched = vec!["src/app.sh".to_string()];
        let mut deleted = HashSet::new();
        deleted.insert("src/app.sh");
        let err = collect_native_only_boundaries(
            &partial,
            &base_sha,
            true,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .expect_err("missing promisor blob must fail closed offline");
        assert!(
            err.contains("git cat-file --batch") || err.contains("lazy"),
            "unexpected error: {err}"
        );

        // Exact missing-object set must be completely unchanged (zero lazy fetches occurred).
        let missing_after = list_missing();
        assert_eq!(
            missing_after, missing_before,
            "partial clone must not fetch any missing objects during discovery"
        );

        // Verify `offline_git_command` unconditionally denies transports via GIT_ALLOW_PROTOCOL="".
        let transport_probe = offline_git_command(&partial)
            .args(["-c", "protocol.file.allow=always", "ls-remote", &origin_url])
            .output()
            .unwrap();
        assert!(
            !transport_probe.status.success(),
            "offline_git_command must deny transports even if protocol.file.allow=always is configured"
        );
        let probe_err = String::from_utf8_lossy(&transport_probe.stderr);
        assert!(
            probe_err.contains("not allowed"),
            "expected protocol denial error, got: {probe_err}"
        );
    }

    #[test]
    fn collect_native_only_boundaries_fails_closed_on_non_utf8_merge_base_prompt_path() {
        use std::io::Write;
        use std::process::{Command, Stdio};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());

        // Write blobs into git object store (never creating a non-UTF-8 path on host FS).
        let hash_blob = |content: &[u8]| -> String {
            let mut child = Command::new("git")
                .args(["hash-object", "-w", "--stdin"])
                .current_dir(root)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(content).unwrap();
            let out = child.wait_with_output().unwrap();
            assert!(out.status.success());
            String::from_utf8(out.stdout).unwrap().trim().to_string()
        };
        let prompt_oid = hash_blob(b"---\nkind: native-only\nowns:\n  - app.sh\n---\n# Native\n");
        let app_oid = hash_blob(b"echo v1\n");

        let mut tree_input = Vec::new();
        tree_input.extend_from_slice(format!("100644 blob {prompt_oid}\tbad_").as_bytes());
        tree_input.push(0xff);
        tree_input.extend_from_slice(b".prompt.md\0");
        tree_input.extend_from_slice(format!("100644 blob {app_oid}\tapp.sh\0").as_bytes());

        let mut mktree = Command::new("git")
            .args(["mktree", "-z"])
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        mktree.stdin.take().unwrap().write_all(&tree_input).unwrap();
        let tree_out = mktree.wait_with_output().unwrap();
        assert!(tree_out.status.success());
        let tree_oid = String::from_utf8(tree_out.stdout)
            .unwrap()
            .trim()
            .to_string();

        let commit_out = git_exec(root, &["commit-tree", &tree_oid, "-m", "non-utf8 prompt"]);
        assert!(commit_out.ok());
        let base_sha = commit_out.stdout_utf8().trim().to_string();

        let touched = vec!["app.sh".to_string()];
        let mut deleted = HashSet::new();
        deleted.insert("app.sh");
        let err = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .expect_err("non-UTF-8 merge-base .prompt.md path must fail closed");
        assert!(err.contains("non-UTF-8"), "unexpected error: {err}");
    }

    #[test]
    fn collect_native_only_boundaries_deduplicates_overlapping_owns_patterns() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::create_dir_all(root.join("native/a/b/c")).unwrap();
        fs::write(
            root.join("prompts/overlap.prompt.md"),
            "---\nkind: native-only\nowns:\n  - native\n  - native/a\n  - native/a/b\n  - native/**\n  - native/a/b/c/mod.sh\n---\n# Overlap\n",
        )
        .unwrap();
        fs::write(root.join("native/a/b/c/mod.sh"), "echo v1\n").unwrap();
        assert!(git_exec(root, &["add", "."]).ok());
        assert!(git_exec(root, &["commit", "-qm", "init"]).ok());
        let base_sha = git_exec(root, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        fs::write(root.join("native/a/b/c/mod.sh"), "echo v2\n").unwrap();
        let touched = vec!["native/a/b/c/mod.sh".to_string()];
        let deleted = HashSet::new();
        let res = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .unwrap();
        assert_eq!(
            res,
            vec![(
                "native/a/b/c/mod.sh".to_string(),
                vec!["prompts/overlap.prompt.md".to_string()]
            )]
        );
    }

    #[test]
    fn collect_native_only_boundaries_fails_closed_on_non_utf8_working_tree_prompt_path() {
        use std::io::Write;
        use std::process::{Command, Stdio};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());
        fs::write(root.join("app.sh"), "echo v1\n").unwrap();
        assert!(git_exec(root, &["add", "app.sh"]).ok());
        assert!(git_exec(root, &["commit", "-qm", "init"]).ok());
        let base_sha = git_exec(root, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        // Stage a non-UTF-8 .prompt.md path purely in the git index (portable across all OSes).
        let mut ho = Command::new("git")
            .args(["hash-object", "-w", "--stdin"])
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        ho.stdin
            .take()
            .unwrap()
            .write_all(b"---\nkind: native-only\nowns:\n  - app.sh\n---\n# Native\n")
            .unwrap();
        let ho_out = ho.wait_with_output().unwrap();
        assert!(ho_out.status.success());
        let oid = String::from_utf8(ho_out.stdout).unwrap().trim().to_string();

        let mut idx_line = Vec::new();
        idx_line.extend_from_slice(format!("100644 {oid}\tbad_").as_bytes());
        idx_line.push(0xff);
        idx_line.extend_from_slice(b".prompt.md\0");
        let mut ui = Command::new("git")
            .args(["update-index", "-z", "--index-info"])
            .current_dir(root)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        ui.stdin.take().unwrap().write_all(&idx_line).unwrap();
        assert!(ui.wait().unwrap().success());

        fs::write(root.join("app.sh"), "echo v2\n").unwrap();
        let touched = vec!["app.sh".to_string()];
        let deleted = HashSet::new();
        let err = collect_native_only_boundaries(
            root,
            &base_sha,
            false,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .expect_err("non-UTF-8 working-tree .prompt.md index path must fail closed");
        assert!(err.contains("non-UTF-8"), "unexpected error: {err}");
    }

    #[test]
    fn collect_native_only_boundaries_inspects_sparse_checkout_excluded_prompt() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("src/driver.sh"), "echo v1\n").unwrap();
        assert!(git_exec(root, &["add", "."]).ok());
        assert!(git_exec(root, &["commit", "-qm", "init"]).ok());
        let base_sha = git_exec(root, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        // Branch introduces a native-only prompt with YAML owns: and excludes it via skip-worktree
        // (sparse checkout), while modifying the owned file inside the sparse checkout.
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::write(
            root.join("prompts/sparse_native.prompt.md"),
            "---\nkind: native-only\nowns:\n  - src/driver.sh\n---\n# Sparse Native\n",
        )
        .unwrap();
        fs::write(root.join("src/driver.sh"), "echo v2\n").unwrap();
        assert!(git_exec(root, &["add", "."]).ok());
        assert!(git_exec(root, &["commit", "-qm", "add sparse native prompt"]).ok());
        assert!(git_exec(
            root,
            &[
                "update-index",
                "--skip-worktree",
                "prompts/sparse_native.prompt.md"
            ],
        )
        .ok());
        fs::remove_file(root.join("prompts/sparse_native.prompt.md")).unwrap();

        // Also add a sparse-excluded implementation file whose ownership is established ONLY via
        // a newly added `Prompt:` header pointing to the sparse native-only prompt.
        fs::write(
            root.join("src/sparse_header.sh"),
            "# Prompt: prompts/sparse_native.prompt.md\necho header\n",
        )
        .unwrap();
        assert!(git_exec(root, &["add", "src/sparse_header.sh"]).ok());
        assert!(git_exec(root, &["commit", "-qm", "add sparse header impl"]).ok());
        assert!(git_exec(
            root,
            &["update-index", "--skip-worktree", "src/sparse_header.sh"],
        )
        .ok());
        fs::remove_file(root.join("src/sparse_header.sh")).unwrap();

        // Include the touched sparse prompt itself in `touched` (matching real `git diff base..HEAD`).
        let touched = vec![
            "prompts/sparse_native.prompt.md".to_string(),
            "src/driver.sh".to_string(),
            "src/sparse_header.sh".to_string(),
        ];
        let deleted = HashSet::new();
        let res = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .unwrap();
        assert_eq!(
            res,
            vec![
                (
                    "src/driver.sh".to_string(),
                    vec!["prompts/sparse_native.prompt.md".to_string()]
                ),
                (
                    "src/sparse_header.sh".to_string(),
                    vec!["prompts/sparse_native.prompt.md".to_string()]
                ),
            ]
        );

        // Materialized skip-worktree files on disk (ordinary in index, native-only / header added
        // on disk) MUST use the on-disk content rather than stale indexed blobs.
        fs::write(
            root.join("prompts/mat.prompt.md"),
            "# Materialized\n\nOrdinary in index.\n",
        )
        .unwrap();
        fs::write(root.join("src/mat_impl.sh"), "echo plain\n").unwrap();
        assert!(git_exec(root, &["add", "prompts/mat.prompt.md", "src/mat_impl.sh"]).ok());
        assert!(git_exec(root, &["commit", "-qm", "add ordinary mat files"]).ok());
        assert!(git_exec(
            root,
            &[
                "update-index",
                "--skip-worktree",
                "prompts/mat.prompt.md",
                "src/mat_impl.sh",
            ],
        )
        .ok());
        // Edit both materialized skip-worktree files on disk without removing them.
        fs::write(
            root.join("prompts/mat.prompt.md"),
            "---\nkind: native-only\nowns:\n  - src/driver.sh\n---\n# Materialized Native\n",
        )
        .unwrap();
        fs::write(
            root.join("src/mat_impl.sh"),
            "# Prompt: prompts/mat.prompt.md\necho native\n",
        )
        .unwrap();
        let mat_touched = vec!["src/driver.sh".to_string(), "src/mat_impl.sh".to_string()];
        let mat_res = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &mat_touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .unwrap();
        assert_eq!(
            mat_res,
            vec![
                (
                    "src/driver.sh".to_string(),
                    vec![
                        "prompts/mat.prompt.md".to_string(),
                        "prompts/sparse_native.prompt.md".to_string(),
                    ]
                ),
                (
                    "src/mat_impl.sh".to_string(),
                    vec!["prompts/mat.prompt.md".to_string()]
                ),
            ]
        );
    }

    #[test]
    fn collect_native_only_boundaries_skips_fixtures_examples_and_pdd_without_leakage() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());

        // Real production code files and real native-only prompt (including a prompt literally
        // named `prompts/fixtures.prompt.md` whose filename — not directory — is `fixtures`).
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::write(root.join("src/plain.sh"), "echo plain v1\n").unwrap();
        fs::write(root.join("src/worker.mjs"), "export const v = 1;\n").unwrap();
        fs::write(
            root.join("src/real_native.sh"),
            "# Prompt: prompts/fixtures.prompt.md\necho native v1\n",
        )
        .unwrap();
        fs::write(
            root.join("prompts/fixtures.prompt.md"),
            "---\nkind: native-only\nreason: Real host adapter whose filename happens to be fixtures.\n---\n\n# Real adapter\n",
        )
        .unwrap();

        // Negative fixture 1: non-UTF-8 prompt under fixtures/ (mirrors prompt-runtime).
        fs::create_dir_all(root.join("tests/parity/cases/ws12/fixtures/lint-scenario-unreadable"))
            .unwrap();
        fs::write(
            root.join("tests/parity/cases/ws12/fixtures/lint-scenario-unreadable/helper.prompt.md"),
            [0xffu8, 0xfe, b'#', b' ', b'H', b'\n'],
        )
        .unwrap();

        // Negative fixture 2: invalid owns: pattern under test/fixtures/.
        fs::create_dir_all(root.join("test/fixtures/bad/prompts")).unwrap();
        fs::write(
            root.join("test/fixtures/bad/prompts/bad.prompt.md"),
            "---\nkind: native-only\nowns:\n  - ../escape.sh\n---\n# Invalid owns fixture\n",
        )
        .unwrap();

        // Negative fixture 3: native-only fixture prompt claiming root `src/worker.mjs` (mirrors pdd).
        fs::create_dir_all(root.join("test/fixtures/evidence/native-ports/prompts")).unwrap();
        fs::write(
            root.join("test/fixtures/evidence/native-ports/prompts/worker.prompt.md"),
            "---\nkind: native-only\nreason: Fixture adapter\nowns:\n  - src/worker.mjs\n---\n\n# Worker\n\nThin native-only adapter implemented in `src/worker.mjs`.\n",
        )
        .unwrap();

        // Negative fixture 4: examples/, testdata/, __fixtures__/, and .pdd/ non-project prompts.
        fs::create_dir_all(root.join("examples/demo/prompts")).unwrap();
        fs::write(
            root.join("examples/demo/prompts/host.prompt.md"),
            "---\nkind: native-only\nowns:\n  - src/worker.mjs\n---\n# Example\n",
        )
        .unwrap();
        fs::create_dir_all(root.join("testdata/bad")).unwrap();
        fs::write(root.join("testdata/bad/bad.prompt.md"), [0xffu8, 0x00]).unwrap();
        fs::create_dir_all(root.join(".pdd/cache")).unwrap();
        fs::write(root.join(".pdd/cache/bad.prompt.md"), [0xffu8, 0xfe]).unwrap();

        assert!(git_exec(root, &["add", "."]).ok());
        assert!(git_exec(root, &["commit", "-qm", "init"]).ok());
        let base_sha = git_exec(root, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        // Also touch an untracked invalid fixture prompt on the branch.
        fs::create_dir_all(root.join("__fixtures__/extra")).unwrap();
        fs::write(
            root.join("__fixtures__/extra/bad.prompt.md"),
            [0xffu8, 0xfe],
        )
        .unwrap();
        fs::write(root.join("src/plain.sh"), "echo plain v2\n").unwrap();
        fs::write(root.join("src/worker.mjs"), "export const v = 2;\n").unwrap();
        fs::write(
            root.join("src/real_native.sh"),
            "# Prompt: prompts/fixtures.prompt.md\necho native v2\n",
        )
        .unwrap();

        let touched = vec![
            "__fixtures__/extra/bad.prompt.md".to_string(),
            "src/plain.sh".to_string(),
            "src/real_native.sh".to_string(),
            "src/worker.mjs".to_string(),
        ];
        let deleted = HashSet::new();
        let res = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &touched,
            &deleted,
            &[],
            |p, _| p.ends_with(".prompt.md"),
        )
        .expect("fixture/example/.pdd prompts must never cause discovery errors");
        assert_eq!(
            res,
            vec![(
                "src/real_native.sh".to_string(),
                vec!["prompts/fixtures.prompt.md".to_string()]
            )],
            "fixture prompts must not leak onto src/worker.mjs while real prompts/fixtures.prompt.md remains enforced"
        );
    }

    #[test]
    fn collect_native_only_boundaries_respects_ignore_paths_for_custom_directories() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(git_exec(root, &["init", "-q", "-b", "main"]).ok());
        assert!(git_exec(root, &["config", "user.name", "Test"]).ok());
        assert!(git_exec(root, &["config", "user.email", "test@example.com"]).ok());

        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("custom_samples/sub")).unwrap();
        fs::write(root.join("src/app.sh"), "echo v1\n").unwrap();
        fs::write(
            root.join("custom_samples/sub/unreadable.prompt.md"),
            [0xffu8, 0xfe],
        )
        .unwrap();
        fs::write(
            root.join("custom_samples/sub/leak.prompt.md"),
            "---\nkind: native-only\nowns:\n  - src/app.sh\n---\n# Leak\n",
        )
        .unwrap();
        assert!(git_exec(root, &["add", "."]).ok());
        assert!(git_exec(root, &["commit", "-qm", "init"]).ok());
        let base_sha = git_exec(root, &["rev-parse", "HEAD"])
            .stdout_utf8()
            .trim()
            .to_string();

        fs::write(root.join("src/app.sh"), "echo v2\n").unwrap();
        let touched = vec!["src/app.sh".to_string()];
        let deleted = HashSet::new();
        let ignore_paths = vec![compile_glob_matcher("custom_samples/**").unwrap()];
        let res = collect_native_only_boundaries(
            root,
            &base_sha,
            true,
            &touched,
            &deleted,
            &ignore_paths,
            |p, _| p.ends_with(".prompt.md"),
        )
        .expect("lint.ignore_paths-matched prompts must be skipped in both snapshots");
        assert!(res.is_empty(), "expected no leaked boundaries, got {res:?}");
    }
}

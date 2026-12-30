// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::cache::{directory, hash, lock, read, save};
use pdd_core::code_jit::{
    jit_artifact_dir, jit_context_digest_from, jit_is_secret_path, jit_is_story_or_scenario_path,
    jit_is_top_level_output_dir, jit_is_workspace_input, jit_safe_path,
    jit_workspace_context_digest, Binding, Origin, Snapshot, Unit, Workspace,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

static TX_SEQ: AtomicU64 = AtomicU64::new(0);
use tempfile::NamedTempFile;

/// Generate a globally unique transaction identifier using nanosecond timestamp, PID,
/// process-local sequence counter, and 128 bits of OS CSPRNG entropy so PID reuse across
/// restarts can NEVER collide with or overwrite earlier retained developer edits (P0-1).
fn unique_tx_id() -> String {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = TX_SEQ.fetch_add(1, Ordering::Relaxed);
    let mut rand_bytes = [0u8; 16];
    let mut filled = false;
    #[cfg(unix)]
    {
        use std::io::Read;
        if let Ok(mut f) = fs::File::open("/dev/urandom") {
            if f.read_exact(&mut rand_bytes).is_ok() {
                filled = true;
            }
        }
    }
    if !filled {
        use std::collections::hash_map::RandomState;
        use std::hash::{BuildHasher, Hasher};
        let mut h1 = RandomState::new().build_hasher();
        h1.write_u128(nanos);
        h1.write_u64(seq);
        let a = h1.finish().to_le_bytes();
        let mut h2 = RandomState::new().build_hasher();
        h2.write_u32(std::process::id());
        h2.write_u64(seq.wrapping_add(1));
        let b = h2.finish().to_le_bytes();
        rand_bytes[..8].copy_from_slice(&a);
        rand_bytes[8..].copy_from_slice(&b);
    }
    let rand_hex: String = rand_bytes.iter().map(|b| format!("{b:02x}")).collect();
    format!("tx-{nanos}-{}-{seq}-{rand_hex}", std::process::id())
}

/// Compute the complete live toolchain identity bound to a candidate's project languages and
/// target binding (pure metadata + script hash, zero subprocesses) (P1-3).
pub(super) fn compute_candidate_toolchain_id(
    root: &Path,
    owner: &str,
    owned: &[String],
    binding: &Binding,
) -> io::Result<String> {
    let langs = super::language::detect_project_languages(root, Some(owner), owned)?;
    Ok(super::language::verification_toolchain_fingerprint(
        root,
        &langs,
        Some(binding),
        None,
    ))
}

pub type Files = BTreeMap<String, String>;

pub(super) fn artifact_dir(part: &str) -> bool {
    jit_artifact_dir(part)
}

pub(super) fn safe(path: &str) -> bool {
    jit_safe_path(path)
}

pub(super) fn is_secret_path(path: &str) -> bool {
    jit_is_secret_path(path)
}

pub(super) fn is_story_or_scenario_path(path: &str) -> bool {
    jit_is_story_or_scenario_path(path)
}

pub(super) fn is_workspace_input(path: &str) -> bool {
    jit_is_workspace_input(path)
}

/// Remove newly emitted build artifacts (e.g. TypeScript `dist/index.js`, `out/main.js`, or
/// generated lockfiles) from a post-build workspace snapshot ONLY when they did NOT exist before
/// the build AND live inside a top-level output directory (`dist/`, `build/`, `.build/`, `out/`,
/// `bin/`) that contained ZERO pre-existing tracked files before build (matching the sandbox's
/// empty-output-dir writable invariant) (P1-6).
/// Any modification/deletion of pre-existing files (including pre-existing `bin/launcher.py`,
/// `src/bin/tool.rs`, `tools/build/helper.py`) or any new file outside empty top-level output
/// directories is strictly preserved and caught as drift!
pub(super) fn filter_fresh_build_outputs(after: &mut Files, before: &Files) {
    let mut non_empty_output_dirs = std::collections::BTreeSet::new();
    for path in before.keys() {
        if jit_is_top_level_output_dir(path) {
            if let Some(top) = path.split('/').next() {
                non_empty_output_dirs.insert(top);
            }
        }
    }
    after.retain(|path, _| {
        if before.contains_key(path) {
            return true;
        }
        if matches!(
            path.as_str(),
            "Cargo.lock" | "package-lock.json" | "pnpm-lock.yaml" | "yarn.lock" | "uv.lock"
        ) {
            return false;
        }
        if jit_is_top_level_output_dir(path) {
            let top = path.split('/').next().unwrap_or("");
            if !non_empty_output_dirs.contains(top) {
                return false;
            }
        }
        true
    });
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

/// Copy project context using the exact same tracked-file predicate as workspace
/// snapshotting so every file that enters `copy` is hashed in `snapshot_workspace_inputs`
/// or `snapshot_stories`, while unrelated docs/notes (e.g. `README.md`, `notes.txt`) and
/// secrets are never copied into `copy`.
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
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file()
                && (is_workspace_input(&rel_slash) || is_story_or_scenario_path(&rel_slash))
            {
                let dst = copy.join(&rel);
                if let Some(parent) = dst.parent() {
                    fs::create_dir_all(parent)?;
                }
                if let Err(e) = fs::copy(entry.path(), dst) {
                    if e.kind() != io::ErrorKind::NotFound {
                        return Err(e);
                    }
                }
            }
        }
    }
    // Copy discovered Stories/scenarios in non-standard locations (matching `snapshot_stories`).
    if let Ok(found) = pdd_core::discovery::discover_project(root, true) {
        for rel in found
            .stories()
            .iter()
            .map(|s| s.path())
            .chain(found.tests().iter().map(|t| t.path()))
        {
            if safe(rel) && !is_secret_path(rel) {
                copy_declared(root, copy, rel)?;
            }
        }
    }
    // Copy every declared unit path (owner, contracts, inputs, owned, pdd.json) even when it
    // lacks an extension or lives inside an excluded artifact directory (e.g. tools/build/version.py).
    for path in paths(unit) {
        copy_declared(root, copy, path)?;
    }
    Ok(())
}

pub(super) fn copy_declared(root: &Path, copy: &Path, path: &str) -> io::Result<()> {
    if !safe(path) || is_secret_path(path) {
        return Err(io::Error::other("unsafe target"));
    }
    if file_hash(copy, path)?.is_none() && file_hash(root, path)?.is_some() {
        let dst = copy.join(path);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::copy(root.join(path), dst)?;
    }
    Ok(())
}

/// Pre-generation snapshot of non-secret, non-ephemeral workspace files excluded from the
/// default `snapshot_workspace_inputs` predicate (such as data files under top-level `build/` /
/// `dist/` like `build/rates.json`, or doc/notes files like `README.md`), capped for safety (P1-5).
/// If a candidate newly declares any file absent from `initial_ws` after generation, its copied
/// bytes must match this pre-generation digest or generation fails closed with `conflict`.
pub(super) fn snapshot_artifact_build_inputs(root: &Path) -> io::Result<Files> {
    const MAX_FILES: usize = 512;
    const MAX_FILE_BYTES: u64 = 1024 * 1024;
    let mut files = Files::new();
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        if files.len() >= MAX_FILES {
            break;
        }
        let entries = match fs::read_dir(root.join(&dir)) {
            Ok(e) => e,
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
        };
        for entry in entries {
            if files.len() >= MAX_FILES {
                break;
            }
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash)
                || is_secret_path(&rel_slash)
                || pdd_core::code_jit::jit_is_ephemeral_file(&rel_slash)
            {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file()
                && !is_workspace_input(&rel_slash)
                && entry.metadata().is_ok_and(|m| m.len() <= MAX_FILE_BYTES)
            {
                if let Ok(bytes) = fs::read(entry.path()) {
                    files.insert(rel_slash, hash(bytes));
                }
            }
        }
    }
    Ok(files)
}

/// Absence is distinct from a dangling link, including at a missing file's parent.
pub(super) fn file_hash(root: &Path, path: &str) -> io::Result<Option<String>> {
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

/// Snapshot SHA-256 digests of all candidate-relevant workspace inputs (declared unit
/// paths plus every non-secret source, manifest, build config, lockfile, prompt,
/// contract, Story, and scenario file).
pub(super) fn snapshot_workspace_inputs(root: &Path, unit: &Unit) -> io::Result<Files> {
    let mut files = scoped(root, unit)?;
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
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
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file()
                && !files.contains_key(&rel_slash)
                && is_workspace_input(&rel_slash)
            {
                match fs::read(entry.path()) {
                    Ok(bytes) => {
                        files.insert(rel_slash, hash(bytes));
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    Ok(files)
}

/// Snapshot SHA-256 digests of all Story markdown definitions and scenario JSON files in `root`.
pub(super) fn snapshot_stories(root: &Path, _owner: &str) -> io::Result<Files> {
    let mut files = Files::new();
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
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
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file() && is_story_or_scenario_path(&rel_slash) {
                match fs::read(entry.path()) {
                    Ok(bytes) => {
                        files.insert(rel_slash, hash(bytes));
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    if let Ok(found) = pdd_core::discovery::discover_project(root, true) {
        for story in found.stories() {
            let rel = story.path();
            if safe(rel) && !is_secret_path(rel) && !files.contains_key(rel) {
                if let Some(digest) = file_hash(root, rel)? {
                    files.insert(rel.to_owned(), digest);
                }
            }
        }
        for case in found.tests() {
            let rel = case.path();
            if safe(rel) && !is_secret_path(rel) && !files.contains_key(rel) {
                if let Some(digest) = file_hash(root, rel)? {
                    files.insert(rel.to_owned(), digest);
                }
            }
        }
    }
    Ok(files)
}

/// Single-pass snapshot returning `(workspace_inputs, cache_workspace_inputs, story_hashes)`
/// in one directory walk + one project discovery call for low-latency warm hits.
pub(super) fn snapshot_workspace_state(
    root: &Path,
    unit: &Unit,
) -> io::Result<(Files, Files, Files)> {
    let mut ws_inputs = scoped(root, unit)?;
    let mut cache_ws_inputs = ws_inputs.clone();
    let mut stories = Files::new();
    let owner = unit.has_owner().then(|| unit.owner());
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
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
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file() {
                let want_ws = !ws_inputs.contains_key(&rel_slash) && is_workspace_input(&rel_slash);
                let want_story = is_story_or_scenario_path(&rel_slash);
                if !want_ws && !want_story {
                    continue;
                }
                match fs::read(entry.path()) {
                    Ok(bytes) => {
                        let digest = hash(&bytes);
                        if want_ws {
                            let skip_cache = owner.is_some_and(|o| {
                                !unit.owned().contains(&rel_slash)
                                    && super::language::has_owner_header_bytes(&bytes, o)
                            });
                            if !skip_cache {
                                cache_ws_inputs.insert(rel_slash.clone(), digest.clone());
                            }
                            ws_inputs.insert(rel_slash.clone(), digest.clone());
                        }
                        if want_story {
                            stories.insert(rel_slash, digest);
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    if let Ok(found) = pdd_core::discovery::discover_project(root, true) {
        for story in found.stories() {
            let rel = story.path();
            if safe(rel) && !is_secret_path(rel) && !stories.contains_key(rel) {
                if let Some(existing) = ws_inputs.get(rel) {
                    stories.insert(rel.to_owned(), existing.clone());
                } else if let Some(digest) = file_hash(root, rel)? {
                    stories.insert(rel.to_owned(), digest);
                }
            }
        }
        for case in found.tests() {
            let rel = case.path();
            if safe(rel) && !is_secret_path(rel) && !stories.contains_key(rel) {
                if let Some(existing) = ws_inputs.get(rel) {
                    stories.insert(rel.to_owned(), existing.clone());
                } else if let Some(digest) = file_hash(root, rel)? {
                    stories.insert(rel.to_owned(), digest);
                }
            }
        }
    }
    Ok((ws_inputs, cache_ws_inputs, stories))
}

/// Deterministic digest from pre-computed workspace inputs, Stories, and binding/verifier
/// toolchain identity (matches `pdd_core::code_jit::trust` byte-for-byte) (P1-8, P1-9).
pub(super) fn context_digest_from(
    ws_inputs: &Files,
    stories: &Files,
    root: &Path,
    binding: Option<&Binding>,
) -> io::Result<String> {
    jit_context_digest_from(ws_inputs, stories, root, binding)
}

/// Deterministic digest combining verified workspace inputs, Stories, and toolchain identity.
pub fn context_digest(root: &Path, unit: &Unit, binding: Option<&Binding>) -> io::Result<String> {
    jit_workspace_context_digest(root, unit, binding)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiffOp<'a> {
    Equal(&'a str),
    Delete(&'a str),
    Insert(&'a str),
}

fn split_lines_preserving_newline(text: &str) -> Vec<&str> {
    if text.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut start = 0usize;
    for (idx, b) in text.bytes().enumerate() {
        if b == b'\n' {
            out.push(&text[start..=idx]);
            start = idx + 1;
        }
    }
    if start < text.len() {
        out.push(&text[start..]);
    }
    out
}

fn format_hunk_range(start_zero: usize, count: usize) -> String {
    if count == 0 {
        format!("{start_zero},0")
    } else if count == 1 {
        format!("{}", start_zero + 1)
    } else {
        format!("{},{count}", start_zero + 1)
    }
}

/// Pure-Rust unified diff (`--- a/<path>` / `+++ b/<path>`) matching GNU `diff -u`
/// without requiring an external Unix `diff` executable (portable to Windows/macOS/Linux).
pub(super) fn diff(path: &str, before: &str, after: &str) -> io::Result<String> {
    if before == after {
        return Ok(String::new());
    }
    let a = split_lines_preserving_newline(before);
    let b = split_lines_preserving_newline(after);

    let mut prefix = 0usize;
    while prefix < a.len() && prefix < b.len() && a[prefix] == b[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while suffix < a.len() - prefix
        && suffix < b.len() - prefix
        && a[a.len() - 1 - suffix] == b[b.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let a_mid = &a[prefix..a.len() - suffix];
    let b_mid = &b[prefix..b.len() - suffix];

    let mut ops: Vec<DiffOp<'_>> = Vec::with_capacity(a.len() + b.len());
    for &line in &a[..prefix] {
        ops.push(DiffOp::Equal(line));
    }

    const MAX_DP_CELLS: usize = 4_000_000;
    if a_mid.len().saturating_mul(b_mid.len()) <= MAX_DP_CELLS {
        let rows = a_mid.len();
        let cols = b_mid.len();
        let stride = cols + 1;
        let mut dp = vec![0u32; (rows + 1) * stride];
        for i in (0..rows).rev() {
            for j in (0..cols).rev() {
                dp[i * stride + j] = if a_mid[i] == b_mid[j] {
                    dp[(i + 1) * stride + (j + 1)] + 1
                } else {
                    dp[(i + 1) * stride + j].max(dp[i * stride + (j + 1)])
                };
            }
        }
        let (mut i, mut j) = (0usize, 0usize);
        while i < rows && j < cols {
            if a_mid[i] == b_mid[j] {
                ops.push(DiffOp::Equal(a_mid[i]));
                i += 1;
                j += 1;
            } else if dp[(i + 1) * stride + j] >= dp[i * stride + (j + 1)] {
                ops.push(DiffOp::Delete(a_mid[i]));
                i += 1;
            } else {
                ops.push(DiffOp::Insert(b_mid[j]));
                j += 1;
            }
        }
        while i < rows {
            ops.push(DiffOp::Delete(a_mid[i]));
            i += 1;
        }
        while j < cols {
            ops.push(DiffOp::Insert(b_mid[j]));
            j += 1;
        }
    } else {
        for &line in a_mid {
            ops.push(DiffOp::Delete(line));
        }
        for &line in b_mid {
            ops.push(DiffOp::Insert(line));
        }
    }

    for &line in &a[a.len() - suffix..] {
        ops.push(DiffOp::Equal(line));
    }

    const CONTEXT: usize = 3;
    let mut changed_indices = Vec::new();
    for (idx, op) in ops.iter().enumerate() {
        if !matches!(op, DiffOp::Equal(_)) {
            changed_indices.push(idx);
        }
    }
    if changed_indices.is_empty() {
        return Ok(String::new());
    }

    let mut ranges: Vec<(usize, usize)> = Vec::new();
    for idx in changed_indices {
        let start = idx.saturating_sub(CONTEXT);
        let end = (idx + CONTEXT + 1).min(ops.len());
        if let Some(last) = ranges.last_mut() {
            if start <= last.1 {
                last.1 = last.1.max(end);
                continue;
            }
        }
        ranges.push((start, end));
    }

    let mut a_pos = Vec::with_capacity(ops.len() + 1);
    let mut b_pos = Vec::with_capacity(ops.len() + 1);
    let (mut ai, mut bi) = (0usize, 0usize);
    for op in &ops {
        a_pos.push(ai);
        b_pos.push(bi);
        match op {
            DiffOp::Equal(_) => {
                ai += 1;
                bi += 1;
            }
            DiffOp::Delete(_) => ai += 1,
            DiffOp::Insert(_) => bi += 1,
        }
    }
    a_pos.push(ai);
    b_pos.push(bi);

    let mut out = String::new();
    out.push_str(&format!("--- a/{path}\n+++ b/{path}\n"));
    for (start, end) in ranges {
        let a_start = a_pos[start];
        let a_count = a_pos[end] - a_start;
        let b_start = b_pos[start];
        let b_count = b_pos[end] - b_start;
        out.push_str(&format!(
            "@@ -{} +{} @@\n",
            format_hunk_range(a_start, a_count),
            format_hunk_range(b_start, b_count),
        ));
        for op in &ops[start..end] {
            let (prefix_ch, line) = match op {
                DiffOp::Equal(l) => (' ', *l),
                DiffOp::Delete(l) => ('-', *l),
                DiffOp::Insert(l) => ('+', *l),
            };
            out.push(prefix_ch);
            out.push_str(line);
            if !line.ends_with('\n') {
                out.push_str("\n\\ No newline at end of file\n");
            }
        }
    }
    Ok(out)
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Candidate {
    pub(super) before: Files,
    pub(super) outputs: Files,
    pub(super) pin: Snapshot,
    pub(super) binding: Binding,
    pub(super) prompt: String,
    pub(super) prior_prompt: Option<String>,
    #[serde(default)]
    pub(super) workspace_inputs: Files,
    #[serde(default)]
    pub(super) story_hashes: Files,
    #[serde(default)]
    pub(super) source_workspace: String,
    #[serde(default)]
    pub(super) needs_package: bool,
    #[serde(default)]
    pub(super) toolchain_id: String,
}

#[derive(Serialize, Deserialize)]
pub(super) struct Pending {
    pub live: Snapshot,
    pub candidate: Candidate,
    #[serde(default)]
    pub diff_hash: Option<String>,
    #[serde(default)]
    pub review_id: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct ResultInfo {
    pub action: &'static str,
    pub written: Vec<String>,
    pub saved: Vec<String>,
    pub patch: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub review_id: Option<String>,
}

impl ResultInfo {
    pub(super) fn new(action: &'static str) -> Self {
        Self {
            action,
            written: vec![],
            saved: vec![],
            patch: None,
            review_id: None,
        }
    }

    pub fn skipped() -> Self {
        Self::new("skip")
    }

    pub fn reuse() -> Self {
        Self::new("reuse")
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

fn write_bytes_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut tmp = NamedTempFile::new_in(path.parent().unwrap())?;
    tmp.write_all(bytes)?;
    tmp.as_file().sync_all()?;
    tmp.persist(path)?;
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod atomic_fs {
    use super::hash;
    use std::{
        ffi::{CStr, CString},
        fs::File,
        io::{self, Read},
        os::{
            fd::{AsRawFd, FromRawFd, OwnedFd, RawFd},
            unix::ffi::OsStrExt,
        },
        path::Path,
        sync::atomic::{AtomicU64, Ordering},
    };

    static ROLLBACK_SEQ: AtomicU64 = AtomicU64::new(0);

    #[cfg(target_os = "macos")]
    extern "C" {
        fn renameatx_np(
            fromfd: libc::c_int,
            from: *const libc::c_char,
            tofd: libc::c_int,
            to: *const libc::c_char,
            flags: libc::c_uint,
        ) -> libc::c_int;
    }

    pub(super) fn open_verified_parent(root: &Path, rel: &str) -> io::Result<(OwnedFd, CString)> {
        let root_c = CString::new(root.as_os_str().as_bytes())
            .map_err(|_| io::Error::other("unsafe target"))?;
        let raw_root = unsafe {
            libc::open(
                root_c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if raw_root < 0 {
            return Err(io::Error::last_os_error());
        }
        let mut dir_fd = unsafe { OwnedFd::from_raw_fd(raw_root) };
        let parts: Vec<&str> = rel.split('/').collect();
        let Some((file_name, parent_parts)) = parts.split_last() else {
            return Err(io::Error::other("unsafe target"));
        };
        for comp in parent_parts {
            let comp_c = CString::new(*comp).map_err(|_| io::Error::other("unsafe target"))?;
            let next_raw = unsafe {
                libc::openat(
                    dir_fd.as_raw_fd(),
                    comp_c.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            if next_raw < 0 {
                let err = io::Error::last_os_error();
                if matches!(err.raw_os_error(), Some(libc::ELOOP | libc::ENOTDIR)) {
                    return Err(io::Error::other("conflict"));
                }
                return Err(err);
            }
            dir_fd = unsafe { OwnedFd::from_raw_fd(next_raw) };
        }
        let target_c = CString::new(*file_name).map_err(|_| io::Error::other("unsafe target"))?;
        Ok((dir_fd, target_c))
    }

    pub(super) type FdStatHash = (String, (u64, u64), u32);

    pub(super) fn read_fd_hash_and_stat(
        parent_fd: RawFd,
        name: &CStr,
    ) -> io::Result<Option<FdStatHash>> {
        let fd = unsafe {
            libc::openat(
                parent_fd,
                name.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            let err = io::Error::last_os_error();
            if err.kind() == io::ErrorKind::NotFound {
                return Ok(None);
            }
            if err.raw_os_error() == Some(libc::ELOOP) {
                return Err(io::Error::other("conflict"));
            }
            return Err(err);
        }
        let mut file = unsafe { File::from_raw_fd(fd) };
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(file.as_raw_fd(), &mut st) } != 0 {
            return Err(io::Error::last_os_error());
        }
        if (st.st_mode & libc::S_IFMT) != libc::S_IFREG {
            return Err(io::Error::other("conflict"));
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        #[allow(clippy::unnecessary_cast)]
        Ok(Some((
            hash(bytes),
            (st.st_dev as u64, st.st_ino as u64),
            (st.st_mode & 0o7777) as u32,
        )))
    }

    pub(super) fn stat_fd(fd: RawFd) -> io::Result<(u64, u64)> {
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(fd, &mut st) } != 0 {
            return Err(io::Error::last_os_error());
        }
        #[allow(clippy::unnecessary_cast)]
        Ok((st.st_dev as u64, st.st_ino as u64))
    }

    pub(super) fn atomic_exchange_at(parent_fd: RawFd, a: &CStr, b: &CStr) -> io::Result<()> {
        #[cfg(target_os = "linux")]
        let rc = {
            // Static musl builds lack the renameat2 wrapper; invoke the syscall directly.
            const RENAME_EXCHANGE: libc::c_uint = 2;
            unsafe {
                libc::syscall(
                    libc::SYS_renameat2,
                    parent_fd,
                    a.as_ptr(),
                    parent_fd,
                    b.as_ptr(),
                    RENAME_EXCHANGE,
                )
            }
        };
        #[cfg(target_os = "macos")]
        let rc = {
            const RENAME_SWAP: libc::c_uint = 0x0000_0002;
            unsafe { renameatx_np(parent_fd, a.as_ptr(), parent_fd, b.as_ptr(), RENAME_SWAP) }
        };
        if rc == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    pub(super) fn atomic_rename_noreplace_between(
        from_parent_fd: RawFd,
        from: &CStr,
        to_parent_fd: RawFd,
        to: &CStr,
    ) -> io::Result<()> {
        #[cfg(target_os = "linux")]
        let rc = {
            const RENAME_NOREPLACE: libc::c_uint = 1;
            unsafe {
                libc::syscall(
                    libc::SYS_renameat2,
                    from_parent_fd,
                    from.as_ptr(),
                    to_parent_fd,
                    to.as_ptr(),
                    RENAME_NOREPLACE,
                )
            }
        };
        #[cfg(target_os = "macos")]
        let rc = {
            const RENAME_EXCL: libc::c_uint = 0x0000_0004;
            unsafe {
                renameatx_np(
                    from_parent_fd,
                    from.as_ptr(),
                    to_parent_fd,
                    to.as_ptr(),
                    RENAME_EXCL,
                )
            }
        };
        if rc == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    pub(super) fn atomic_rename_noreplace_at(
        parent_fd: RawFd,
        from: &CStr,
        to: &CStr,
    ) -> io::Result<()> {
        atomic_rename_noreplace_between(parent_fd, from, parent_fd, to)
    }

    pub(super) fn move_file_noreplace(src: &Path, dst: &Path) -> io::Result<()> {
        let src_parent = src
            .parent()
            .ok_or_else(|| io::Error::other("missing source parent"))?;
        let src_name = src
            .file_name()
            .ok_or_else(|| io::Error::other("missing source filename"))?;
        let dst_parent = dst
            .parent()
            .ok_or_else(|| io::Error::other("missing destination parent"))?;
        let dst_name = dst
            .file_name()
            .ok_or_else(|| io::Error::other("missing destination filename"))?;

        let src_parent_c = CString::new(src_parent.as_os_str().as_bytes())?;
        let dst_parent_c = CString::new(dst_parent.as_os_str().as_bytes())?;
        let src_name_c = CString::new(src_name.as_bytes())?;
        let dst_name_c = CString::new(dst_name.as_bytes())?;

        let src_fd_raw = unsafe {
            libc::open(
                src_parent_c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if src_fd_raw < 0 {
            return Err(io::Error::last_os_error());
        }
        let src_fd = unsafe { OwnedFd::from_raw_fd(src_fd_raw) };

        let dst_fd_raw = unsafe {
            libc::open(
                dst_parent_c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if dst_fd_raw < 0 {
            return Err(io::Error::last_os_error());
        }
        let dst_fd = unsafe { OwnedFd::from_raw_fd(dst_fd_raw) };

        atomic_rename_noreplace_between(
            src_fd.as_raw_fd(),
            &src_name_c,
            dst_fd.as_raw_fd(),
            &dst_name_c,
        )
    }

    /// Recover after an initial atomic exchange displaced an unexpected developer edit into
    /// `tmp_c`. Validates BOTH before and AFTER the recovery exchange so a second concurrent
    /// save landing before the recovery exchange is NEVER deleted by `NamedTempFile::drop`.
    /// Returns `true` ONLY when `tmp_c` is verified to hold our exact generated `(hash, inode)`
    /// and can safely be dropped; returns `false` when `tmp_c` must be preserved (`tmp.keep()`).
    pub(super) fn recover_displaced_exchange(
        parent_fd: RawFd,
        tmp_c: &CStr,
        target_c: &CStr,
        ours_hash: &str,
        ours_inode: (u64, u64),
        before_recovery_hook: Option<&dyn Fn()>,
    ) -> bool {
        let target_still_ours = match read_fd_hash_and_stat(parent_fd, target_c) {
            Ok(Some((cur_hash, cur_ino, _))) => cur_hash == ours_hash && cur_ino == ours_inode,
            _ => false,
        };
        if !target_still_ours {
            return false;
        }
        if let Some(hook) = before_recovery_hook {
            hook();
        }
        if atomic_exchange_at(parent_fd, tmp_c, target_c).is_err() {
            return false;
        }
        // Re-verify `tmp_c` AFTER the recovery exchange: if a second developer edit landed
        // between `target_still_ours` and the recovery exchange, `tmp_c` now holds that newer
        // developer edit and MUST be preserved (`false`), never unlinked!
        match read_fd_hash_and_stat(parent_fd, tmp_c) {
            Ok(Some((post_hash, post_ino, _))) => post_hash == ours_hash && post_ino == ours_inode,
            _ => false,
        }
    }

    /// Safely roll back a newly installed file without racing a concurrent developer save OR
    /// discarding late writes made through an already-open writable file descriptor (P0-2).
    pub(super) fn rollback_new_file(
        ws: &super::Workspace,
        rollback_tx_id: &str,
        rel: &str,
        ours_hash: &str,
        expected_inode: Option<(u64, u64)>,
    ) -> io::Result<()> {
        let root = ws.root();
        let (parent_fd, target_c) = open_verified_parent(root, rel)?;
        let Some((current_hash, current_inode, _)) =
            read_fd_hash_and_stat(parent_fd.as_raw_fd(), &target_c)?
        else {
            return Ok(());
        };
        if current_hash != ours_hash || expected_inode.is_some_and(|ino| ino != current_inode) {
            return Ok(());
        }
        let seq = ROLLBACK_SEQ.fetch_add(1, Ordering::Relaxed);
        let staging_name = format!(".pdd-rb-{}-{seq}", super::unique_tx_id());
        let staging_c =
            CString::new(staging_name.as_str()).map_err(|_| io::Error::other("rollback"))?;
        if let Err(rename_err) =
            atomic_rename_noreplace_at(parent_fd.as_raw_fd(), &target_c, &staging_c)
        {
            match read_fd_hash_and_stat(parent_fd.as_raw_fd(), &target_c)? {
                None => return Ok(()),
                Some((cur_hash, cur_ino, _))
                    if cur_hash != ours_hash
                        || expected_inode.is_some_and(|ino| ino != cur_ino) =>
                {
                    return Ok(());
                }
                Some(_) => return Err(rename_err),
            }
        }
        let matches = match read_fd_hash_and_stat(parent_fd.as_raw_fd(), &staging_c) {
            Ok(Some((staged_hash, staged_inode, _))) => {
                staged_hash == ours_hash && expected_inode.is_none_or(|ino| ino == staged_inode)
            }
            _ => false,
        };
        if matches {
            // NEVER unlink the staged inode during rollback: an editor could hold an already-open
            // writable descriptor to it and finish writing after rollback completes. Move the exact
            // same inode into durable displaced recovery storage instead (P0-2).
            let staging_path = root
                .join(rel)
                .parent()
                .ok_or_else(|| io::Error::other("missing rollback parent"))?
                .join(&staging_name);
            super::retain_displaced_backup(ws, rollback_tx_id, rel, &staging_path, ours_hash)?;
        } else {
            if let Err(restore_err) =
                atomic_rename_noreplace_at(parent_fd.as_raw_fd(), &staging_c, &target_c)
            {
                return Err(io::Error::other(format!(
                    "concurrent developer edit displaced and preserved at sibling {staging_name}: {restore_err}"
                )));
            }
        }
        Ok(())
    }
}

#[cfg(target_os = "windows")]
mod windows_fs {
    use super::hash;
    use pdd_core::code_jit::Workspace;
    use std::{
        fs, io,
        os::windows::ffi::OsStrExt,
        path::{Path, PathBuf},
    };

    #[link(name = "kernel32")]
    extern "system" {
        fn ReplaceFileW(
            replaced: *const u16,
            replacement: *const u16,
            backup: *const u16,
            flags: u32,
            exclude: *mut core::ffi::c_void,
            reserved: *mut core::ffi::c_void,
        ) -> i32;
        fn MoveFileExW(existing: *const u16, new_name: *const u16, flags: u32) -> i32;
    }

    fn wide(p: &Path) -> Vec<u16> {
        p.as_os_str().encode_wide().chain(Some(0)).collect()
    }

    fn unique_sibling(parent: &Path, prefix: &str) -> PathBuf {
        parent.join(format!("{prefix}-{}", super::unique_tx_id()))
    }

    pub(super) fn move_noclobber(from: &Path, to: &Path) -> io::Result<()> {
        let f = wide(from);
        let t = wide(to);
        if unsafe { MoveFileExW(f.as_ptr(), t.as_ptr(), 0) } != 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    /// Replace `target` with `replacement` using `ReplaceFileW`, preserving the displaced
    /// original at `backup` until the enclosing transaction commits.
    pub(super) fn replace_existing(
        ws: &Workspace,
        tx_id: &str,
        rel: &str,
        target: &Path,
        replacement: &Path,
        expected_old_hash: &str,
        ours_hash: &str,
    ) -> io::Result<PathBuf> {
        let parent = target
            .parent()
            .ok_or_else(|| io::Error::other("conflict"))?;
        let backup = unique_sibling(parent, ".pdd-bak");
        let t_w = wide(target);
        let r_w = wide(replacement);
        let b_w = wide(&backup);
        if unsafe {
            ReplaceFileW(
                t_w.as_ptr(),
                r_w.as_ptr(),
                b_w.as_ptr(),
                0,
                core::ptr::null_mut(),
                core::ptr::null_mut(),
            )
        } == 0
        {
            return Err(io::Error::last_os_error());
        }
        let displaced_matches =
            fs::read(&backup).map(hash).ok().as_deref() == Some(expected_old_hash);
        if displaced_matches {
            return Ok(backup);
        }
        // Unexpected concurrent edit displaced into `backup`. Only swap back if `target`
        // still contains `ours_hash`; ALWAYS retain displaced backups instead of unlinking (P0-1).
        let target_still_ours = fs::read(target).map(hash).ok().as_deref() == Some(ours_hash);
        if target_still_ours {
            let recovery_bak = unique_sibling(parent, ".pdd-rbak");
            let rb_w = wide(&recovery_bak);
            let ok = unsafe {
                ReplaceFileW(
                    t_w.as_ptr(),
                    b_w.as_ptr(),
                    rb_w.as_ptr(),
                    0,
                    core::ptr::null_mut(),
                    core::ptr::null_mut(),
                )
            } != 0;
            if ok && recovery_bak.exists() {
                let _ = super::retain_displaced_backup(ws, tx_id, rel, &recovery_bak, ours_hash);
            } else if backup.exists() {
                let _ = super::retain_displaced_backup(ws, tx_id, rel, &backup, expected_old_hash);
            }
        } else if backup.exists() {
            let _ = super::retain_displaced_backup(ws, tx_id, rel, &backup, expected_old_hash);
        }
        Err(io::Error::other("conflict"))
    }

    pub(super) fn rollback_existing_from_backup(
        ws: &Workspace,
        rollback_tx_id: &str,
        rel: &str,
        target: &Path,
        backup: &Path,
        expected_old_hash: &str,
        ours_hash: &str,
    ) -> io::Result<()> {
        let parent = target
            .parent()
            .ok_or_else(|| io::Error::other("missing parent for rollback"))?;
        if fs::read(target).map(hash).ok().as_deref() != Some(ours_hash) {
            // Concurrent developer edit on target; preserve target and retain displaced backup.
            let _ =
                super::retain_displaced_backup(ws, rollback_tx_id, rel, backup, expected_old_hash);
            return Ok(());
        }
        let recovery_bak = unique_sibling(parent, ".pdd-rbak");
        let t_w = wide(target);
        let b_w = wide(backup);
        let rb_w = wide(&recovery_bak);
        if unsafe {
            ReplaceFileW(
                t_w.as_ptr(),
                b_w.as_ptr(),
                rb_w.as_ptr(),
                0,
                core::ptr::null_mut(),
                core::ptr::null_mut(),
            )
        } == 0
        {
            return Err(io::Error::last_os_error());
        }
        // P0-1: NEVER unlink `recovery_bak` during Windows rollback — an editor with delete-sharing
        // enabled can hold an open write handle on the displaced file and lose its save on unlink.
        // Retain it via noclobber move under durable displaced recovery storage instead.
        super::retain_displaced_backup(ws, rollback_tx_id, rel, &recovery_bak, ours_hash)?;
        Ok(())
    }

    pub(super) fn rollback_new_file(
        ws: &Workspace,
        rollback_tx_id: &str,
        rel: &str,
        target: &Path,
        ours_hash: &str,
    ) -> io::Result<()> {
        let Some(parent) = target.parent() else {
            return Ok(());
        };
        if fs::read(target).map(hash).ok().as_deref() != Some(ours_hash) {
            return Ok(());
        }
        let staging = unique_sibling(parent, ".pdd-rb");
        move_noclobber(target, &staging)?;
        if fs::read(&staging).map(hash).ok().as_deref() == Some(ours_hash) {
            // P0-1: NEVER unlink `staging` during Windows rollback — retain it in displaced
            // recovery storage so any concurrent open write handle is preserved intact.
            super::retain_displaced_backup(ws, rollback_tx_id, rel, &staging, ours_hash)?;
        } else {
            move_noclobber(&staging, target)?;
        }
        Ok(())
    }
}

struct InstalledFile {
    rel: String,
    ours_hash: String,
    ours_inode: Option<(u64, u64)>,
    /// Displaced original kept alive on the same filesystem until transaction commit so
    /// multi-file rollback restores the original atomically without rewriting from memory.
    displaced_backup: Option<PathBuf>,
}

fn install(
    ws: &Workspace,
    tx_id: &str,
    path: &str,
    content: &str,
    old: Option<&String>,
) -> io::Result<InstalledFile> {
    let root = ws.root();
    if file_hash(root, path)?.as_ref() != old {
        return Err(io::Error::other("conflict"));
    }
    let target = root.join(path);
    let parent = target.parent().unwrap();
    fs::create_dir_all(parent)?;
    if parent.canonicalize()? != parent {
        return Err(io::Error::other("conflict"));
    }
    let ours_hash = hash(content);

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use std::{
            ffi::CString,
            os::{
                fd::AsRawFd,
                unix::{ffi::OsStrExt, fs::PermissionsExt},
            },
        };
        let (parent_fd, target_c) = atomic_fs::open_verified_parent(root, path)?;
        let mut tmp = tempfile::Builder::new()
            .prefix(".pdd-tmp-")
            .tempfile_in(parent)?;
        tmp.write_all(content.as_bytes())?;
        let tmp_name_os = tmp
            .path()
            .file_name()
            .ok_or_else(|| io::Error::other("conflict"))?;
        let tmp_c = CString::new(tmp_name_os.as_bytes())?;

        if let Some(expected) = old {
            let Some((current_hash, _, mode)) =
                atomic_fs::read_fd_hash_and_stat(parent_fd.as_raw_fd(), &target_c)?
            else {
                return Err(io::Error::other("conflict"));
            };
            if &current_hash != expected {
                return Err(io::Error::other("conflict"));
            }
            tmp.as_file()
                .set_permissions(fs::Permissions::from_mode(mode))?;
            tmp.as_file().sync_all()?;
            let ours_inode = atomic_fs::stat_fd(tmp.as_file().as_raw_fd())?;

            // Atomically exchange `tmp` and `target` on both Linux (`renameat2(RENAME_EXCHANGE)`)
            // and macOS (`renameatx_np(RENAME_SWAP)`). Keep the displaced original alive on disk
            // until the enclosing transaction commits cleanly.
            atomic_fs::atomic_exchange_at(parent_fd.as_raw_fd(), &tmp_c, &target_c)?;
            let displaced_matches =
                match atomic_fs::read_fd_hash_and_stat(parent_fd.as_raw_fd(), &tmp_c) {
                    Ok(Some((displaced_hash, _, _))) => &displaced_hash == expected,
                    _ => false,
                };
            if !displaced_matches {
                let _ = atomic_fs::recover_displaced_exchange(
                    parent_fd.as_raw_fd(),
                    &tmp_c,
                    &target_c,
                    &ours_hash,
                    ours_inode,
                    None,
                );
                // P0-1: NEVER let `NamedTempFile::drop` unlink the swapped-out inode during
                // recovery: an editor could hold an already-open writable descriptor to that inode
                // and finish writing after recovery completes. Retain it via same-inode noreplace
                // rename under displaced recovery storage!
                if let Ok((_, kept_path)) = tmp.keep() {
                    let _ = retain_displaced_backup(ws, tx_id, path, &kept_path, &ours_hash);
                }
                return Err(io::Error::other("conflict"));
            }
            let (_, backup_path) = tmp.keep().map_err(|e| e.error)?;
            Ok(InstalledFile {
                rel: path.to_owned(),
                ours_hash,
                ours_inode: Some(ours_inode),
                displaced_backup: Some(backup_path),
            })
        } else {
            tmp.as_file().sync_all()?;
            let inode = atomic_fs::stat_fd(tmp.as_file().as_raw_fd())?;
            atomic_fs::atomic_rename_noreplace_at(parent_fd.as_raw_fd(), &tmp_c, &target_c)
                .map_err(|_| io::Error::other("conflict"))?;
            let _ = tmp.into_temp_path().keep();
            Ok(InstalledFile {
                rel: path.to_owned(),
                ours_hash,
                ours_inode: Some(inode),
                displaced_backup: None,
            })
        }
    }

    #[cfg(target_os = "windows")]
    {
        let mut tmp = tempfile::Builder::new()
            .prefix(".pdd-tmp-")
            .tempfile_in(parent)?;
        tmp.write_all(content.as_bytes())?;
        tmp.as_file().sync_all()?;
        if let Some(expected) = old {
            tmp.as_file()
                .set_permissions(target.metadata()?.permissions())?;
            if raw_hash(root, path).as_ref() != Some(expected) {
                return Err(io::Error::other("conflict"));
            }
            let tmp_path = tmp.into_temp_path().keep().map_err(|e| e.error)?;
            match windows_fs::replace_existing(
                ws, tx_id, path, &target, &tmp_path, expected, &ours_hash,
            ) {
                Ok(backup_path) => Ok(InstalledFile {
                    rel: path.to_owned(),
                    ours_hash,
                    ours_inode: None,
                    displaced_backup: Some(backup_path),
                }),
                Err(err) => {
                    let _ = fs::remove_file(&tmp_path);
                    Err(err)
                }
            }
        } else {
            let tmp_path = tmp.into_temp_path().keep().map_err(|e| e.error)?;
            if windows_fs::move_noclobber(&tmp_path, &target).is_err() {
                let _ = fs::remove_file(&tmp_path);
                return Err(io::Error::other("conflict"));
            }
            Ok(InstalledFile {
                rel: path.to_owned(),
                ours_hash,
                ours_inode: None,
                displaced_backup: None,
            })
        }
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        let _ = (content, old, target, parent, ours_hash);
        Err(io::Error::other(
            "atomic file installation unsupported on this platform",
        ))
    }
}

/// Atomically restore an existing file from its kept on-disk displaced backup during
/// multi-file rollback, verifying we never clobber a concurrent developer edit AND retaining
/// the displaced inode instead of unlinking it so late open-descriptor writes are never lost (P0-2).
fn rollback_existing_file(
    ws: &Workspace,
    rollback_tx_id: &str,
    entry: &InstalledFile,
    expected_old_hash: &str,
) -> io::Result<()> {
    let root = ws.root();
    let Some(backup_path) = entry.displaced_backup.as_deref() else {
        return Err(io::Error::other(format!(
            "missing displaced backup for {}",
            entry.rel
        )));
    };
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use std::{
            ffi::CString,
            os::{fd::AsRawFd, unix::ffi::OsStrExt},
        };
        let (parent_fd, target_c) = atomic_fs::open_verified_parent(root, &entry.rel)?;
        let backup_name = backup_path
            .file_name()
            .ok_or_else(|| io::Error::other("invalid backup filename"))?;
        let backup_c = CString::new(backup_name.as_bytes())?;
        let Some(ours_inode) = entry.ours_inode else {
            return Err(io::Error::other("missing installed inode"));
        };
        let target_still_ours =
            match atomic_fs::read_fd_hash_and_stat(parent_fd.as_raw_fd(), &target_c)? {
                Some((cur_hash, cur_ino, _)) => {
                    cur_hash == entry.ours_hash && cur_ino == ours_inode
                }
                None => false,
            };
        if !target_still_ours {
            // Developer saved concurrently on target; preserve their edit on target and move the
            // displaced pre-install backup into durable recovery storage outside Git.
            let _ = retain_displaced_backup(
                ws,
                rollback_tx_id,
                &entry.rel,
                backup_path,
                expected_old_hash,
            );
            return Ok(());
        }
        atomic_fs::atomic_exchange_at(parent_fd.as_raw_fd(), &backup_c, &target_c)?;
        // NEVER unlink `backup_path` after swapping it back out: it holds `ours_inode` (or a late
        // developer edit that raced the swap), and an editor may still hold an open writable FD to
        // that inode. Retain it via same-inode noreplace rename under displaced recovery storage (P0-2).
        retain_displaced_backup(
            ws,
            rollback_tx_id,
            &entry.rel,
            backup_path,
            &entry.ours_hash,
        )?;
        Ok(())
    }
    #[cfg(target_os = "windows")]
    {
        windows_fs::rollback_existing_from_backup(
            ws,
            rollback_tx_id,
            &entry.rel,
            &root.join(&entry.rel),
            backup_path,
            expected_old_hash,
            &entry.ours_hash,
        )
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        let _ = (root, backup_path, rollback_tx_id, expected_old_hash);
        Err(io::Error::other("rollback unsupported on this platform"))
    }
}

/// Verify a displaced original backup file has not been modified through an already-open
/// writable file descriptor since exchange (P0-6). Returns `Ok(true)` if intact, `Ok(false)`
/// if modified by a concurrent in-place writer (in which case the caller MUST preserve it).
fn displaced_backup_intact(backup_path: &Path, expected_old_hash: &str) -> io::Result<bool> {
    let bytes = fs::read(backup_path)?;
    Ok(hash(bytes) == expected_old_hash)
}

const DISPLACED_RETENTION_SECS: u64 = 24 * 60 * 60;

fn ensure_dir_no_symlinks(base: &Path, rel_parts: &[&str]) -> io::Result<PathBuf> {
    let mut cur = base.to_path_buf();
    for part in rel_parts {
        cur.push(part);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_dir() {
                    return Err(io::Error::other(
                        "unsafe symlink in displaced recovery path",
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                fs::create_dir(&cur)?;
            }
            Err(e) => return Err(e),
        }
    }
    Ok(cur)
}

#[derive(Serialize, Deserialize)]
struct RetainedDisplacedMeta {
    rel: String,
    expected_old_hash: String,
    retained_at: u64,
}

/// Move a displaced original backup out of the Git working tree via atomic same-inode `rename`
/// into durable recovery storage instead of unlinking it during publication (P0-2).
/// Because `rename` preserves the exact inode (link count >= 1), any concurrent developer editor
/// holding an already-open writable file descriptor continues writing directly into the retained
/// inode and zero edits can ever be discarded when the descriptor closes.
fn move_backup_noreplace(src: &Path, dst: &Path) -> io::Result<()> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        atomic_fs::move_file_noreplace(src, dst)
    }
    #[cfg(target_os = "windows")]
    {
        windows_fs::move_noclobber(src, dst)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        if dst.symlink_metadata().is_ok() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "retained backup already exists",
            ));
        }
        fs::rename(src, dst)
    }
}

fn create_exclusive_tx_dir(base: &Path, parent_parts: &[&str]) -> io::Result<(String, PathBuf)> {
    let parent = ensure_dir_no_symlinks(base, parent_parts)?;
    for _ in 0..16 {
        let tx_id = unique_tx_id();
        let candidate = parent.join(&tx_id);
        match fs::create_dir(&candidate) {
            Ok(()) => return Ok((tx_id, candidate)),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(io::Error::other(
        "unable to allocate unique transaction directory",
    ))
}

fn retain_displaced_backup(
    ws: &Workspace,
    tx_id: &str,
    rel: &str,
    backup_path: &Path,
    expected_old_hash: &str,
) -> io::Result<PathBuf> {
    let file_key = hash(rel);
    let now_secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    // Ensure a collision-free unique entry stem AND enforce kernel-level NOREPLACE rename so
    // no existing retained developer edit can EVER be overwritten (P0-1).
    let state_dir = ensure_dir_no_symlinks(ws.state_dir(), &["displaced", ws.id(), tx_id])?;
    let mut state_err: Option<io::Error> = None;
    let mut retained_path: Option<PathBuf> = None;
    for _ in 0..16 {
        let entry_stem = format!("{file_key}-{}", unique_tx_id());
        let state_dst = state_dir.join(format!("{entry_stem}.orig"));
        match move_backup_noreplace(backup_path, &state_dst) {
            Ok(()) => {
                let meta_path = state_dir.join(format!("{entry_stem}.meta.json"));
                let _ = save(
                    &meta_path,
                    &RetainedDisplacedMeta {
                        rel: rel.to_owned(),
                        expected_old_hash: expected_old_hash.to_owned(),
                        retained_at: now_secs,
                    },
                );
                retained_path = Some(state_dst);
                break;
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                state_err = Some(e);
                break;
            }
        }
    }

    let retained_path = match retained_path {
        Some(p) => p,
        None => {
            // Cross-device mount (`EXDEV`) or state_dir error: keep the exact displaced inode on
            // the SAME filesystem under `.pdd/jit-displaced/<tx_id>/` using NOREPLACE rename
            // rather than ever unlinking or overwriting an inode that could still have an open writer.
            let local_dir = ensure_dir_no_symlinks(ws.root(), &[".pdd", "jit-displaced", tx_id])?;
            let mut local_saved: Option<PathBuf> = None;
            let mut last_err = state_err;
            for _ in 0..16 {
                let entry_stem = format!("{file_key}-{}", unique_tx_id());
                let local_dst = local_dir.join(format!("{entry_stem}.orig"));
                match move_backup_noreplace(backup_path, &local_dst) {
                    Ok(()) => {
                        let meta_path = local_dir.join(format!("{entry_stem}.meta.json"));
                        let _ = save(
                            &meta_path,
                            &RetainedDisplacedMeta {
                                rel: rel.to_owned(),
                                expected_old_hash: expected_old_hash.to_owned(),
                                retained_at: now_secs,
                            },
                        );
                        local_saved = Some(local_dst);
                        break;
                    }
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        last_err = Some(e);
                        break;
                    }
                }
            }
            local_saved.ok_or_else(|| {
                last_err.unwrap_or_else(|| io::Error::other("unable to retain displaced backup"))
            })?
        }
    };
    prune_aged_displaced_backups(&ws.state_dir().join("displaced").join(ws.id()), now_secs);
    prune_aged_displaced_backups(&ws.root().join(".pdd").join("jit-displaced"), now_secs);
    Ok(retained_path)
}

/// Kernel-verified exclusive-opener prune check (P0-1):
/// On Linux, opens `orig` with `O_RDONLY | O_NOFOLLOW | O_CLOEXEC` and acquires an exclusive
/// `F_SETLEASE(F_WRLCK)` kernel lease, which atomically succeeds ONLY when ZERO other file
/// descriptors in the entire kernel reference this inode (fails with `EAGAIN` if any editor or
/// process still has it open for read or write). While holding that exclusive lease, verifies
/// age >= 24h AND content hash == `expected_old_hash` through that exact FD before unlinking.
/// On platforms or filesystems where kernel-enforced exclusive-opener verification is unavailable
/// (e.g. macOS, Windows, FUSE/NFS returning `EOPNOTSUPP`/`EACCES`), fails closed (`false`) so an
/// open developer writer can NEVER have its edits discarded by background cleanup.
fn try_prune_exclusively_if_intact(
    orig: &Path,
    meta: &RetainedDisplacedMeta,
    now_secs: u64,
) -> bool {
    if now_secs.saturating_sub(meta.retained_at) < DISPLACED_RETENTION_SECS {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        use std::{
            ffi::CString,
            io::Read,
            os::{
                fd::{AsRawFd, FromRawFd, OwnedFd},
                unix::ffi::OsStrExt,
            },
        };
        let Ok(c_path) = CString::new(orig.as_os_str().as_bytes()) else {
            return false;
        };
        let raw_fd = unsafe {
            libc::open(
                c_path.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if raw_fd < 0 {
            return false;
        }
        let fd = unsafe { OwnedFd::from_raw_fd(raw_fd) };
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(fd.as_raw_fd(), &mut st) } != 0
            || (st.st_mode & libc::S_IFMT) != libc::S_IFREG
        {
            return false;
        }
        if st.st_mtime < 0 || now_secs.saturating_sub(st.st_mtime as u64) < DISPLACED_RETENTION_SECS
        {
            return false;
        }
        // Acquire kernel-enforced exclusive lease (`F_SETLEASE`, `F_WRLCK`): fails with `EAGAIN`
        // whenever ANY other process holds an open descriptor to this inode.
        if unsafe { libc::fcntl(fd.as_raw_fd(), libc::F_SETLEASE, libc::F_WRLCK) } != 0 {
            return false;
        }
        let mut file = fs::File::from(fd);
        let mut bytes = Vec::new();
        let intact = file.read_to_end(&mut bytes).is_ok() && hash(&bytes) == meta.expected_old_hash;
        let removed = intact && fs::remove_file(orig).is_ok();
        unsafe {
            let _ = libc::fcntl(file.as_raw_fd(), libc::F_SETLEASE, libc::F_UNLCK);
        }
        removed
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = orig;
        false
    }
}

/// Best-effort pruning ONLY of retained displaced backups older than 24 hours whose content
/// still equals the original baseline hash AND which are kernel-verified to have zero other open
/// file descriptors (P0-1).
fn prune_aged_displaced_backups(displaced_ws_dir: &Path, now_secs: u64) {
    let Ok(tx_entries) = fs::read_dir(displaced_ws_dir) else {
        return;
    };
    for tx in tx_entries.flatten() {
        let tx_path = tx.path();
        let Ok(files) = fs::read_dir(&tx_path) else {
            continue;
        };
        let mut remaining = 0usize;
        for f in files.flatten() {
            let path = f.path();
            let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
                remaining += 1;
                continue;
            };
            if !name.ends_with(".meta.json") {
                continue;
            }
            let stem = name.trim_end_matches(".meta.json");
            let orig = tx_path.join(format!("{stem}.orig"));
            let pruned = read::<RetainedDisplacedMeta>(&path)
                .ok()
                .flatten()
                .is_some_and(|meta| try_prune_exclusively_if_intact(&orig, &meta, now_secs));
            if pruned {
                let _ = fs::remove_file(&path);
            } else {
                remaining += 1;
            }
        }
        if remaining == 0 && fs::read_dir(&tx_path).is_ok_and(|mut it| it.next().is_none()) {
            let _ = fs::remove_dir(&tx_path);
        }
    }
}

/// Write durable original copies + recovery journal under `tx_dir` before replacing any
/// existing developer files so originals survive crashes or rollback I/O failures.
fn write_durable_tx_backup(tx_dir: &Path, originals: &Files) -> io::Result<()> {
    if originals.is_empty() {
        return Ok(());
    }
    let orig_dir = tx_dir.join("originals");
    fs::create_dir(&orig_dir)?;
    let mut entries = Vec::with_capacity(originals.len());
    for (idx, (rel, content)) in originals.iter().enumerate() {
        let bak_name = format!("{idx}.bak");
        let bak_path = orig_dir.join(&bak_name);
        write_bytes_atomic(&bak_path, content.as_bytes())?;
        entries.push(serde_json::json!({
            "path": rel,
            "backup": format!("originals/{bak_name}"),
            "sha256": hash(content),
        }));
    }
    save(
        &tx_dir.join("journal.json"),
        &serde_json::json!({ "files": entries }),
    )?;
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

    pub(super) fn expected_workspace_inputs(&self, accepted: bool) -> Files {
        let mut files = self.workspace_inputs.clone();
        for (path, content) in &self.outputs {
            if accepted || !self.before.contains_key(path) {
                files.insert(path.clone(), hash(content));
            }
        }
        files
    }

    pub(super) fn workspace_inputs_match(&self, root: &Path, accepted: bool) -> io::Result<bool> {
        let current = snapshot_workspace_inputs(root, self.pin.unit())?;
        Ok(current == self.expected_workspace_inputs(accepted))
    }

    pub(super) fn publish(
        &self,
        ws: &Workspace,
        accept_review_id: Option<&str>,
    ) -> io::Result<ResultInfo> {
        let accept = accept_review_id.is_some();
        let owner = self.pin.unit().owner();
        let root = ws.root();
        let dir = patch_dir(ws, owner)?;
        let pending = dir.join("candidate.json");
        let patch = dir.join("verified.diff");
        let _guard = lock(&ws.state_dir().join(format!("{}.lock", ws.id())))?;
        if snapshot_stories(root, owner)? != self.story_hashes {
            return Err(io::Error::other("conflict"));
        }
        let live = self.live(root)?;
        let live_ws = snapshot_workspace_inputs(root, self.pin.unit())?;
        let (mut existing, new): (Vec<_>, Vec<_>) = self
            .outputs
            .keys()
            .cloned()
            .partition(|p| self.before.contains_key(p));
        // P2-3: Match Story contract (`shared-rust-lib-review`, `mixed-files`): source/shared
        // files appear in deterministic sorted order before `pdd.json`.
        existing.sort_by(|a, b| {
            (a == "pdd.json")
                .cmp(&(b == "pdd.json"))
                .then_with(|| a.cmp(b))
        });
        let mut info = ResultInfo::new("publish");
        let review = !accept && !existing.is_empty();
        let mut accepted_saved_diff: Option<(Vec<u8>, String)> = None;
        if let Some(expected_rid) = accept_review_id {
            if expected_rid.is_empty() {
                return Err(io::Error::other("review id required"));
            }
            let stored = read::<Pending>(&pending)?;
            let Some(stored) = stored else {
                return Err(io::Error::other("conflict"));
            };
            if stored.review_id.as_deref() != Some(expected_rid) {
                return Err(io::Error::other("review superseded or mismatched"));
            }
            let mut stored_candidate = stored.candidate;
            stored_candidate.narrow();
            if live != self.expected(false)
                || live_ws != self.expected_workspace_inputs(false)
                || stored_candidate.pin != self.pin
                || stored_candidate.outputs != self.outputs
                || stored_candidate.binding != self.binding
                || stored_candidate.before != self.before
                || stored_candidate.workspace_inputs != self.workspace_inputs
                || stored_candidate.story_hashes != self.story_hashes
                || stored_candidate.toolchain_id != self.toolchain_id
            {
                return Err(io::Error::other("conflict"));
            }
            let expected_diff_hash = stored
                .diff_hash
                .ok_or_else(|| io::Error::other("conflict"))?;
            let saved_diff_bytes = fs::read(&patch).map_err(|_| io::Error::other("conflict"))?;
            if hash(&saved_diff_bytes) != expected_diff_hash {
                return Err(io::Error::other("conflict"));
            }
            accepted_saved_diff = Some((saved_diff_bytes, expected_diff_hash));
        } else if live != self.before || live_ws != self.workspace_inputs {
            if live == self.expected(true)
                && live_ws == self.expected_workspace_inputs(true)
                && self.pin.current(root)
            {
                return Ok(ResultInfo::new("reuse"));
            }
            if review
                && live == self.expected(false)
                && live_ws == self.expected_workspace_inputs(false)
                && pending.exists()
            {
                let mut rev = ResultInfo::new("review");
                rev.patch = Some(patch.clone());
                rev.saved = existing.clone();
                if let Ok(Some(stored)) = read::<Pending>(&pending) {
                    rev.review_id = stored.review_id;
                }
                return Ok(rev);
            }
            return Err(io::Error::other("conflict"));
        }
        if !ws.is_approved()? {
            return Err(io::Error::other("workspace approval required"));
        }
        // P1-3: Recompute and verify the live toolchain identity under lock before writing
        // files or recording a receipt, so a compiler/interpreter swap between verification
        // and acceptance can never certify an unverified environment.
        if self.toolchain_id.is_empty() {
            return Err(io::Error::other(
                "conflict: missing verified toolchain identity",
            ));
        }
        let live_toolchain_id =
            compute_candidate_toolchain_id(root, owner, self.pin.unit().owned(), &self.binding)?;
        if live_toolchain_id != self.toolchain_id {
            return Err(io::Error::other("conflict: verification toolchain changed"));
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
        let diff_digest = hash(&unified);
        // Bind immutable review_id to ALL verification-relevant fields including toolchain_id (P0-3, P1-3).
        let review_id = hash(serde_json::to_vec(&(
            &self.pin,
            &self.outputs,
            &self.binding,
            &self.workspace_inputs,
            &self.story_hashes,
            &self.toolchain_id,
            ws.id(),
            &diff_digest,
        ))?);
        if let Some(expected_rid) = accept_review_id {
            // P0-1: Require the on-disk reviewed diff bytes, the stored `diff_hash`, and the
            // freshly reconstructed canonical unified diff to match bit-for-bit AND equal the
            // digest bound into `expected_rid`.
            let Some((saved_bytes, stored_diff_hash)) = accepted_saved_diff else {
                return Err(io::Error::other("conflict"));
            };
            if saved_bytes != unified.as_bytes()
                || stored_diff_hash != diff_digest
                || hash(&saved_bytes) != diff_digest
                || review_id != expected_rid
            {
                return Err(io::Error::other("review superseded or mismatched"));
            }
        }
        if review {
            info.action = "review";
            info.patch = Some(patch.clone());
            info.saved = existing.clone();
            info.review_id = Some(review_id.clone());
        }
        let (tx_id, tx_dir) = if accept && !originals.is_empty() {
            let (id, d) = create_exclusive_tx_dir(&dir, &[])?;
            write_durable_tx_backup(&d, &originals)?;
            (id, Some(d))
        } else {
            (unique_tx_id(), None)
        };
        let mut installed: Vec<InstalledFile> = vec![];
        let result = (|| {
            if self.live(root)? != live
                || snapshot_workspace_inputs(root, self.pin.unit())? != live_ws
                || snapshot_stories(root, owner)? != self.story_hashes
            {
                return Err(io::Error::other("conflict"));
            }
            for path in if accept { &existing } else { &new } {
                let entry = install(ws, &tx_id, path, &self.outputs[path], self.before.get(path))?;
                installed.push(entry);
            }
            let expected_ws = self.expected_workspace_inputs(!review);
            if self.live(root)? != self.expected(!review)
                || snapshot_workspace_inputs(root, self.pin.unit())? != expected_ws
                || snapshot_stories(root, owner)? != self.story_hashes
            {
                return Err(io::Error::other("conflict"));
            }
            // Verify no open-descriptor concurrent developer write landed on any displaced
            // original inode between exchange and commit (P0-6).
            for entry in &installed {
                if let Some(bak) = entry.displaced_backup.as_deref() {
                    if let Some(expected_old) = self.before.get(&entry.rel) {
                        if !displaced_backup_intact(bak, expected_old)? {
                            return Err(io::Error::other(format!(
                                "conflict: concurrent open-descriptor write preserved at {}",
                                bak.display()
                            )));
                        }
                    }
                }
            }
            if review {
                let live_snap = self
                    .pin
                    .unit()
                    .capture(root)
                    .map_err(|_| io::Error::other("conflict"))?;
                // Snapshot prior review metadata so failure at save OR ws.invalidate restores BOTH (P1-11).
                let prev_diff = fs::read(&patch).ok();
                let prev_pending = fs::read(&pending).ok();
                let restore_review_meta = |prev_d: &Option<Vec<u8>>, prev_p: &Option<Vec<u8>>| {
                    let mut errs = Vec::new();
                    match prev_d {
                        Some(bytes) => {
                            if let Err(e) = write_bytes_atomic(&patch, bytes) {
                                errs.push(format!("restore diff: {e}"));
                            }
                        }
                        None => {
                            if patch.exists() {
                                if let Err(e) = fs::remove_file(&patch) {
                                    errs.push(format!("remove diff: {e}"));
                                }
                            }
                        }
                    }
                    match prev_p {
                        Some(bytes) => {
                            if let Err(e) = write_bytes_atomic(&pending, bytes) {
                                errs.push(format!("restore candidate: {e}"));
                            }
                        }
                        None => {
                            if pending.exists() {
                                if let Err(e) = fs::remove_file(&pending) {
                                    errs.push(format!("remove candidate: {e}"));
                                }
                            }
                        }
                    }
                    errs
                };
                write_bytes_atomic(&patch, unified.as_bytes())?;
                let meta_and_inv = save(
                    &pending,
                    &serde_json::json!({
                        "live": live_snap,
                        "candidate": self,
                        "diff_hash": diff_digest,
                        "review_id": review_id,
                    }),
                )
                .and_then(|()| ws.invalidate(&[owner.into()]));
                if let Err(err) = meta_and_inv {
                    let restore_errs = restore_review_meta(&prev_diff, &prev_pending);
                    if !restore_errs.is_empty() {
                        return Err(io::Error::other(format!(
                            "{err}; review metadata restore failed ({})",
                            restore_errs.join("; ")
                        )));
                    }
                    return Err(err);
                }
            } else {
                // Derive the receipt context digest strictly from the exact verified snapshot
                // (never re-scanning disk after checks, so unverified edits can never be certified).
                let verified_ctx = context_digest_from(
                    &expected_ws,
                    &self.story_hashes,
                    root,
                    Some(&self.binding),
                )?;
                let bound = ws.rebound(owner, self.binding.clone())?;
                bound.record_pass_with_context(
                    owner,
                    &self.pin,
                    Origin::LocalPddBuild,
                    verified_ctx,
                )?;
                if pending.exists() {
                    let _ = fs::remove_file(&pending);
                    let _ = fs::remove_file(&patch);
                }
            }
            Ok::<_, io::Error>(())
        })();
        if let Err(e) = result {
            let rollback_tx_id = create_exclusive_tx_dir(ws.state_dir(), &["displaced", ws.id()])
                .map(|(id, _)| id)
                .unwrap_or_else(|_| format!("rb-{}", unique_tx_id()));
            let mut rollback_errors = Vec::new();
            for entry in installed.iter().rev() {
                if originals.contains_key(&entry.rel) {
                    let expected_old = self
                        .before
                        .get(&entry.rel)
                        .map(String::as_str)
                        .unwrap_or("");
                    if let Err(rb_err) =
                        rollback_existing_file(ws, &rollback_tx_id, entry, expected_old)
                    {
                        rollback_errors.push(format!("{}: {rb_err}", entry.rel));
                    }
                } else {
                    #[cfg(any(target_os = "linux", target_os = "macos"))]
                    if let Err(rb_err) = atomic_fs::rollback_new_file(
                        ws,
                        &rollback_tx_id,
                        &entry.rel,
                        &entry.ours_hash,
                        entry.ours_inode,
                    ) {
                        rollback_errors.push(format!("{}: {rb_err}", entry.rel));
                    }
                    #[cfg(target_os = "windows")]
                    if let Err(rb_err) = windows_fs::rollback_new_file(
                        ws,
                        &rollback_tx_id,
                        &entry.rel,
                        &root.join(&entry.rel),
                        &entry.ours_hash,
                    ) {
                        rollback_errors.push(format!("{}: {rb_err}", entry.rel));
                    }
                    #[cfg(not(any(
                        target_os = "linux",
                        target_os = "macos",
                        target_os = "windows"
                    )))]
                    rollback_errors.push(format!("{}: rollback unsupported", entry.rel));
                }
            }
            if !rollback_errors.is_empty() {
                let tx_note = tx_dir
                    .as_ref()
                    .map(|d| d.display().to_string())
                    .unwrap_or_else(|| dir.display().to_string());
                return Err(io::Error::other(format!(
                    "{e}; rollback failed ({}); durable originals preserved at {tx_note}",
                    rollback_errors.join("; "),
                )));
            }
            if let Some(d) = tx_dir.as_ref() {
                if d.exists() {
                    let _ = fs::remove_dir_all(d);
                }
            }
            return Err(e);
        }
        // Transaction fully committed: NEVER unlink displaced original inodes during publication
        // (an already-open writable developer file descriptor could write after any hash check).
        // Atomically rename each displaced inode into durable recovery storage outside Git using
        // kernel NOREPLACE semantics so late writes to open descriptors are preserved on disk (P0-1, P0-2).
        let mut retention_failed = false;
        let retain_tx_id = create_exclusive_tx_dir(ws.state_dir(), &["displaced", ws.id()])
            .map(|(id, _)| id)
            .unwrap_or_else(|_| tx_id.clone());
        for entry in &installed {
            if let Some(bak) = entry.displaced_backup.as_deref() {
                if let Some(expected_old) = self.before.get(&entry.rel) {
                    if retain_displaced_backup(ws, &retain_tx_id, &entry.rel, bak, expected_old)
                        .is_err()
                    {
                        retention_failed = true;
                    }
                }
            }
        }
        if retention_failed {
            // P2-3: Surface where preserved recovery backups remain if moving displaced originals failed.
            if let Some(d) = tx_dir.as_ref() {
                eprintln!(
                    "pdd: warning: failed to archive one or more displaced originals; durable recovery backups remain at {}",
                    d.display()
                );
            } else {
                eprintln!(
                    "pdd: warning: failed to archive one or more displaced originals; check sibling .pdd-tmp-* files and {}",
                    ws.state_dir().join("displaced").join(ws.id()).display()
                );
            }
        } else if let Some(d) = tx_dir.as_ref() {
            if d.exists() {
                let _ = fs::remove_dir_all(d);
            }
        }
        info.written = new;
        if accept {
            info.written.extend(existing);
        }
        Ok(info)
    }
}

pub fn accept_pending_patch(
    ws: &Workspace,
    owner: &str,
    expected_review_id: &str,
) -> io::Result<ResultInfo> {
    if expected_review_id.is_empty() {
        return Err(io::Error::other("review id required"));
    }
    let pending = read::<Pending>(&patch_dir(ws, owner)?.join("candidate.json"))?
        .ok_or_else(|| io::Error::other("no pending patch"))?;
    if pending.review_id.as_deref() != Some(expected_review_id) {
        return Err(io::Error::other("review superseded or mismatched"));
    }
    let mut candidate = pending.candidate;
    if !candidate.pin.unit().has_owner() || candidate.pin.unit().owner() != owner {
        return Err(io::Error::other("wrong patch"));
    }
    candidate.narrow();
    candidate.publish(ws, Some(expected_review_id))
}

/// Read the currently pending immutable `review_id` for `owner`, if any.
pub fn pending_review_id(ws: &Workspace, owner: &str) -> io::Result<Option<String>> {
    Ok(read::<Pending>(&patch_dir(ws, owner)?.join("candidate.json"))?.and_then(|p| p.review_id))
}

#[cfg(target_os = "windows")]
fn raw_hash(root: &Path, path: &str) -> Option<String> {
    file_hash(root, path).ok().flatten()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn secret_files_are_excluded_and_cargo_config_is_tracked_as_workspace_input() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("src");
        let dst = tmp.path().join("dst");
        fs::create_dir_all(src.join("prompts")).unwrap();
        fs::create_dir_all(src.join("nested")).unwrap();
        fs::create_dir_all(src.join(".ssh")).unwrap();
        fs::create_dir_all(src.join(".cargo")).unwrap();
        fs::create_dir_all(&dst).unwrap();

        fs::write(src.join("prompts/a.prompt.md"), "# A\n").unwrap();
        fs::write(src.join("ok.rs"), "pub fn ok() {}\n").unwrap();
        fs::write(src.join(".cargo/config.toml"), "[net]\noffline = true\n").unwrap();
        fs::write(src.join(".cargo/credentials.toml"), "token = \"secret\"\n").unwrap();
        for secret in [
            ".env",
            ".env.local",
            ".env.production",
            ".npmrc",
            ".netrc",
            ".pypirc",
            "server.pem",
            "private.key",
            "id_rsa",
            "id_ed25519",
            "id_ed25519.pub",
            ".ssh/id_rsa",
            "nested/.env",
            "nested/credentials.json",
        ] {
            fs::write(src.join(secret), "TOP_SECRET").unwrap();
        }
        let unit = Unit::new(
            Some("prompts/a.prompt.md".into()),
            Default::default(),
            Default::default(),
            Default::default(),
        );
        copy_workspace(&src, &dst, &unit).unwrap();
        assert!(dst.join("prompts/a.prompt.md").is_file());
        assert!(dst.join("ok.rs").is_file());
        assert!(dst.join(".cargo/config.toml").is_file());
        assert!(!dst.join(".cargo/credentials.toml").exists());
        let snap = snapshot_workspace_inputs(&dst, &unit).unwrap();
        assert!(snap.contains_key(".cargo/config.toml"), "{snap:?}");
        for secret in [
            ".env",
            ".env.local",
            ".env.production",
            ".npmrc",
            ".netrc",
            ".pypirc",
            "server.pem",
            "private.key",
            "id_rsa",
            "id_ed25519",
            "id_ed25519.pub",
            ".ssh/id_rsa",
            "nested/.env",
            "nested/credentials.json",
        ] {
            assert!(
                !dst.join(secret).exists(),
                "secret leaked into copy: {secret}"
            );
        }
        // Source code under tests/ is NOT treated as a Story/scenario definition.
        assert!(!is_story_or_scenario_path("tests/add.py"));
        assert!(is_story_or_scenario_path("tests/add.json"));
        assert!(is_story_or_scenario_path("user_stories/add.md"));

        // P0-2: Ordinary app config/data files are BOTH copied and tracked; docs/notes are neither.
        fs::write(src.join("appsettings.json"), "{\"mode\":\"prod\"}\n").unwrap();
        fs::create_dir_all(src.join("src")).unwrap();
        fs::write(src.join("src/rates.json"), "{\"tax\":0.08}\n").unwrap();
        fs::write(src.join("README.md"), "# Docs\n").unwrap();
        fs::write(src.join("notes.txt"), "scratch\n").unwrap();
        let dst2 = tmp.path().join("dst2");
        fs::create_dir_all(&dst2).unwrap();
        copy_workspace(&src, &dst2, &unit).unwrap();
        let ws2 = snapshot_workspace_inputs(&src, &unit).unwrap();
        assert!(dst2.join("appsettings.json").is_file() && ws2.contains_key("appsettings.json"));
        assert!(dst2.join("src/rates.json").is_file() && ws2.contains_key("src/rates.json"));
        assert!(!dst2.join("README.md").exists() && !ws2.contains_key("README.md"));
        assert!(!dst2.join("notes.txt").exists() && !ws2.contains_key("notes.txt"));
    }

    #[test]
    fn pure_rust_unified_diff_matches_standard_format() {
        let single = diff("prompts/add.prompt.md", "1\n", "2\n").unwrap();
        assert_eq!(
            single,
            "--- a/prompts/add.prompt.md\n+++ b/prompts/add.prompt.md\n@@ -1 +1 @@\n-1\n+2\n"
        );
        let multi = diff("src/lib.rs", "a\nb\nc\nd\ne\n", "a\nb\nX\nd\ne\nf\n").unwrap();
        assert!(multi.contains("--- a/src/lib.rs\n+++ b/src/lib.rs\n"));
        assert!(multi.contains("-c\n+X\n"));
        assert!(multi.contains("+f\n"));
        let no_nl = diff("pdd.json", "{}", "{\"ok\":true}").unwrap();
        assert!(no_nl.contains("\\ No newline at end of file\n"));
        assert_eq!(diff("same.rs", "ok\n", "ok\n").unwrap(), "");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn atomic_install_recovery_and_staged_rollback_preserve_concurrent_developer_saves() {
        use std::{
            ffi::CString,
            os::{fd::AsRawFd, unix::ffi::OsStrExt},
        };

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let rb_state = tempfile::tempdir().unwrap();
        let rb_ws = Workspace::at(root, rb_state.path(), BTreeMap::new()).unwrap();
        fs::create_dir_all(root.join("src")).unwrap();

        // New file install returns inode; unmodified file rolls back cleanly while retaining the
        // displaced inode so late writes through an already-open FD are NEVER lost (P0-2).
        let test_tx = unique_tx_id();
        let entry1 = install(&rb_ws, &test_tx, "src/new.rs", "generated", None).unwrap();
        let inode = entry1.ours_inode.expect("inode");
        assert_eq!(
            fs::read_to_string(root.join("src/new.rs")).unwrap(),
            "generated"
        );
        let mut late_new_fd = fs::OpenOptions::new()
            .write(true)
            .open(root.join("src/new.rs"))
            .unwrap();
        let rb_tx_1 = format!("rb-test-{}", unique_tx_id());
        atomic_fs::rollback_new_file(
            &rb_ws,
            &rb_tx_1,
            "src/new.rs",
            &hash("generated"),
            Some(inode),
        )
        .unwrap();
        assert!(!root.join("src/new.rs").exists());
        use std::io::Seek as _;
        late_new_fd.rewind().unwrap();
        late_new_fd.set_len(0).unwrap();
        late_new_fd
            .write_all(b"late-edit-across-rollback-new")
            .unwrap();
        late_new_fd.sync_all().unwrap();
        drop(late_new_fd);
        let displaced_new_dir = rb_ws
            .state_dir()
            .join("displaced")
            .join(rb_ws.id())
            .join(&rb_tx_1);
        let retained_new_contents: Vec<String> = fs::read_dir(&displaced_new_dir)
            .unwrap()
            .flatten()
            .filter(|e| e.path().extension().and_then(|s| s.to_str()) == Some("orig"))
            .map(|e| fs::read_to_string(e.path()).unwrap())
            .collect();
        assert!(
            retained_new_contents.iter().any(|s| s == "late-edit-across-rollback-new"),
            "P0-2: open-FD write after rollback_new_file must survive in displaced recovery storage: {retained_new_contents:?}"
        );

        // If developer overwrites the newly installed file before rollback, rollback preserves it!
        let entry2 = install(&rb_ws, &test_tx, "src/edited.rs", "generated", None).unwrap();
        let inode2 = entry2.ours_inode.expect("inode");
        fs::write(root.join("src/edited.rs"), "developer save").unwrap();
        atomic_fs::rollback_new_file(
            &rb_ws,
            &format!("rb-test-{}", unique_tx_id()),
            "src/edited.rs",
            &hash("generated"),
            Some(inode2),
        )
        .unwrap();
        assert_eq!(
            fs::read_to_string(root.join("src/edited.rs")).unwrap(),
            "developer save"
        );

        // Existing file atomic exchange keeps displaced backup alive until commit, and
        // rollback_existing_file restores the original atomically AND retains the swapped-out
        // inode so late open-FD writes survive (P0-2)!
        let old_hash = hash("developer save");
        assert!(install(
            &rb_ws,
            &test_tx,
            "src/edited.rs",
            "v2",
            Some(&hash("stale"))
        )
        .is_err());
        assert_eq!(
            fs::read_to_string(root.join("src/edited.rs")).unwrap(),
            "developer save"
        );
        let replaced = install(&rb_ws, &test_tx, "src/edited.rs", "v2", Some(&old_hash)).unwrap();
        assert_eq!(
            fs::read_to_string(root.join("src/edited.rs")).unwrap(),
            "v2"
        );
        let mut late_existing_fd = fs::OpenOptions::new()
            .write(true)
            .open(root.join("src/edited.rs"))
            .unwrap();
        let bak = replaced
            .displaced_backup
            .as_ref()
            .expect("kept displaced backup");
        assert_eq!(fs::read_to_string(bak).unwrap(), "developer save");
        let rb_tx_2 = format!("rb-test-{}", unique_tx_id());
        rollback_existing_file(&rb_ws, &rb_tx_2, &replaced, &old_hash).unwrap();
        assert_eq!(
            fs::read_to_string(root.join("src/edited.rs")).unwrap(),
            "developer save"
        );
        assert!(!bak.exists());
        late_existing_fd.rewind().unwrap();
        late_existing_fd.set_len(0).unwrap();
        late_existing_fd
            .write_all(b"late-edit-across-rollback-existing")
            .unwrap();
        late_existing_fd.sync_all().unwrap();
        drop(late_existing_fd);
        let displaced_existing_dir = rb_ws
            .state_dir()
            .join("displaced")
            .join(rb_ws.id())
            .join(&rb_tx_2);
        let retained_existing_contents: Vec<String> = fs::read_dir(&displaced_existing_dir)
            .unwrap()
            .flatten()
            .filter(|e| e.path().extension().and_then(|s| s.to_str()) == Some("orig"))
            .map(|e| fs::read_to_string(e.path()).unwrap())
            .collect();
        assert!(
            retained_existing_contents.iter().any(|s| s == "late-edit-across-rollback-existing"),
            "P0-2: open-FD write after rollback_existing_file must survive in displaced recovery storage: {retained_existing_contents:?}"
        );

        // P0 #1 regression: inject a SECOND developer save between recovery check and recovery
        // exchange; recover_displaced_exchange MUST return false so the newer save in `tmp_c`
        // is preserved (`tmp.keep()`) and NEVER deleted by NamedTempFile::drop!
        let target_path = root.join("src/race.rs");
        fs::write(&target_path, "dev-save-1").unwrap();
        let mut staged = NamedTempFile::new_in(root.join("src")).unwrap();
        staged.write_all(b"generated-v2").unwrap();
        staged.as_file().sync_all().unwrap();
        let ours_inode = atomic_fs::stat_fd(staged.as_file().as_raw_fd()).unwrap();
        let (parent_fd, target_c) = atomic_fs::open_verified_parent(root, "src/race.rs").unwrap();
        let tmp_c = CString::new(staged.path().file_name().unwrap().as_bytes()).unwrap();
        // Initial exchange puts generated-v2 at target and dev-save-1 at tmp_c.
        atomic_fs::atomic_exchange_at(parent_fd.as_raw_fd(), &tmp_c, &target_c).unwrap();
        let second_save = || {
            let mut replacement = NamedTempFile::new_in(root.join("src")).unwrap();
            replacement.write_all(b"dev-save-2-newer").unwrap();
            replacement.persist(&target_path).unwrap();
        };
        let safe_to_drop = atomic_fs::recover_displaced_exchange(
            parent_fd.as_raw_fd(),
            &tmp_c,
            &target_c,
            &hash("generated-v2"),
            ours_inode,
            Some(&second_save),
        );
        assert!(
            !safe_to_drop,
            "second concurrent developer save displaced into tmp_c MUST NOT be unlinked"
        );
        let preserved = staged.keep().unwrap().1;
        assert_eq!(fs::read_to_string(&target_path).unwrap(), "dev-save-1");
        assert_eq!(fs::read_to_string(&preserved).unwrap(), "dev-save-2-newer");

        // P0-6 regression: an already-open writable descriptor writing to the original inode
        // AFTER atomic exchange MUST be detected and preserved, never deleted by cleanup!
        let open_fd_path = root.join("src/open_fd.rs");
        fs::write(&open_fd_path, "baseline-v1").unwrap();
        let mut open_writer = fs::OpenOptions::new()
            .write(true)
            .open(&open_fd_path)
            .unwrap();
        let installed_entry = install(
            &rb_ws,
            &test_tx,
            "src/open_fd.rs",
            "generated-v2",
            Some(&hash("baseline-v1")),
        )
        .unwrap();
        let displaced = installed_entry
            .displaced_backup
            .as_ref()
            .expect("kept displaced backup");
        assert!(displaced_backup_intact(displaced, &hash("baseline-v1")).unwrap());
        open_writer.rewind().unwrap();
        open_writer.set_len(0).unwrap();
        open_writer.write_all(b"concurrent-open-fd-save").unwrap();
        open_writer.sync_all().unwrap();
        drop(open_writer);
        assert!(
            !displaced_backup_intact(displaced, &hash("baseline-v1")).unwrap(),
            "open-descriptor modification MUST be detected before commit"
        );
        let state_tmp = tempfile::tempdir().unwrap();
        let ws = Workspace::at(root, state_tmp.path(), BTreeMap::new()).unwrap();
        let retained = retain_displaced_backup(
            &ws,
            "tx-test",
            "src/open_fd.rs",
            displaced,
            &hash("baseline-v1"),
        )
        .unwrap();
        assert_eq!(
            fs::read_to_string(&retained).unwrap(),
            "concurrent-open-fd-save"
        );

        // P0-1 regression: even if the exact same (ws, tx_id, rel) is retained twice (simulating
        // PID reuse across restarts), unique per-entry stems + NOREPLACE rename NEVER overwrite
        // an earlier retained developer edit!
        let second_bak = root.join("src/.pdd-tmp-second");
        fs::write(&second_bak, "second-displaced-edit").unwrap();
        let retained2 = retain_displaced_backup(
            &ws,
            "tx-test",
            "src/open_fd.rs",
            &second_bak,
            &hash("baseline-v1"),
        )
        .unwrap();
        assert_ne!(
            retained, retained2,
            "retained backup paths must be globally unique"
        );
        assert_eq!(
            fs::read_to_string(&retained).unwrap(),
            "concurrent-open-fd-save",
            "earlier retained edit must NEVER be overwritten"
        );
        assert_eq!(
            fs::read_to_string(&retained2).unwrap(),
            "second-displaced-edit"
        );
        assert_ne!(unique_tx_id(), unique_tx_id());

        // P0-1: Aged displaced backup MUST NOT be pruned while an editor still holds an open FD,
        // and on Linux is pruned cleanly once all other FDs close!
        let aged_file = tmp.path().join("aged.orig");
        let now_s = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs();
        let aged_at = now_s.saturating_sub(48 * 3600);
        let aged_meta = RetainedDisplacedMeta {
            rel: "src/aged.rs".into(),
            expected_old_hash: hash("old-baseline"),
            retained_at: aged_at,
        };
        #[cfg(unix)]
        {
            use std::io::{BufRead, BufReader};
            use std::process::{Command, Stdio};

            // Create and hold the writer FD in an isolated child process so sibling test threads
            // calling `fork()` can never inherit the descriptor and keep `F_SETLEASE` busy past drop.
            let mut holder = Command::new("python3")
                .args([
                    "-u",
                    "-c",
                    "import os, sys; p, ts = sys.argv[1], int(sys.argv[2]); f = open(p, 'wb'); f.write(b'old-baseline'); f.flush(); os.utime(p, (ts, ts)); print('READY', flush=True); sys.stdin.read(); f.close()",
                    aged_file.to_str().unwrap(),
                    &aged_at.to_string(),
                ])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .expect("spawn fd holder child");
            let mut reader = BufReader::new(holder.stdout.take().unwrap());
            let mut ready = String::new();
            reader.read_line(&mut ready).unwrap();
            assert_eq!(ready.trim(), "READY");
            assert!(
                !try_prune_exclusively_if_intact(&aged_file, &aged_meta, now_s),
                "P0-1: pruning MUST refuse to unlink while another open writer FD exists"
            );
            assert!(aged_file.exists());
            drop(holder.stdin.take());
            let status = holder.wait().unwrap();
            assert!(status.success(), "fd holder child exited with {status}");
            #[cfg(target_os = "linux")]
            {
                assert!(
                    try_prune_exclusively_if_intact(&aged_file, &aged_meta, now_s),
                    "once all other FDs close on Linux, exclusive F_SETLEASE prune succeeds"
                );
                assert!(!aged_file.exists());
            }
        }
        #[cfg(not(unix))]
        {
            fs::write(&aged_file, "old-baseline").unwrap();
            let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(48 * 3600);
            fs::File::open(&aged_file)
                .unwrap()
                .set_modified(old_time)
                .unwrap();
            let held_writer = fs::OpenOptions::new().write(true).open(&aged_file).unwrap();
            assert!(
                !try_prune_exclusively_if_intact(&aged_file, &aged_meta, now_s),
                "P0-1: pruning MUST refuse to unlink while another open writer FD exists"
            );
            assert!(aged_file.exists());
            drop(held_writer);
        }

        // P0-4: Expanded credential-bearing files are recognized as secrets.
        for extra_secret in [
            "application_default_credentials.json",
            ".dev.vars",
            "auth.json",
            "NuGet.Config",
            "prod.tfvars",
            "service-account-prod.json",
        ] {
            assert!(
                is_secret_path(extra_secret),
                "{extra_secret} must be treated as secret"
            );
        }
    }
}

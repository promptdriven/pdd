// Prompt: prompts/cli/status.prompt.md

//! Git-only mechanical prompt↔code staleness detection.
//!
//! Compares Git commit recency and uncommitted working-tree state for every bound
//! `(prompt, code)` pair without creating or reading any lockfiles or header hashes.

use crate::graph::facts::{extract_bound_modules, is_fixture_dir};
use crate::ownership::{
    header_entries, header_entries_bytes, is_test_owned_path, is_test_prompt_path, HEAD_LIMIT,
    PROMPT_BINDINGS_LIMIT,
};
use pdd_infra::fs_safe::{read_safe_head_utf8, read_safe_utf8};
use pdd_infra::git::split_null_tokens;
use pdd_infra::path::{is_canonical_repo_path, is_secret_path};
use regex::Regex;
use serde::Serialize;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

const COMMIT_MARKER: &str = "__PDD_COMMIT__";
const MAX_LOG_COMMITS: usize = 5000;
const MAX_PATHSPEC_BYTES: usize = 16_000;
const SHORT_SHA_LEN: usize = 7;
pub const WORKING_TREE_COMMIT: &str = "working-tree";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum StaleDirection {
    PromptNewerThanCode,
    CodeNewerThanPrompt,
}

impl StaleDirection {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::PromptNewerThanCode => "prompt-newer-than-code",
            Self::CodeNewerThanPrompt => "code-newer-than-prompt",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StalePair {
    pub prompt: String,
    pub code: String,
    pub direction: String,
    pub prompt_commit: Option<String>,
    pub code_commit: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct StaleReport {
    pub checked_pairs: usize,
    pub stale: Vec<StalePair>,
}

fn git_safe_command(root: &Path) -> Command {
    let mut cmd = Command::new("git");
    cmd.args([
        "--no-optional-locks",
        "-c",
        "core.hooksPath=/dev/null",
        "-c",
        "core.quotePath=false",
    ])
    .current_dir(root)
    .env("GIT_OPTIONAL_LOCKS", "0")
    .env("LC_ALL", "C")
    .env("LANGUAGE", "C")
    .stdin(Stdio::null());
    cmd
}

/// Returns `true` when `root` is inside a Git repository with a valid `HEAD` commit.
pub fn has_git_head(root: &Path) -> bool {
    git_safe_command(root)
        .args(["rev-parse", "--verify", "HEAD"])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn is_example_dir(p: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)examples(?:/|$)").expect("valid regex"))
        .is_match(p)
}

fn binary_or_non_code_ext() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\.(?:mdx?|rst|txt|json|jsonl|ndjson|ya?ml|toml|ini|cfg|conf|lock|lockb|csv|tsv|svg|png|jpe?g|gif|webp|avif|ico|bmp|pdf|zip|gz|tar|tgz|7z|rar|woff2?|ttf|otf|eot|mp3|mp4|mov|wav|ogg|webm|exe|dll|so|dylib|a|o|obj|class|jar|pyc|pyo|wasm|bin|dat|sqlite|db)$")
            .expect("valid regex")
    })
}

fn is_eligible_bound_code_file(p: &str) -> bool {
    static NON_CODE: OnceLock<Regex> = OnceLock::new();
    let non_code = NON_CODE
        .get_or_init(|| Regex::new(r"(?i)^(?:user_stories|docs?|\.github)/").expect("valid regex"));
    is_canonical_repo_path(p)
        && !is_secret_path(p)
        && !binary_or_non_code_ext().is_match(p)
        && !p.ends_with(".prompt.md")
        && !is_test_owned_path(p)
        && !is_fixture_dir(p)
        && !is_example_dir(p)
        && !non_code.is_match(p)
}

fn is_valid_prompt_file(p: &str) -> bool {
    is_canonical_repo_path(p)
        && !is_secret_path(p)
        && p.ends_with(".prompt.md")
        && !is_test_prompt_path(p)
        && !is_fixture_dir(p)
        && !is_example_dir(p)
}

fn short_sha(sha: &str) -> String {
    let end = sha.len().min(SHORT_SHA_LEN);
    sha[..end].to_string()
}

/// Collect repository-relative paths with staged, unstaged, or untracked working-tree changes.
fn collect_dirty_paths(root: &Path) -> HashSet<String> {
    let mut dirty = HashSet::new();
    let Ok(out) = git_safe_command(root)
        .args(["status", "--porcelain=v1", "-z", "--untracked-files=all"])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output()
    else {
        return dirty;
    };
    if !out.status.success() {
        return dirty;
    }
    let mut tokens = out.stdout.split(|&b| b == 0);
    while let Some(raw) = tokens.next() {
        if raw.len() < 4 || raw[2] != b' ' {
            continue;
        }
        let x = raw[0];
        let y = raw[1];
        let path = String::from_utf8_lossy(&raw[3..]);
        let clean = path.strip_prefix("./").unwrap_or(&path);
        if !clean.is_empty() {
            dirty.insert(clean.to_string());
        }
        // Renames and copies emit a second NUL-delimited original path token.
        if matches!(x, b'R' | b'C') || matches!(y, b'R' | b'C') {
            let _ = tokens.next();
        }
    }
    dirty
}

/// Walk Git commit history in topological/recency order (index 0 = most recent) and record
/// the latest `(commit_index, full_sha)` that touched each requested clean path.
fn collect_last_commit_order(
    root: &Path,
    needed_paths: &HashSet<String>,
) -> HashMap<String, (usize, String)> {
    let mut last_touch: HashMap<String, (usize, String)> = HashMap::new();
    if needed_paths.is_empty() {
        return last_touch;
    }

    let mut sorted_paths: Vec<&str> = needed_paths.iter().map(String::as_str).collect();
    sorted_paths.sort_unstable();
    let total_path_bytes: usize = sorted_paths.iter().map(|p| p.len() + 1).sum();

    let mut cmd = git_safe_command(root);
    cmd.args([
        "log",
        "--topo-order",
        "--full-history",
        "-c",
        "--no-renames",
        &format!("--format={COMMIT_MARKER}%H"),
        "--name-only",
        "-n",
        &MAX_LOG_COMMITS.to_string(),
    ]);
    if total_path_bytes <= MAX_PATHSPEC_BYTES {
        cmd.arg("--");
        for path in &sorted_paths {
            cmd.arg(path);
        }
    }
    cmd.stdout(Stdio::piped()).stderr(Stdio::null());

    let Ok(mut child) = cmd.spawn() else {
        return last_touch;
    };
    let Some(stdout) = child.stdout.take() else {
        let _ = child.wait();
        return last_touch;
    };

    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    let mut commit_idx: Option<usize> = None;
    let mut current_sha = String::new();
    let mut stopped_early = false;

    loop {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            continue;
        }
        if let Some(sha) = trimmed.strip_prefix(COMMIT_MARKER) {
            let clean_sha = sha.trim();
            if clean_sha != current_sha {
                commit_idx = Some(commit_idx.map_or(0, |n| n + 1));
                current_sha.clear();
                current_sha.push_str(clean_sha);
            }
            continue;
        }
        if let Some(idx) = commit_idx {
            if needed_paths.contains(trimmed) && !last_touch.contains_key(trimmed) {
                last_touch.insert(trimmed.to_string(), (idx, current_sha.clone()));
                if last_touch.len() == needed_paths.len() {
                    stopped_early = true;
                    break;
                }
            }
        }
    }

    drop(reader);
    if stopped_early {
        let _ = child.kill();
    }
    let _ = child.wait();
    last_touch
}

/// Evaluate Git commit-history and working-tree staleness for explicit `(prompt, code)` pairs.
///
/// Fails open with an empty report when `root` is not a Git repository or `HEAD` is unborn.
pub fn evaluate_git_staleness(root: &Path, pairs: &[(String, String)]) -> StaleReport {
    evaluate_git_staleness_with_options(root, pairs, true)
}

/// Evaluate Git staleness for explicit `(prompt, code)` pairs.
///
/// When `include_working_tree` is `false`, only committed Git history is compared (keeping
/// uncommitted Prompt Space edits noise-free in `pdd lint`). Fails open with an empty report
/// when `root` is not a Git repository or `HEAD` is unborn.
pub fn evaluate_git_staleness_with_options(
    root: &Path,
    pairs: &[(String, String)],
    include_working_tree: bool,
) -> StaleReport {
    let unique_pairs: BTreeSet<(String, String)> = pairs
        .iter()
        .filter(|(p, c)| is_canonical_repo_path(p) && is_canonical_repo_path(c))
        .cloned()
        .collect();
    if unique_pairs.is_empty() || !has_git_head(root) {
        return StaleReport::default();
    }

    let dirty_paths = if include_working_tree {
        collect_dirty_paths(root)
    } else {
        HashSet::new()
    };

    let mut needed_clean_paths: HashSet<String> = HashSet::new();
    for (prompt, code) in &unique_pairs {
        let p_dirty = dirty_paths.contains(prompt);
        let c_dirty = dirty_paths.contains(code);
        if p_dirty && c_dirty {
            continue;
        }
        if !p_dirty {
            needed_clean_paths.insert(prompt.clone());
        }
        if !c_dirty {
            needed_clean_paths.insert(code.clone());
        }
    }

    let last_touch = collect_last_commit_order(root, &needed_clean_paths);

    // For multi-file prompts, if at least one owned code file was updated together with
    // (or more recently than) the prompt, untouched sibling files under the same prompt
    // are not falsely flagged as `prompt-newer-than-code`.
    let mut prompt_has_synced_code: HashSet<&str> = HashSet::new();
    for (prompt, code) in &unique_pairs {
        let p_dirty = dirty_paths.contains(prompt);
        let c_dirty = dirty_paths.contains(code);
        let code_at_least_as_recent = if p_dirty {
            c_dirty
        } else if c_dirty {
            true
        } else {
            match (last_touch.get(prompt), last_touch.get(code)) {
                (Some((p_idx, p_sha)), Some((c_idx, c_sha))) => c_idx <= p_idx || c_sha == p_sha,
                (None, _) => true,
                (Some(_), None) => false,
            }
        };
        if code_at_least_as_recent {
            prompt_has_synced_code.insert(prompt.as_str());
        }
    }

    let mut stale = Vec::new();

    for (prompt, code) in &unique_pairs {
        let p_dirty = dirty_paths.contains(prompt);
        let c_dirty = dirty_paths.contains(code);

        if p_dirty && c_dirty {
            continue;
        }
        if p_dirty {
            if !prompt_has_synced_code.contains(prompt.as_str()) {
                let code_commit = last_touch.get(code).map(|(_, sha)| short_sha(sha));
                stale.push(StalePair {
                    prompt: prompt.clone(),
                    code: code.clone(),
                    direction: StaleDirection::PromptNewerThanCode.as_str().to_string(),
                    prompt_commit: Some(WORKING_TREE_COMMIT.to_string()),
                    code_commit,
                });
            }
            continue;
        }
        if c_dirty {
            let prompt_commit = last_touch.get(prompt).map(|(_, sha)| short_sha(sha));
            stale.push(StalePair {
                prompt: prompt.clone(),
                code: code.clone(),
                direction: StaleDirection::CodeNewerThanPrompt.as_str().to_string(),
                prompt_commit,
                code_commit: Some(WORKING_TREE_COMMIT.to_string()),
            });
            continue;
        }

        match (last_touch.get(prompt), last_touch.get(code)) {
            (Some((p_idx, p_sha)), Some((c_idx, c_sha))) => {
                if p_idx == c_idx || p_sha == c_sha {
                    continue;
                }
                if p_idx < c_idx {
                    if !prompt_has_synced_code.contains(prompt.as_str()) {
                        stale.push(StalePair {
                            prompt: prompt.clone(),
                            code: code.clone(),
                            direction: StaleDirection::PromptNewerThanCode.as_str().to_string(),
                            prompt_commit: Some(short_sha(p_sha)),
                            code_commit: Some(short_sha(c_sha)),
                        });
                    }
                } else {
                    stale.push(StalePair {
                        prompt: prompt.clone(),
                        code: code.clone(),
                        direction: StaleDirection::CodeNewerThanPrompt.as_str().to_string(),
                        prompt_commit: Some(short_sha(p_sha)),
                        code_commit: Some(short_sha(c_sha)),
                    });
                }
            }
            (Some((_, p_sha)), None) => {
                if !prompt_has_synced_code.contains(prompt.as_str()) {
                    stale.push(StalePair {
                        prompt: prompt.clone(),
                        code: code.clone(),
                        direction: StaleDirection::PromptNewerThanCode.as_str().to_string(),
                        prompt_commit: Some(short_sha(p_sha)),
                        code_commit: None,
                    });
                }
            }
            (None, Some((_, c_sha))) => {
                stale.push(StalePair {
                    prompt: prompt.clone(),
                    code: code.clone(),
                    direction: StaleDirection::CodeNewerThanPrompt.as_str().to_string(),
                    prompt_commit: None,
                    code_commit: Some(short_sha(c_sha)),
                });
            }
            (None, None) => {}
        }
    }

    StaleReport {
        checked_pairs: unique_pairs.len(),
        stale,
    }
}

fn discover_header_candidates(root: &Path, visible_files: &[String]) -> Vec<String> {
    let visible_set: HashSet<&str> = visible_files.iter().map(String::as_str).collect();
    if let Ok(out) = git_safe_command(root)
        .args([
            "grep",
            "-I",
            "-l",
            "-z",
            "--untracked",
            "-e",
            "Prompt: ",
            "-e",
            "Generated from ",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output()
    {
        if matches!(out.status.code(), Some(0) | Some(1)) {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let mut candidates = BTreeSet::new();
            for path in split_null_tokens(&stdout) {
                if visible_set.contains(path.as_str()) && is_eligible_bound_code_file(&path) {
                    candidates.insert(path);
                }
            }
            return candidates.into_iter().collect();
        }
    }

    visible_files
        .iter()
        .filter(|p| is_eligible_bound_code_file(p))
        .cloned()
        .collect()
}

/// Discover all explicit `(prompt, code)` pairs from `pdd-bindings.json` and top-of-file
/// `Prompt:` / `Generated from` headers across `visible_files`.
pub fn discover_bound_pairs(root: &Path, visible_files: &[String]) -> Vec<(String, String)> {
    let visible_set: HashSet<&str> = visible_files.iter().map(String::as_str).collect();
    let valid_prompts: HashSet<&str> = visible_files
        .iter()
        .filter(|p| is_valid_prompt_file(p))
        .map(String::as_str)
        .collect();
    if valid_prompts.is_empty() {
        return Vec::new();
    }

    let mut pairs: BTreeSet<(String, String)> = BTreeSet::new();

    if visible_set.contains("pdd-bindings.json") {
        if let Some(raw) = read_safe_utf8(root, "pdd-bindings.json", PROMPT_BINDINGS_LIMIT) {
            for entry in extract_bound_modules(Some(&raw)) {
                let code = entry.module();
                let prompt = entry.prompt();
                if visible_set.contains(code)
                    && valid_prompts.contains(prompt)
                    && !is_test_owned_path(code)
                    && !code.ends_with(".prompt.md")
                    && !is_fixture_dir(code)
                    && !is_example_dir(code)
                {
                    pairs.insert((prompt.to_string(), code.to_string()));
                }
            }
        }
    }

    for code_path in discover_header_candidates(root, visible_files) {
        let Some(head) = read_safe_head_utf8(root, &code_path, HEAD_LIMIT) else {
            continue;
        };
        for entry in header_entries(&head) {
            let prompt = entry.prompt();
            if valid_prompts.contains(prompt) {
                pairs.insert((prompt.to_string(), code_path.clone()));
            }
        }
    }

    pairs.into_iter().collect()
}

fn read_committed_blob_utf8_bounded(root: &Path, path: &str, max_bytes: usize) -> Option<String> {
    let spec = format!("HEAD:{path}");
    let out = git_safe_command(root)
        .args(["show", &spec])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output()
        .ok()?;
    if !out.status.success() || out.stdout.len() > max_bytes {
        return None;
    }
    String::from_utf8(out.stdout).ok()
}

fn discover_committed_header_candidates(root: &Path, head_set: &HashSet<&str>) -> Vec<String> {
    let Ok(out) = git_safe_command(root)
        .args([
            "grep",
            "-I",
            "-l",
            "-z",
            "-e",
            "Prompt: ",
            "-e",
            "Generated from ",
            "HEAD",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output()
    else {
        return Vec::new();
    };
    if !matches!(out.status.code(), Some(0) | Some(1)) {
        return Vec::new();
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut candidates = BTreeSet::new();
    for raw in split_null_tokens(&stdout) {
        let rel = raw.strip_prefix("HEAD:").unwrap_or(&raw);
        if head_set.contains(rel) && is_eligible_bound_code_file(rel) {
            candidates.insert(rel.to_string());
        }
    }
    candidates.into_iter().collect()
}

/// Discover all explicit `(prompt, code)` pairs from committed `HEAD` trees only
/// (`HEAD:pdd-bindings.json` and committed top-of-file `Prompt:` / `Generated from` headers).
///
/// Uncommitted working-tree edits to `pdd-bindings.json`, headers, prompts, or code files
/// cannot spuriously add or suppress pairs returned by this function.
pub fn discover_committed_bound_pairs(root: &Path) -> Vec<(String, String)> {
    if !has_git_head(root) {
        return Vec::new();
    }

    let Ok(tree_out) = git_safe_command(root)
        .args(["ls-tree", "-r", "-z", "--name-only", "HEAD"])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output()
    else {
        return Vec::new();
    };
    if !tree_out.status.success() {
        return Vec::new();
    }
    let tree_stdout = String::from_utf8_lossy(&tree_out.stdout);
    let head_files: Vec<String> = split_null_tokens(&tree_stdout);
    let head_set: HashSet<&str> = head_files.iter().map(String::as_str).collect();
    let valid_prompts: HashSet<&str> = head_files
        .iter()
        .filter(|p| is_valid_prompt_file(p))
        .map(String::as_str)
        .collect();
    if valid_prompts.is_empty() {
        return Vec::new();
    }

    let mut pairs: BTreeSet<(String, String)> = BTreeSet::new();

    if head_set.contains("pdd-bindings.json") {
        if let Some(raw) =
            read_committed_blob_utf8_bounded(root, "pdd-bindings.json", PROMPT_BINDINGS_LIMIT)
        {
            for entry in extract_bound_modules(Some(&raw)) {
                let code = entry.module();
                let prompt = entry.prompt();
                if head_set.contains(code)
                    && valid_prompts.contains(prompt)
                    && !is_test_owned_path(code)
                    && !code.ends_with(".prompt.md")
                    && !is_fixture_dir(code)
                    && !is_example_dir(code)
                {
                    pairs.insert((prompt.to_string(), code.to_string()));
                }
            }
        }
    }

    let candidates = discover_committed_header_candidates(root, &head_set);
    if !candidates.is_empty() {
        if let Ok(mut child) = git_safe_command(root)
            .args(["cat-file", "--batch"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
        {
            let stdin_opt = child.stdin.take();
            let stdout_opt = child.stdout.take();
            if let (Some(mut stdin), Some(stdout)) = (stdin_opt, stdout_opt) {
                std::thread::scope(|s| {
                    let cand_ref = &candidates;
                    s.spawn(move || {
                        for path in cand_ref {
                            if writeln!(stdin, "HEAD:{path}").is_err() {
                                break;
                            }
                        }
                        drop(stdin);
                    });

                    let mut reader = BufReader::new(stdout);
                    let mut header = String::new();
                    let mut head_buf = vec![0u8; HEAD_LIMIT];

                    for code_path in &candidates {
                        header.clear();
                        match reader.read_line(&mut header) {
                            Ok(0) | Err(_) => break,
                            Ok(_) => {}
                        }
                        let trimmed = header.trim_end_matches(['\r', '\n']);
                        if trimmed.ends_with(" missing") {
                            continue;
                        }
                        let mut parts = trimmed.split_whitespace();
                        let _oid = parts.next();
                        let obj_type = parts.next();
                        let size_opt = parts.next().and_then(|v| v.parse::<usize>().ok());
                        let Some(size) = size_opt else {
                            break;
                        };
                        let take_len = size.min(HEAD_LIMIT);
                        if reader.read_exact(&mut head_buf[..take_len]).is_err() {
                            break;
                        }
                        let remainder = (size - take_len) as u64 + 1; // remaining body + trailing '\n'
                        if io::copy(&mut reader.by_ref().take(remainder), &mut io::sink()).is_err()
                        {
                            break;
                        }
                        if obj_type == Some("blob") {
                            for entry in header_entries_bytes(&head_buf[..take_len]) {
                                let prompt = entry.prompt();
                                if valid_prompts.contains(prompt) {
                                    pairs.insert((prompt.to_string(), code_path.clone()));
                                }
                            }
                        }
                    }
                });
            }
            let _ = child.wait();
        }
    }

    pairs.into_iter().collect()
}

/// Discover bound `(prompt, code)` pairs in `root` and evaluate Git staleness.
///
/// When `filter_paths` is provided, only pairs whose prompt or code path appears in the filter
/// are evaluated. Fails open with an empty report outside Git or on an unborn `HEAD`.
pub fn inspect_repo_staleness(
    root: &Path,
    visible_files: &[String],
    filter_paths: Option<&HashSet<String>>,
) -> StaleReport {
    if !has_git_head(root) {
        return StaleReport::default();
    }
    let all_pairs = discover_bound_pairs(root, visible_files);
    if let Some(filter) = filter_paths {
        let matched_pairs: Vec<(String, String)> = all_pairs
            .iter()
            .filter(|(prompt, code)| filter.contains(prompt) || filter.contains(code))
            .cloned()
            .collect();
        if matched_pairs.is_empty() {
            return StaleReport::default();
        }
        // Include sibling code files owned by the matched prompts so multi-file sync
        // is evaluated accurately before filtering reported pairs.
        let matched_prompts: HashSet<&str> =
            matched_pairs.iter().map(|(p, _)| p.as_str()).collect();
        let eval_pairs: Vec<(String, String)> = all_pairs
            .into_iter()
            .filter(|(prompt, _)| matched_prompts.contains(prompt.as_str()))
            .collect();
        let mut report = evaluate_git_staleness(root, &eval_pairs);
        report
            .stale
            .retain(|pair| filter.contains(&pair.prompt) || filter.contains(&pair.code));
        report.checked_pairs = matched_pairs.len();
        return report;
    }
    evaluate_git_staleness(root, &all_pairs)
}

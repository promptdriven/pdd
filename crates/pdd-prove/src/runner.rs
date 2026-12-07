//! Unified stateless `pdd prove`:
//! - zero-flag merge-base verification (offline lint, diff spotlight, repository tests,
//!   merge-base trusted `verify.paths` recipes, multi-part integration guard, and code-bound formal verification)
//! - isolated base-vs-head bug-contrast mode (`--base`, `--test`, `--expect`, `--overlay`, `--setup`, `--timeout`).

use crate::detect::symlink_local_dependency_dirs;
pub use crate::detect::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe,
};
use crate::formal::{run_formal_verification, FormalVerificationRequest, FormalVerificationResult};
use crate::stuck_watch::{
    exec_shell_watched, format_frozen_tail, StuckWatchConfig, WatchedShellPhase,
    DEFAULT_IDLE_WINDOW_MS,
};
use pdd_core::ownership::is_test_owned_path;
use pdd_core::verify_paths::{
    classify_recipe_tier, detect_host_capabilities, format_proof_tiers_line,
    inspect_multi_part_integration_guard, load_verify_config, match_verify_paths_with_context,
    summarize_proof_tiers, MatchVerifyPathsContext, ProofTierPathInput, ProofTierTestInput,
};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{
    git_exec, git_root, merge_base, resolve_commit, resolve_default_base_ref, split_null_tokens,
};
use pdd_infra::glob_regex::compile_glob_matcher;
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::{cause_text, format_teaching_detail, scrub_child_env};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_infra::test_paths::{
    detect_pytest_config_edits, is_colocated_test_path, is_configured_test_path,
    is_test_scenario_json_path, is_test_target_file, read_pytest_testpaths,
};
use pdd_lint::rules::diff_spotlight::{
    detect_shadow_binaries, format_shadow_binary_error, run_diff_spotlight_with_options,
};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use regex::Regex;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const OUTCOME_PROVED: &str = "Proved";
pub const OUTCOME_FAILED: &str = "Failed";
pub const OUTCOME_NOT_PROVED: &str = "Not proved";
pub const EXIT_PROVED: i32 = 0;
pub const EXIT_FAILED: i32 = 1;
pub const EXIT_USAGE: i32 = 2;
pub const EXIT_NOT_PROVED: i32 = 3;

const NPM_BUILTIN_SUBCMDS: &[&str] = &[
    "install", "i", "ci", "exec", "dlx", "add", "remove", "rm", "update", "up", "publish", "pack",
    "version", "audit", "list", "ls", "outdated", "config", "cache", "whoami", "login", "logout",
    "info", "view", "init", "create", "link", "unlink", "prune", "dedupe", "why", "explain",
    "help", "run",
];

fn format_completed_phases(completed: &[Value]) -> String {
    if completed.is_empty() {
        return "none".to_string();
    }
    completed
        .iter()
        .map(|p| {
            format!(
                "{} ({})",
                p.get("phase").and_then(Value::as_str).unwrap_or("?"),
                p.get("status").and_then(Value::as_str).unwrap_or("?")
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn list_changed_files(root: &Path, git_ref: Option<&str>) -> Result<Vec<String>, String> {
    let mut seen = BTreeSet::new();
    if let Some(r) = git_ref {
        let diff = git_exec(
            root,
            &["diff", "--no-renames", "--name-only", "-z", r, "--"],
        );
        if !diff.ok() {
            let err = cause_text(&diff.stderr_utf8(), &[]);
            return Err(format!(
                "git diff failed for ref \"{r}\": {}",
                if err.is_empty() {
                    "unknown error"
                } else {
                    &err
                }
            ));
        }
        for p in split_null_tokens(&diff.stdout_utf8()) {
            if is_canonical_repo_path(&p) {
                seen.insert(p);
            }
        }
    }
    let untracked = git_exec(root, &["ls-files", "--others", "--exclude-standard", "-z"]);
    if !untracked.ok() {
        let err = cause_text(&untracked.stderr_utf8(), &[]);
        return Err(format!(
            "git ls-files failed: {}",
            if err.is_empty() {
                "unknown error"
            } else {
                &err
            }
        ));
    }
    for p in split_null_tokens(&untracked.stdout_utf8()) {
        if is_canonical_repo_path(&p) {
            seen.insert(p);
        }
    }
    Ok(seen.into_iter().collect())
}

fn assert_dir_within(base_real: &Path, full_path: &Path, rel_path: &str) -> Result<(), String> {
    let parent = full_path
        .parent()
        .ok_or_else(|| format!("Refused escaping parent directory for overlay path: {rel_path}"))?;
    let dir_real = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    if dir_real != base_real && !dir_real.starts_with(base_real) {
        return Err(format!(
            "Refused escaping parent directory for overlay path: {rel_path}"
        ));
    }
    Ok(())
}

fn walk_checked_segments(
    base_real: &Path,
    rel_path: &str,
    create_dirs: bool,
) -> Result<(PathBuf, Option<fs::Metadata>), String> {
    let parts: Vec<&str> = rel_path.split('/').collect();
    let mut cur = base_real.to_path_buf();
    for i in 0..parts.len().saturating_sub(1) {
        cur.push(parts[i]);
        let st = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if !create_dirs {
                    return Ok((base_real.join(rel_path), None));
                }
                fs::create_dir(&cur).map_err(|e| e.to_string())?;
                fs::symlink_metadata(&cur).map_err(|e| e.to_string())?
            }
            Err(e) => return Err(e.to_string()),
        };
        if st.file_type().is_symlink() || !st.file_type().is_dir() {
            return Err(format!(
                "Refused symlink or non-directory path segment: {}",
                parts[..=i].join("/")
            ));
        }
    }
    let full_path = cur.join(parts.last().copied().unwrap_or(""));
    assert_dir_within(base_real, &full_path, rel_path)?;
    let leaf_meta = match fs::symlink_metadata(&full_path) {
        Ok(m) => Some(m),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.to_string()),
    };
    if leaf_meta
        .as_ref()
        .is_some_and(|m| m.file_type().is_symlink())
    {
        return Err(format!("Refused symlinked overlay path: {rel_path}"));
    }
    Ok((full_path, leaf_meta))
}

fn copy_working_tree_overlay(
    root: &Path,
    worktree: &Path,
    rel_paths: &[String],
    delete_missing: bool,
) -> Result<Vec<String>, String> {
    let root_real = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let wt_real = fs::canonicalize(worktree).map_err(|e| e.to_string())?;
    let mut mirrored = Vec::new();
    for rel in rel_paths {
        if !is_canonical_repo_path(rel) {
            return Err(format!("Unsafe overlay path: {rel}"));
        }
        let (src_full, src_meta) = walk_checked_segments(&root_real, rel, false)?;
        let Some(src_m) = src_meta else {
            if delete_missing {
                let (dst_full, dst_meta) = walk_checked_segments(&wt_real, rel, false)?;
                if let Some(dm) = dst_meta {
                    if !dm.file_type().is_file() {
                        return Err(format!(
                            "Refused non-regular deletion target in worktree: {rel}"
                        ));
                    }
                    assert_dir_within(&wt_real, &dst_full, rel)?;
                    let _ = fs::remove_file(&dst_full);
                    assert_dir_within(&wt_real, &dst_full, rel)?;
                    mirrored.push(rel.clone());
                }
            }
            continue;
        };
        if !src_m.file_type().is_file() {
            return Err(format!("Refused non-regular overlay file: {rel}"));
        }
        assert_dir_within(&root_real, &src_full, rel)?;
        let bytes = fs::read(&src_full).map_err(|e| e.to_string())?;
        let perms = src_m.permissions();
        let (dst_full, dst_meta) = walk_checked_segments(&wt_real, rel, true)?;
        if dst_meta.as_ref().is_some_and(|m| !m.file_type().is_file()) {
            return Err(format!(
                "Refused non-regular destination in worktree: {rel}"
            ));
        }
        assert_dir_within(&wt_real, &dst_full, rel)?;
        fs::write(&dst_full, &bytes).map_err(|e| e.to_string())?;
        let _ = fs::set_permissions(&dst_full, perms);
        assert_dir_within(&wt_real, &dst_full, rel)?;
        mirrored.push(rel.clone());
    }
    Ok(mirrored)
}

/// The `verify` value, compared as a value so key order does not matter.
/// `Some(Err(()))` means pdd.json is not valid JSON.
fn raw_verify_fingerprint(raw_text: Option<&str>) -> Option<Result<Value, ()>> {
    let text = raw_text?;
    match serde_json::from_str::<Value>(text) {
        Ok(Value::Object(map)) => map.get("verify").cloned().map(Ok),
        Ok(_) => None,
        Err(_) => Some(Err(())),
    }
}

fn extract_referenced_npm_scripts(commands: &[&str]) -> Vec<String> {
    let mut names: BTreeSet<String> = ["test", "pretest", "posttest"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    for cmd in commands {
        names.extend(invoked_npm_scripts(cmd));
    }
    names.into_iter().collect()
}

/// Package scripts that `cmd` runs through npm, pnpm or yarn, with their
/// `pre`/`post` hooks.
fn invoked_npm_scripts(cmd: &str) -> BTreeSet<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"(?:^|[;&|]\s*)(?:npm|pnpm|yarn)\s+(?:run\s+)?([A-Za-z0-9_.:-]+)").expect("re")
    });
    let mut names = BTreeSet::new();
    if cmd.trim().is_empty() {
        return names;
    }
    for cap in re.captures_iter(cmd) {
        let token = &cap[1];
        if token.starts_with('-') || NPM_BUILTIN_SUBCMDS.contains(&token) {
            continue;
        }
        let script = if token == "t" || token == "tst" {
            "test"
        } else {
            token
        };
        names.insert(script.to_string());
        names.insert(format!("pre{script}"));
        names.insert(format!("post{script}"));
    }
    names
}

/// `scripts` of the working-tree package.json, if any.
fn working_tree_package_scripts(root: &Path) -> Option<serde_json::Map<String, Value>> {
    let text = read_safe_utf8(root, "package.json", DEFAULT_MAX_FILE_BYTES)?;
    let val: Value = serde_json::from_str(&text).ok()?;
    val.get("scripts").and_then(Value::as_object).cloned()
}

/// Bodies of the package scripts `cmd` runs, followed transitively through
/// nested `npm run` calls (#3971). An unchanged `npm test` can still execute
/// an edited script that its package.json body names.
fn npm_script_bodies(cmd: &str, scripts: Option<&serde_json::Map<String, Value>>) -> Vec<String> {
    let Some(scripts) = scripts else {
        return Vec::new();
    };
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut bodies = Vec::new();
    let mut queue = vec![cmd.to_string()];
    while let Some(c) = queue.pop() {
        for name in invoked_npm_scripts(&c) {
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(body) = scripts.get(&name).and_then(Value::as_str) {
                bodies.push(body.to_string());
                queue.push(body.to_string());
            }
        }
    }
    bodies
}

/// `cmd` plus the package script bodies it runs.
fn command_with_npm_bodies(
    cmd: &str,
    scripts: Option<&serde_json::Map<String, Value>>,
) -> Vec<String> {
    let mut all = vec![cmd.to_string()];
    all.extend(npm_script_bodies(cmd, scripts));
    all
}

/// Unquoted shell operators that separate tokens in a command.
const SHELL_OPERATORS: &str = ";&|()<>`";

fn extract_referenced_repo_scripts(commands: &[&str]) -> Vec<String> {
    static TOK_RE: OnceLock<Regex> = OnceLock::new();
    static IMP_EQ_RE: OnceLock<Regex> = OnceLock::new();
    static SCRIPT_EXT_RE: OnceLock<Regex> = OnceLock::new();
    static DIR_PREFIX_RE: OnceLock<Regex> = OnceLock::new();

    // Shell operators and grouping (`; && || | ( ) < > \``) are their own tokens,
    // so a script name next to them (`sh scripts/a.sh;`) is still found (#3971).
    let tok_re = TOK_RE.get_or_init(|| {
        Regex::new(r"'[^']*'|\x22[^\x22]*\x22|[;&|()<>`]+|[^'\x22\s;&|()<>`]+").expect("re")
    });
    let imp_eq_re =
        IMP_EQ_RE.get_or_init(|| Regex::new(r"^(?:--import|--require)=([^=]+)$").expect("re"));
    let script_ext_re = SCRIPT_EXT_RE
        .get_or_init(|| Regex::new(r"(?i)\.(?:[cm]?js|[cm]?ts|sh|bash|py|rb|pl)$").expect("re"));
    let dir_prefix_re =
        DIR_PREFIX_RE.get_or_init(|| Regex::new(r"^(?:scripts|tools|bin)/").expect("re"));

    let mut refs = BTreeSet::new();
    for cmd in commands {
        if cmd.trim().is_empty() {
            continue;
        }
        let mut expecting_import_path = false;
        for m in tok_re.find_iter(cmd) {
            let raw = m.as_str();
            // Quoted text is literal: punctuation inside quotes is part of the
            // name. Only unquoted shell operators separate tokens.
            let tok = match raw
                .strip_prefix('\'')
                .and_then(|s| s.strip_suffix('\''))
                .or_else(|| raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')))
            {
                Some(quoted) => quoted,
                None if raw.chars().all(|c| SHELL_OPERATORS.contains(c)) => "",
                None => raw,
            };
            if tok.is_empty() {
                expecting_import_path = false;
                continue;
            }
            if matches!(tok, "--import" | "-r" | "--require") {
                expecting_import_path = true;
                continue;
            }
            let (candidate, is_import_arg) = if let Some(cap) = imp_eq_re.captures(tok) {
                (cap.get(1).map(|m| m.as_str()).unwrap_or(""), true)
            } else {
                (tok, expecting_import_path)
            };
            expecting_import_path = false;
            if candidate.starts_with('-') || candidate.contains("://") || candidate.contains('*') {
                continue;
            }
            if !is_import_arg
                && !script_ext_re.is_match(candidate)
                && !candidate.starts_with("./")
                && !candidate.starts_with("scripts/")
                && !candidate.starts_with("tools/")
            {
                continue;
            }
            let norm_slashes = candidate.replace('\\', "/");
            let mut norm = norm_slashes.as_str();
            while let Some(rest) = norm.strip_prefix("./") {
                norm = rest;
            }
            if norm.is_empty()
                || norm.starts_with('/')
                || norm.starts_with("..")
                || norm.contains("/../")
            {
                continue;
            }
            if !is_import_arg && is_test_target_file(norm) {
                continue;
            }
            if script_ext_re.is_match(norm) || is_import_arg || dir_prefix_re.is_match(norm) {
                refs.insert(norm.to_string());
            }
        }
    }
    refs.into_iter().collect()
}

fn detect_untrusted_referenced_script_edits(
    root: &Path,
    base_sha: &str,
    commands: &[&str],
    touched_files: &[String],
) -> Vec<String> {
    let refs = extract_referenced_repo_scripts(commands);
    if refs.is_empty() {
        return Vec::new();
    }
    let touched_set: HashSet<String> = touched_files
        .iter()
        .map(|f| {
            let s = f.replace('\\', "/");
            let mut slice = s.as_str();
            while let Some(rest) = slice.strip_prefix("./") {
                slice = rest;
            }
            slice.to_string()
        })
        .collect();
    let mut changed = BTreeSet::new();
    for r in refs {
        if touched_set.contains(&r) {
            changed.insert(r);
            continue;
        }
        let diff = git_exec(root, &["diff", "--name-only", "-z", base_sha, "--", &r]);
        if diff.ok() && !split_null_tokens(&diff.stdout_utf8()).is_empty() {
            changed.insert(r);
            continue;
        }
        let untracked = git_exec(
            root,
            &["ls-files", "--others", "--exclude-standard", "-z", "--", &r],
        );
        if untracked.ok() && !split_null_tokens(&untracked.stdout_utf8()).is_empty() {
            changed.insert(r);
        }
    }
    changed.into_iter().collect()
}

fn detect_untrusted_package_test_script_edits(
    root: &Path,
    base_sha: &str,
    commands: &[&str],
) -> Vec<String> {
    let base_res = git_exec(root, &["show", &format!("{base_sha}:package.json")]);
    let base_raw = if base_res.ok() {
        Some(base_res.stdout_utf8())
    } else {
        None
    };
    let wt_raw = read_safe_utf8(root, "package.json", DEFAULT_MAX_FILE_BYTES);
    if base_raw == wt_raw {
        return Vec::new();
    }
    let parse_scripts = |raw: Option<&str>| -> Result<Option<serde_json::Map<String, Value>>, ()> {
        let Some(text) = raw else {
            return Ok(None);
        };
        let val: Value = serde_json::from_str(text).map_err(|_| ())?;
        Ok(val.get("scripts").and_then(Value::as_object).cloned())
    };
    let Ok(base_scripts) = parse_scripts(base_raw.as_deref()) else {
        return vec!["package.json".to_string()];
    };
    let Ok(wt_scripts) = parse_scripts(wt_raw.as_deref()) else {
        return vec!["package.json".to_string()];
    };

    let mut changed = Vec::new();
    for name in extract_referenced_npm_scripts(commands) {
        let b_val = base_scripts
            .as_ref()
            .and_then(|m| m.get(&name))
            .and_then(Value::as_str);
        let w_val = wt_scripts
            .as_ref()
            .and_then(|m| m.get(&name))
            .and_then(Value::as_str);
        if b_val != w_val {
            changed.push(format!("scripts.{name}"));
        }
    }
    changed
}

#[derive(Debug, Clone)]
pub struct ProveRequest<'a> {
    pub cwd: &'a Path,
    pub base: Option<&'a str>,
    pub test: Option<&'a str>,
    pub expect: Option<&'a str>,
    pub overlay: Option<&'a str>,
    pub setup: Option<&'a str>,
    pub timeout_minutes: i32,
    pub json: bool,
    pub env: &'a BTreeMap<String, String>,
}

/// Extended 0.1.57 options for `pdd prove` (focused mode, optional hard wall-clock
/// timeout, and streaming idle / repeat-loop stuck-watcher thresholds).
#[derive(Debug, Clone, Default)]
pub struct ProveOptions {
    pub focused: bool,
    pub verbose: bool,
    /// When `Some(mins)`, enforces a hard wall-clock timeout (`1..=120` min).
    /// When `None`, uses the streaming idle/repeat-loop stuck watcher instead.
    pub explicit_timeout_minutes: Option<i32>,
    pub idle_timeout_ms: Option<u64>,
    pub repeat_loop_threshold: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct ProveOutput {
    pub exit_code: i32,
    pub outcome: String,
    pub receipt: Option<Value>,
}

#[derive(Debug, Serialize)]
struct PathRecipeResult {
    id: String,
    name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    scope: Option<String>,
    tier: String,
    run: String,
    #[serde(rename = "matchedFiles")]
    matched_files: Vec<String>,
    needs: Vec<String>,
    status: String,
    #[serde(
        rename = "missingCapabilities",
        skip_serializing_if = "Option::is_none"
    )]
    missing_capabilities: Option<Vec<String>>,
    /// Edited verify-referenced scripts that kept this recipe from running (#3971).
    #[serde(rename = "untrustedScripts", skip_serializing_if = "Option::is_none")]
    untrusted_scripts: Option<Vec<String>>,
    /// True when a signal pdd prove did not send ended the recipe (#3972),
    /// matching `test.interrupted`.
    #[serde(skip_serializing_if = "Option::is_none")]
    interrupted: Option<bool>,
    /// Signal that ended the recipe when pdd prove did not send it (#3972).
    #[serde(skip_serializing_if = "Option::is_none")]
    signal: Option<String>,
    #[serde(rename = "timedOut", skip_serializing_if = "Option::is_none")]
    timed_out: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stuck: Option<bool>,
    #[serde(rename = "stuckReason", skip_serializing_if = "Option::is_none")]
    stuck_reason: Option<String>,
    #[serde(rename = "frozenTail", skip_serializing_if = "Option::is_none")]
    frozen_tail: Option<Vec<String>>,
    #[serde(rename = "hardSetupFailure", skip_serializing_if = "Option::is_none")]
    hard_setup_failure: Option<bool>,
    #[serde(rename = "setupError", skip_serializing_if = "Option::is_none")]
    setup_error: Option<String>,
    #[serde(rename = "exitCode", skip_serializing_if = "Option::is_none")]
    exit_code: Option<i32>,
    #[serde(rename = "durationMs", skip_serializing_if = "Option::is_none")]
    duration_ms: Option<u64>,
    ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    summary: Option<String>,
}

fn summarize_phase_json(phase: Option<&WatchedShellPhase>) -> Value {
    let Some(p) = phase else {
        return Value::Null;
    };
    let mut map = serde_json::Map::new();
    map.insert("exitCode".into(), json!(p.exit_code()));
    map.insert("signal".into(), json!(p.signal()));
    map.insert("ok".into(), json!(p.ok()));
    map.insert("timedOut".into(), json!(p.timed_out()));
    map.insert("stuck".into(), json!(p.stuck()));
    if !p.stuck_reason().is_empty() {
        map.insert("stuckReason".into(), json!(p.stuck_reason()));
    }
    if p.timed_out() || p.stuck() || !p.frozen_tail().is_empty() {
        map.insert("frozenTail".into(), json!(p.frozen_tail()));
    }
    map.insert("durationMs".into(), json!(p.duration_ms()));
    map.insert("setupError".into(), json!(p.setup_error()));
    map.insert("expectedFound".into(), json!(p.expected_found()));
    map.insert("summary".into(), json!(p.summary()));
    Value::Object(map)
}

fn validate_explicit_timeout(timeout_minutes: Option<i32>) -> Result<Option<u64>, ProveOutput> {
    if let Some(m) = timeout_minutes {
        if !(1..=120).contains(&m) {
            write_stderr_safe("pdd prove --timeout takes whole minutes from 1 to 120.\n");
            return Err(ProveOutput {
                exit_code: EXIT_USAGE,
                outcome: OUTCOME_FAILED.to_string(),
                receipt: None,
            });
        }
        return Ok(Some((m as u64) * 60_000));
    }
    Ok(None)
}

fn run_bug_contrast_prove(root: &Path, req: &ProveRequest<'_>, opts: &ProveOptions) -> ProveOutput {
    let test = req.test.unwrap_or("");
    let expect = req.expect.unwrap_or("");
    if test.trim().is_empty() || expect.trim().is_empty() {
        write_stderr_safe(
            "pdd prove bug-contrast mode requires nonblank --test CMD and --expect TEXT.\n",
        );
        return ProveOutput {
            exit_code: EXIT_USAGE,
            outcome: OUTCOME_FAILED.to_string(),
            receipt: None,
        };
    }
    let explicit_timeout_ms = match validate_explicit_timeout(opts.explicit_timeout_minutes) {
        Ok(v) => v,
        Err(out) => return out,
    };

    let head_sha = resolve_commit(root, "HEAD");
    let requested_base = req
        .base
        .map(String::from)
        .or_else(|| resolve_default_base_ref(root))
        .unwrap_or_else(|| "HEAD~1".to_string());
    let resolved_base_commit = resolve_commit(root, &requested_base);
    let base_sha = match (head_sha.as_deref(), resolved_base_commit.as_deref()) {
        (Some(h), Some(b)) => merge_base(root, h, b),
        _ => None,
    };

    let (Some(base_sha), Some(head_sha)) = (base_sha, head_sha) else {
        let receipt = json!({
            "schema_version": "pdd.prove.v1",
            "mode": "bug-contrast",
            "outcome": OUTCOME_NOT_PROVED,
            "reason": "base-unavailable",
            "exit_code": EXIT_NOT_PROVED,
            "baseRef": requested_base,
            "baseSha": Value::Null,
            "headSha": Value::Null,
            "overlayPaths": [],
            "test": test,
            "expect": expect,
            "base": Value::Null,
            "head": Value::Null,
            "notProvedReasons": [format!("Offline merge-base between HEAD and \"{requested_base}\" could not be resolved locally.")],
        });
        if req.json {
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            ));
        } else {
            write_stderr_safe(&format!(
                "Not proved: offline base ref \"{requested_base}\" not found locally.\n"
            ));
        }
        return ProveOutput {
            exit_code: EXIT_NOT_PROVED,
            outcome: OUTCOME_NOT_PROVED.to_string(),
            receipt: Some(receipt),
        };
    };

    let mut overlay_globs = Vec::new();
    if let Some(ov) = req.overlay.filter(|s| !s.trim().is_empty()) {
        match compile_glob_matcher(ov) {
            Some(m) => overlay_globs.push(m),
            None => {
                write_stderr_safe("pdd prove --overlay contains an invalid glob pattern.\n");
                return ProveOutput {
                    exit_code: EXIT_USAGE,
                    outcome: OUTCOME_FAILED.to_string(),
                    receipt: None,
                };
            }
        }
    }

    let watch_cfg = StuckWatchConfig::new(
        explicit_timeout_ms,
        opts.idle_timeout_ms,
        opts.repeat_loop_threshold,
        false,
    );
    let worktree_parent = match tempfile::Builder::new().prefix("pdd-prove-").tempdir() {
        Ok(d) => d,
        Err(e) => {
            write_stderr_safe(&format!("pdd prove could not create temp dir: {e}\n"));
            return ProveOutput {
                exit_code: EXIT_NOT_PROVED,
                outcome: OUTCOME_NOT_PROVED.to_string(),
                receipt: None,
            };
        }
    };
    let base_worktree = worktree_parent.path().join("base");
    let head_worktree = worktree_parent.path().join("head");
    let mut created_worktrees: Vec<PathBuf> = Vec::new();
    let mut linked_dep_links: Vec<PathBuf> = Vec::new();
    let mut linked_dep_dirs: Vec<String> = Vec::new();
    let mut base_phase: Option<WatchedShellPhase> = None;
    let mut head_phase: Option<WatchedShellPhase> = None;
    let mut setup_error = String::new();
    let mut copied_paths: Vec<String> = Vec::new();

    let run_res: Result<(), String> = (|| {
        let changed_from_base = list_changed_files(root, Some(&base_sha))?;
        let configured_testpaths = read_pytest_testpaths(root, Some(&base_sha));
        let overlay_paths: Vec<String> = changed_from_base
            .iter()
            .filter(|f| {
                is_colocated_test_path(f)
                    || is_test_owned_path(f)
                    || is_configured_test_path(f, &configured_testpaths)
                    || overlay_globs.iter().any(|m| m.matches(f))
            })
            .cloned()
            .collect();
        let base_str = base_worktree.to_string_lossy().into_owned();
        let wt_base = git_exec(root, &["worktree", "add", "--detach", &base_str, &base_sha]);
        if !wt_base.ok() {
            return Err(if !wt_base.stderr_utf8().is_empty() {
                wt_base.stderr_utf8()
            } else {
                "git worktree add base failed".to_string()
            });
        }
        created_worktrees.push(base_worktree.clone());
        copied_paths = copy_working_tree_overlay(root, &base_worktree, &overlay_paths, true)?;

        let head_str = head_worktree.to_string_lossy().into_owned();
        let wt_head = git_exec(root, &["worktree", "add", "--detach", &head_str, &head_sha]);
        if !wt_head.ok() {
            return Err(if !wt_head.stderr_utf8().is_empty() {
                wt_head.stderr_utf8()
            } else {
                "git worktree add head failed".to_string()
            });
        }
        created_worktrees.push(head_worktree.clone());
        let head_changed = list_changed_files(root, Some(&head_sha))?;
        let _ = copy_working_tree_overlay(root, &head_worktree, &head_changed, true)?;

        if let Some(setup_cmd) = req.setup.filter(|s| !s.trim().is_empty()) {
            let bs = exec_shell_watched(setup_cmd, &base_worktree, req.env, &watch_cfg);
            if !bs.ok() {
                return Err(format!(
                    "base --setup failed (exit {}): {}",
                    bs.exit_code()
                        .map(|c| c.to_string())
                        .unwrap_or_else(|| "none".to_string()),
                    bs.summary()
                ));
            }
            let hs = exec_shell_watched(setup_cmd, &head_worktree, req.env, &watch_cfg);
            if !hs.ok() {
                return Err(format!(
                    "head --setup failed (exit {}): {}",
                    hs.exit_code()
                        .map(|c| c.to_string())
                        .unwrap_or_else(|| "none".to_string()),
                    hs.summary()
                ));
            }
        } else {
            let (links, dirs) = symlink_local_dependency_dirs(
                root,
                &[base_worktree.as_path(), head_worktree.as_path()],
                &changed_from_base,
            );
            linked_dep_links = links;
            linked_dep_dirs = dirs;
        }

        let mut bp = exec_shell_watched(test, &base_worktree, req.env, &watch_cfg);
        let base_text_has_expect = bp.signal().is_none()
            && !bp.timed_out()
            && !bp.stuck()
            && (bp.stdout().contains(expect) || bp.stderr().contains(expect));
        let trimmed_expect = expect.trim();
        let expect_targets_error_class = !bp.hard_setup_failure()
            && bp.setup_failure().is_some_and(|sf| {
                sf.error_class().is_some_and(|cls| {
                    let cls_l = cls.to_ascii_lowercase();
                    let exp_l = trimmed_expect.to_ascii_lowercase();
                    exp_l != cls_l
                        && exp_l != format!("{cls_l}:")
                        && Regex::new(&format!(r"(?i)\b{}\b", regex::escape(cls)))
                            .is_ok_and(|re| re.is_match(trimmed_expect))
                        && sf.normalized_line().contains(trimmed_expect)
                })
            });
        if expect_targets_error_class {
            bp.clear_setup_error();
        }
        let expected_found = bp.setup_error().is_empty() && base_text_has_expect;
        bp.set_expected_found(expected_found);
        base_phase = Some(bp);
        head_phase = Some(exec_shell_watched(
            test,
            &head_worktree,
            req.env,
            &watch_cfg,
        ));
        Ok(())
    })();

    if let Err(err) = run_res {
        setup_error = cause_text(&err, &[]);
    }
    for link_path in &linked_dep_links {
        let _ = fs::remove_file(link_path);
    }
    for wt in &created_worktrees {
        let s = wt.to_string_lossy();
        let _ = git_exec(root, &["worktree", "remove", "--force", &s]);
    }
    drop(worktree_parent);

    let mut not_proved_reasons = Vec::new();
    let bp_setup = base_phase.as_ref().map(|p| p.setup_error()).unwrap_or("");
    let hp_setup = head_phase.as_ref().map(|p| p.setup_error()).unwrap_or("");
    let bp_sig = base_phase
        .as_ref()
        .filter(|p| !p.timed_out() && !p.stuck())
        .and_then(|p| p.signal());
    let hp_sig = head_phase
        .as_ref()
        .filter(|p| !p.timed_out() && !p.stuck())
        .and_then(|p| p.signal());

    let (outcome, reason, exit_code) = if !setup_error.is_empty()
        || !bp_setup.is_empty()
        || !hp_setup.is_empty()
        || bp_sig.is_some()
        || hp_sig.is_some()
    {
        let detail = if !setup_error.is_empty() {
            setup_error.as_str()
        } else if !bp_setup.is_empty() {
            bp_setup
        } else if !hp_setup.is_empty() {
            hp_setup
        } else {
            bp_sig.or(hp_sig).unwrap_or("unknown")
        };
        not_proved_reasons.push(format!(
            "Setup/dependency/compile failure prevented causal bug-contrast proof: {detail}. Pass --setup CMD if dependencies must be installed in fresh worktrees."
        ));
        (OUTCOME_NOT_PROVED, "setup-error", EXIT_NOT_PROVED)
    } else if base_phase.as_ref().is_some_and(|p| p.timed_out())
        || head_phase.as_ref().is_some_and(|p| p.timed_out())
    {
        let (which, phase_ref) = if base_phase.as_ref().is_some_and(|p| p.timed_out()) {
            ("base", base_phase.as_ref())
        } else {
            ("head", head_phase.as_ref())
        };
        let tail = format_frozen_tail(phase_ref.map(|p| p.frozen_tail()).unwrap_or(&[]));
        let mins = opts.explicit_timeout_minutes.unwrap_or(req.timeout_minutes);
        not_proved_reasons.push(format!(
            "Bug-contrast {which} run timed out after {mins} min; rerun with --timeout MIN. Frozen log tail: {tail}"
        ));
        (
            OUTCOME_NOT_PROVED,
            if which == "base" {
                "base-timeout"
            } else {
                "head-timeout"
            },
            EXIT_NOT_PROVED,
        )
    } else if base_phase.as_ref().is_some_and(|p| p.stuck())
        || head_phase.as_ref().is_some_and(|p| p.stuck())
    {
        let (which, phase_ref) = if base_phase.as_ref().is_some_and(|p| p.stuck()) {
            ("base", base_phase.as_ref())
        } else {
            ("head", head_phase.as_ref())
        };
        let stuck_reason = phase_ref
            .map(|p| p.stuck_reason())
            .filter(|s| !s.is_empty())
            .unwrap_or("no progress");
        let tail = format_frozen_tail(phase_ref.map(|p| p.frozen_tail()).unwrap_or(&[]));
        not_proved_reasons.push(format!(
            "Bug-contrast {which} run aborted as stuck ({stuck_reason}). Frozen log tail: {tail}"
        ));
        (
            OUTCOME_NOT_PROVED,
            if which == "base" {
                "base-stuck"
            } else {
                "head-stuck"
            },
            EXIT_NOT_PROVED,
        )
    } else if !head_phase.as_ref().is_some_and(|p| p.ok()) {
        (OUTCOME_FAILED, "head-fails", EXIT_FAILED)
    } else if base_phase.as_ref().is_some_and(|p| p.ok()) {
        (OUTCOME_FAILED, "base-passes", EXIT_FAILED)
    } else if !base_phase.as_ref().is_some_and(|p| p.expected_found()) {
        let bp_code = base_phase
            .as_ref()
            .and_then(|p| p.exit_code())
            .map(|c| c.to_string())
            .unwrap_or_else(|| "null".to_string());
        let obs = base_phase
            .as_ref()
            .map(|p| p.summary())
            .filter(|s| !s.is_empty())
            .unwrap_or("no output");
        not_proved_reasons.push(format!(
            "Base failed (exit {bp_code}), but output did not contain expected symptom {} (observed: {obs}).",
            serde_json::to_string(expect).unwrap_or_else(|_| format!("\"{expect}\""))
        ));
        (OUTCOME_NOT_PROVED, "wrong-reason", EXIT_NOT_PROVED)
    } else {
        (OUTCOME_PROVED, "proved", EXIT_PROVED)
    };

    let mut rec_map = serde_json::Map::new();
    rec_map.insert("schema_version".into(), json!("pdd.prove.v1"));
    rec_map.insert("mode".into(), json!("bug-contrast"));
    rec_map.insert("outcome".into(), json!(outcome));
    rec_map.insert("reason".into(), json!(reason));
    rec_map.insert("exit_code".into(), json!(exit_code));
    rec_map.insert("baseRef".into(), json!(requested_base));
    rec_map.insert("baseSha".into(), json!(base_sha));
    rec_map.insert("headSha".into(), json!(head_sha));
    rec_map.insert("overlayPaths".into(), json!(copied_paths));
    if !linked_dep_dirs.is_empty() {
        rec_map.insert("linkedDependencyDirs".into(), json!(linked_dep_dirs));
    }
    rec_map.insert("test".into(), json!(test));
    rec_map.insert("expect".into(), json!(expect));
    rec_map.insert("base".into(), summarize_phase_json(base_phase.as_ref()));
    rec_map.insert("head".into(), summarize_phase_json(head_phase.as_ref()));
    rec_map.insert("notProvedReasons".into(), json!(not_proved_reasons));
    let receipt = Value::Object(rec_map);

    if req.json {
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&receipt).unwrap_or_default()
        ));
    } else if outcome == OUTCOME_PROVED {
        let short_sha: String = base_sha.chars().take(7).collect();
        let _ = write_stdout_epipe_safe(&format!(
            "Proved: `{test}` failed on base ({short_sha}) with expected {} and passed on head.\n",
            serde_json::to_string(expect).unwrap_or_else(|_| format!("\"{expect}\""))
        ));
    } else {
        let detail = not_proved_reasons.first().cloned().unwrap_or_else(|| {
            format!(
                "base exit {}, head exit {}",
                base_phase
                    .as_ref()
                    .and_then(|p| p.exit_code())
                    .map(|c| c.to_string())
                    .unwrap_or_else(|| "none".to_string()),
                head_phase
                    .as_ref()
                    .and_then(|p| p.exit_code())
                    .map(|c| c.to_string())
                    .unwrap_or_else(|| "none".to_string())
            )
        });
        write_stderr_safe(&format!("{outcome} [{reason}]: {detail}\n"));
    }

    ProveOutput {
        exit_code,
        outcome: outcome.to_string(),
        receipt: Some(receipt),
    }
}

pub fn run_prove(req: &ProveRequest<'_>) -> ProveOutput {
    let opts = ProveOptions {
        focused: false,
        verbose: false,
        explicit_timeout_minutes: Some(req.timeout_minutes),
        idle_timeout_ms: None,
        repeat_loop_threshold: None,
    };
    run_prove_with_options(req, &opts)
}

pub fn run_prove_with_options(req: &ProveRequest<'_>, opts: &ProveOptions) -> ProveOutput {
    let Some(raw_root) = git_root(req.cwd) else {
        write_stderr_safe(
            "pdd prove needs a Git repository.\nFix: run it inside your project, or run `git init`.\n",
        );
        return ProveOutput {
            exit_code: EXIT_USAGE,
            outcome: OUTCOME_FAILED.to_string(),
            receipt: None,
        };
    };
    let root = fs::canonicalize(&raw_root).unwrap_or(raw_root);

    if req.test.is_some() || req.expect.is_some() {
        return run_bug_contrast_prove(&root, req, opts);
    }
    let explicit_timeout_ms = match validate_explicit_timeout(opts.explicit_timeout_minutes) {
        Ok(v) => v,
        Err(out) => return out,
    };

    let head_sha = resolve_commit(&root, "HEAD");
    let base_ref = req
        .base
        .map(String::from)
        .or_else(|| resolve_default_base_ref(&root));
    let base_commit = base_ref.as_deref().and_then(|r| resolve_commit(&root, r));
    let base_sha = match (head_sha.as_deref(), base_commit.as_deref()) {
        (Some(h), Some(b)) => merge_base(&root, h, b),
        _ => None,
    };
    let effective_base = base_sha.as_deref().or(base_ref.as_deref());
    let mut completed_phases: Vec<Value> = Vec::new();

    let lint = lint_repo_project(ProjectLintRequest {
        root: &root,
        files: None,
        prompt_paths: None,
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: None,
        trust_base_ref: effective_base,
        enforce_base_trust: true,
        require_full_story_criteria: true,
    });
    completed_phases.push(json!({
        "phase": "lint",
        "status": if lint.ok() { "ok" } else { "failed" }
    }));
    let diff = run_diff_spotlight_with_options(&root, effective_base, None, true);
    completed_phases.push(json!({
        "phase": "diff",
        "status": if diff.ok() { "ok" } else { "failed" }
    }));
    let mut not_proved_reasons: Vec<String> = Vec::new();

    let Some(base_sha) = base_sha.filter(|_| diff.base_available()) else {
        let msg = diff.base_error().map(String::from).unwrap_or_else(|| {
            format!(
                "Base ref \"{}\" could not be resolved locally; refusing to assume an empty diff.",
                base_ref.as_deref().unwrap_or("default")
            )
        });
        not_proved_reasons.push(msg);
        let diff_errs: Vec<&str> = diff.errors().iter().map(|e| e.formatted()).collect();
        let receipt = json!({
            "schema_version": "pdd.prove.v1",
            "mode": "verify",
            "outcome": OUTCOME_NOT_PROVED,
            "exit_code": EXIT_NOT_PROVED,
            "baseRef": base_ref,
            "baseSha": Value::Null,
            "headSha": head_sha,
            "configSource": Value::Null,
            "touchedFiles": [],
            "changedSurfaces": [],
            "completedPhases": completed_phases,
            "lint": { "ok": lint.ok(), "errors": lint.errors(), "warnings": lint.warnings() },
            "diff": { "ok": false, "errors": diff_errs, "advisories": diff.advisories() },
            "test": Value::Null,
            "formal": Value::Null,
            "paths": [],
            "notProvedReasons": not_proved_reasons,
        });
        if req.json {
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            ));
        } else {
            let first_reason = not_proved_reasons.first().map(String::as_str).unwrap_or("");
            let _ = write_stdout_epipe_safe(&format!(
                "Not proved. {first_reason}\nFix: pdd prove --base <branch> (for example: pdd prove --base HEAD~1)\n"
            ));
        }
        return ProveOutput {
            exit_code: EXIT_NOT_PROVED,
            outcome: OUTCOME_NOT_PROVED.to_string(),
            receipt: Some(receipt),
        };
    };

    let base_verify = load_verify_config(&root, Some(&base_sha));
    let worktree_verify = load_verify_config(&root, None);
    let base_raw = git_exec(&root, &["show", &format!("{base_sha}:pdd.json")]);
    let base_raw_str = if base_raw.ok() {
        Some(base_raw.stdout_utf8())
    } else {
        None
    };
    let base_fp = raw_verify_fingerprint(base_raw_str.as_deref());
    let wt_raw = read_safe_utf8(&root, "pdd.json", DEFAULT_MAX_FILE_BYTES);
    let wt_fp = raw_verify_fingerprint(wt_raw.as_deref());

    if !base_verify.is_configured() && worktree_verify.is_configured() {
        not_proved_reasons.push(
            "verify config in pdd.json exists only in the working tree/branch and is not yet trusted on merge base; human review required."
                .to_string(),
        );
    } else if base_verify.is_configured() && wt_fp != base_fp {
        not_proved_reasons.push(
            "Working-tree/branch edits to \"verify\" in pdd.json are not yet trusted on merge base; executed merge-base recipes only."
                .to_string(),
        );
    }
    if !lint.untrusted_config_overrides().is_empty() {
        not_proved_reasons.push(format!(
            "Working-tree/branch lint overrides ({}) are not yet trusted on merge base; human review required.",
            lint.untrusted_config_overrides().join(", ")
        ));
    }

    let test_command = base_verify
        .test_cmd()
        .map(String::from)
        .or_else(|| detect_repo_test_command_with_env(&root, req.env));
    let mut all_verify_commands: Vec<&str> = Vec::new();
    if let Some(ref tc) = test_command {
        all_verify_commands.push(tc.as_str());
    }
    if let Some(fc) = base_verify.formal_command() {
        all_verify_commands.push(fc);
    }
    if let Some(mc) = base_verify.mutation_command() {
        all_verify_commands.push(mc);
    }
    for r in base_verify.paths() {
        all_verify_commands.push(r.run());
    }

    let changed_pkg_scripts =
        detect_untrusted_package_test_script_edits(&root, &base_sha, &all_verify_commands);
    if !changed_pkg_scripts.is_empty() {
        not_proved_reasons.push(format!(
            "Working-tree/branch edits to package.json test scripts ({}) are not yet trusted on merge base; human review required.",
            changed_pkg_scripts.join(", ")
        ));
    }
    // Scripts named only inside a package.json script body that a verify
    // command runs (`npm test` -> `sh scripts/check.sh`) count too.
    let pkg_scripts = working_tree_package_scripts(&root);
    let expanded_verify_commands: Vec<String> = all_verify_commands
        .iter()
        .flat_map(|c| command_with_npm_bodies(c, pkg_scripts.as_ref()))
        .collect();
    let expanded_refs: Vec<&str> = expanded_verify_commands
        .iter()
        .map(String::as_str)
        .collect();
    let changed_referenced_scripts = detect_untrusted_referenced_script_edits(
        &root,
        &base_sha,
        &expanded_refs,
        diff.touched_files(),
    );
    // The reason for `changed_referenced_scripts` is added after execution so it
    // can name the phases it withheld.
    let referenced_reason_index = not_proved_reasons.len();
    let uses_pytest = all_verify_commands.iter().any(|c| {
        static PYTEST_RE: OnceLock<Regex> = OnceLock::new();
        PYTEST_RE
            .get_or_init(|| Regex::new(r"(?i)\bpytest\b").expect("re"))
            .is_match(c)
    });
    let changed_pytest_configs = if uses_pytest {
        detect_pytest_config_edits(&root, &base_sha, diff.touched_files())
    } else {
        Vec::new()
    };
    if !changed_pytest_configs.is_empty() {
        not_proved_reasons.push(format!(
            "Working-tree/branch edits to pytest configuration ({}) are not yet trusted on merge base; human review required.",
            changed_pytest_configs.join(", ")
        ));
    }

    // PR #3761: Filter deleted paths and format shadow binary errors via unified formatter.
    let deleted_set: HashSet<&str> = diff.deleted_paths().iter().map(String::as_str).collect();
    let active_touched_files: Vec<String> = diff
        .touched_files()
        .iter()
        .filter(|p| !deleted_set.contains(p.as_str()))
        .cloned()
        .collect();
    let shadow_bins = detect_shadow_binaries(Some(&root), &active_touched_files, Some(&base_sha));
    let mut extra_shadow_errors = Vec::new();
    for hit in &shadow_bins {
        if !diff
            .errors()
            .iter()
            .any(|e| e.code() == "diff-shadow-bin" && e.path() == hit.path())
        {
            extra_shadow_errors.push(
                format_shadow_binary_error(hit.path(), Some(hit.source()), "pdd prove")
                    .formatted()
                    .to_string(),
            );
        }
    }

    let status_res = git_exec(&root, &["status", "--porcelain", "-z", "-uall"]);
    let status_failed = !status_res.ok();
    let mut dirty_files = Vec::new();
    if !status_failed {
        for tok in split_null_tokens(&status_res.stdout_utf8()) {
            if tok.len() >= 4 {
                dirty_files.push(tok[3..].to_string());
            }
        }
    }
    let dirty = !status_failed && !dirty_files.is_empty();
    let proof_scope = if status_failed {
        "unknown"
    } else if dirty {
        "working-tree"
    } else {
        "commit"
    };

    let mut test_result: Option<Value> = None;
    let mut test_tier_meta: Option<(String, bool, bool)> = None;
    let mut test_failed_msg: Option<String> = None;
    let mut formal_result: Option<FormalVerificationResult> = None;
    let mut aborted_phase: Option<String> = None;

    let matched_res = match_verify_paths_with_context(
        &base_verify,
        diff.touched_files(),
        &MatchVerifyPathsContext {
            root: Some(&root),
            base_sha: Some(&base_sha),
            base_root: None,
            testpaths: None,
        },
    );
    let mut path_results: Vec<PathRecipeResult> = Vec::new();
    let scrubbed_env = scrub_child_env(req.env);
    let cap_env_hash: HashMap<String, String> = req
        .env
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let watch_cfg = StuckWatchConfig::new(
        explicit_timeout_ms,
        opts.idle_timeout_ms,
        opts.repeat_loop_threshold,
        true,
    );
    let formal_timeout_ms = explicit_timeout_ms.unwrap_or(DEFAULT_IDLE_WINDOW_MS);
    let timeout_label_mins = opts.explicit_timeout_minutes.unwrap_or(req.timeout_minutes);

    // Shadow binaries, edited package.json test scripts and edited pytest config
    // can change how every repository command behaves, so they block all of them.
    // An edited verify-referenced script only blocks the commands that name it
    // (#3971): untouched recipes, formal and verify.test still run.
    let repo_commands_blocked = !shadow_bins.is_empty()
        || !changed_pkg_scripts.is_empty()
        || !changed_pytest_configs.is_empty();
    let untrusted_refs_of = |cmd: &str| -> Vec<String> {
        if changed_referenced_scripts.is_empty() {
            return Vec::new();
        }
        let parts = command_with_npm_bodies(cmd, pkg_scripts.as_ref());
        let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
        extract_referenced_repo_scripts(&parts)
            .into_iter()
            .filter(|r| changed_referenced_scripts.contains(r))
            .collect()
    };
    // Outcome of each matched recipe that did not prove (`withheld`,
    // `missing-capabilities`, `failed`, `not-proved`), for the multi-part guard.
    let mut recipe_outcomes: BTreeMap<String, String> = BTreeMap::new();
    let mut withheld_phases: Vec<String> = Vec::new();
    let all_needs: Vec<String> = matched_res
        .matched()
        .iter()
        .flat_map(|m| m.recipe().needs().iter().cloned())
        .collect();
    let cap_state = detect_host_capabilities(&all_needs, Some(&cap_env_hash));

    if repo_commands_blocked {
        // A recipe this host cannot run anyway is not blamed on untrusted edits.
        for item in matched_res.matched() {
            let recipe = item.recipe();
            let outcome = if cap_state.missing_for(recipe.needs()).is_empty() {
                "withheld"
            } else {
                "missing-capabilities"
            };
            recipe_outcomes.insert(recipe.id().to_string(), outcome.to_string());
        }
    } else {
        // 1. Run fast surface verify.paths recipes and formal verification first.
        for item in matched_res.matched() {
            let recipe = item.recipe();
            let tier = classify_recipe_tier(recipe).to_string();
            let scope = recipe.scope().map(String::from);
            // Missing capabilities come first: a recipe this host cannot run is
            // never reported as withheld for untrusted edits.
            let missing = cap_state.missing_for(recipe.needs());
            let untrusted = if missing.is_empty() {
                untrusted_refs_of(recipe.run())
            } else {
                Vec::new()
            };
            if !untrusted.is_empty() {
                withheld_phases.push(format!("path:{}", recipe.id()));
                path_results.push(PathRecipeResult {
                    id: recipe.id().to_string(),
                    name: recipe.name().to_string(),
                    scope,
                    tier,
                    run: recipe.run().to_string(),
                    matched_files: item.matched_files().to_vec(),
                    needs: recipe.needs().to_vec(),
                    status: "not-proved".to_string(),
                    missing_capabilities: None,
                    untrusted_scripts: Some(untrusted),
                    interrupted: None,
                    signal: None,
                    timed_out: None,
                    stuck: None,
                    stuck_reason: None,
                    frozen_tail: None,
                    hard_setup_failure: None,
                    setup_error: None,
                    exit_code: None,
                    duration_ms: None,
                    ok: false,
                    summary: None,
                });
                continue;
            }
            if !missing.is_empty() {
                not_proved_reasons.push(format!(
                    "Recipe \"{}\" ({}) skipped: missing required capability [{}].",
                    recipe.id(),
                    recipe.name(),
                    missing.join(", ")
                ));
                path_results.push(PathRecipeResult {
                    id: recipe.id().to_string(),
                    name: recipe.name().to_string(),
                    scope,
                    tier,
                    run: recipe.run().to_string(),
                    matched_files: item.matched_files().to_vec(),
                    needs: recipe.needs().to_vec(),
                    status: "not-proved".to_string(),
                    missing_capabilities: Some(missing),
                    untrusted_scripts: None,
                    interrupted: None,
                    signal: None,
                    timed_out: None,
                    stuck: None,
                    stuck_reason: None,
                    frozen_tail: None,
                    hard_setup_failure: None,
                    setup_error: None,
                    exit_code: None,
                    duration_ms: None,
                    ok: false,
                    summary: None,
                });
                continue;
            }
            let r = exec_shell_watched(recipe.run(), &root, &scrubbed_env, &watch_cfg);
            if r.timed_out() {
                aborted_phase = Some(format!("path:{}", recipe.id()));
                not_proved_reasons.push(format!(
                    "Verify path \"{}\" timed out after {timeout_label_mins} min (`{}`); rerun with --timeout MIN. Completed phases: {}. Frozen log tail: {}",
                    recipe.id(),
                    recipe.run(),
                    format_completed_phases(&completed_phases),
                    format_frozen_tail(r.frozen_tail())
                ));
                path_results.push(PathRecipeResult {
                    id: recipe.id().to_string(),
                    name: recipe.name().to_string(),
                    scope,
                    tier,
                    run: recipe.run().to_string(),
                    matched_files: item.matched_files().to_vec(),
                    needs: recipe.needs().to_vec(),
                    status: "not-proved".to_string(),
                    missing_capabilities: None,
                    untrusted_scripts: None,
                    interrupted: None,
                    signal: None,
                    timed_out: Some(true),
                    stuck: Some(false),
                    stuck_reason: None,
                    frozen_tail: Some(r.frozen_tail().to_vec()),
                    hard_setup_failure: None,
                    setup_error: None,
                    exit_code: r.exit_code(),
                    duration_ms: Some(r.duration_ms()),
                    ok: false,
                    summary: Some(r.summary().to_string()),
                });
                continue;
            }
            if r.stuck() {
                aborted_phase = Some(format!("path:{}", recipe.id()));
                let sr = if r.stuck_reason().is_empty() {
                    "no progress"
                } else {
                    r.stuck_reason()
                };
                not_proved_reasons.push(format!(
                    "Verify path \"{}\" aborted as stuck ({sr}) (`{}`). Completed phases: {}. Frozen log tail: {}",
                    recipe.id(),
                    recipe.run(),
                    format_completed_phases(&completed_phases),
                    format_frozen_tail(r.frozen_tail())
                ));
                path_results.push(PathRecipeResult {
                    id: recipe.id().to_string(),
                    name: recipe.name().to_string(),
                    scope,
                    tier,
                    run: recipe.run().to_string(),
                    matched_files: item.matched_files().to_vec(),
                    needs: recipe.needs().to_vec(),
                    status: "not-proved".to_string(),
                    missing_capabilities: None,
                    untrusted_scripts: None,
                    interrupted: None,
                    signal: None,
                    timed_out: Some(false),
                    stuck: Some(true),
                    stuck_reason: Some(r.stuck_reason().to_string()),
                    frozen_tail: Some(r.frozen_tail().to_vec()),
                    hard_setup_failure: None,
                    setup_error: None,
                    exit_code: r.exit_code(),
                    duration_ms: Some(r.duration_ms()),
                    ok: false,
                    summary: Some(r.summary().to_string()),
                });
                continue;
            }
            if r.signal_terminated() {
                let label = r.signal_label();
                let detail = format_teaching_detail(
                    &format!(
                        "Verify path \"{}\" was interrupted by {label} (`{}`) before it finished; its result is unknown",
                        recipe.id(),
                        recipe.run()
                    ),
                    "Rerun without interrupting the command; pass --timeout MIN for a hard per-step limit",
                    "pdd prove",
                );
                not_proved_reasons.push(format!("[verify-path-interrupted] {detail}"));
                path_results.push(PathRecipeResult {
                    id: recipe.id().to_string(),
                    name: recipe.name().to_string(),
                    scope,
                    tier,
                    run: recipe.run().to_string(),
                    matched_files: item.matched_files().to_vec(),
                    needs: recipe.needs().to_vec(),
                    status: "not-proved".to_string(),
                    missing_capabilities: None,
                    untrusted_scripts: None,
                    interrupted: Some(true),
                    signal: Some(label),
                    timed_out: Some(false),
                    stuck: Some(false),
                    stuck_reason: None,
                    frozen_tail: None,
                    hard_setup_failure: Some(r.hard_setup_failure()),
                    setup_error: Some(r.setup_error().to_string()),
                    exit_code: r.exit_code(),
                    duration_ms: Some(r.duration_ms()),
                    ok: false,
                    summary: Some(r.summary().to_string()),
                });
                continue;
            }
            if r.missing_runner_failure() {
                let exit_label = r
                    .exit_code()
                    .map(|c| c.to_string())
                    .unwrap_or_else(|| "error".to_string());
                let cause = if !r.setup_error().is_empty() {
                    r.setup_error()
                } else if !r.summary().is_empty() {
                    r.summary()
                } else {
                    "command failed to start"
                };
                let detail = format_teaching_detail(
                    &format!(
                        "Verify path \"{}\" runner unavailable or environment setup failed (`{}`, exit {exit_label}): {cause}",
                        recipe.id(),
                        recipe.run()
                    ),
                    "Install the required runner or local environment on PATH and ensure the command in pdd.json verify.paths is executable",
                    "pdd prove",
                );
                not_proved_reasons.push(format!("[verify-path-runner-unavailable] {detail}"));
                path_results.push(PathRecipeResult {
                    id: recipe.id().to_string(),
                    name: recipe.name().to_string(),
                    scope,
                    tier,
                    run: recipe.run().to_string(),
                    matched_files: item.matched_files().to_vec(),
                    needs: recipe.needs().to_vec(),
                    status: "not-proved".to_string(),
                    missing_capabilities: None,
                    untrusted_scripts: None,
                    interrupted: None,
                    signal: None,
                    timed_out: Some(false),
                    stuck: Some(false),
                    stuck_reason: None,
                    frozen_tail: None,
                    hard_setup_failure: Some(r.hard_setup_failure()),
                    setup_error: Some(r.setup_error().to_string()),
                    exit_code: r.exit_code(),
                    duration_ms: Some(r.duration_ms()),
                    ok: false,
                    summary: Some(r.summary().to_string()),
                });
                continue;
            }
            path_results.push(PathRecipeResult {
                id: recipe.id().to_string(),
                name: recipe.name().to_string(),
                scope,
                tier,
                run: recipe.run().to_string(),
                matched_files: item.matched_files().to_vec(),
                needs: recipe.needs().to_vec(),
                status: if r.ok() {
                    "proved".to_string()
                } else {
                    "failed".to_string()
                },
                missing_capabilities: None,
                untrusted_scripts: None,
                interrupted: None,
                signal: None,
                timed_out: Some(false),
                stuck: Some(false),
                stuck_reason: None,
                frozen_tail: None,
                hard_setup_failure: None,
                setup_error: None,
                exit_code: r.exit_code(),
                duration_ms: Some(r.duration_ms()),
                ok: r.ok(),
                summary: Some(r.summary().to_string()),
            });
        }
        if !matched_res.matched().is_empty() {
            let total = matched_res.matched().len();
            let ok_count = path_results.iter().filter(|p| p.status == "proved").count();
            let fail_count = path_results.iter().filter(|p| p.status == "failed").count();
            let np_count = path_results
                .iter()
                .filter(|p| p.status == "not-proved")
                .count();
            let status_str = if fail_count > 0 {
                format!("{ok_count}/{total} ok, {fail_count} failed")
            } else if np_count > 0 {
                format!("{ok_count}/{total} ok, {np_count} not-proved")
            } else {
                format!("{ok_count}/{total} ok")
            };
            completed_phases.push(json!({ "phase": "paths", "status": status_str }));
        }

        let formal_untrusted: Vec<String> = base_verify
            .formal_command()
            .into_iter()
            .chain(base_verify.mutation_command())
            .flat_map(&untrusted_refs_of)
            .collect();
        if !formal_untrusted.is_empty() {
            withheld_phases.push("formal".to_string());
            completed_phases.push(json!({ "phase": "formal", "status": "withheld" }));
        } else {
            let fr = run_formal_verification(&FormalVerificationRequest {
                root: &root,
                touched_files: diff.touched_files(),
                all_files: None,
                base_verify: Some(&base_verify),
                claimed_tier: None,
                mutation_control: None,
                target_modules: None,
                timeout_ms: formal_timeout_ms,
                env: &scrubbed_env,
            });
            completed_phases.push(json!({
                "phase": "formal",
                "status": if fr.state.is_empty() { "not-applicable" } else { fr.state.as_str() }
            }));
            not_proved_reasons.extend(fr.not_proved_reasons.iter().cloned());
            formal_result = Some(fr);
        }

        // 2. Run the full repository test suite after fast checks. `--focused` always
        // skips it (#3972): unmapped surfaces already make the run `Not proved`
        // through their own reason, so a repo-wide run could not prove them.
        if !opts.focused {
            let test_untrusted = test_command
                .as_deref()
                .map(&untrusted_refs_of)
                .unwrap_or_default();
            if !test_untrusted.is_empty() {
                withheld_phases.push("test".to_string());
                completed_phases.push(json!({ "phase": "test", "status": "withheld" }));
            } else if let Some(ref tc) = test_command {
                let r = exec_shell_watched(tc, &root, &scrubbed_env, &watch_cfg);
                let test_not_proved = r.timed_out()
                    || r.stuck()
                    || r.signal_terminated()
                    || r.missing_runner_failure();
                let mut tr_map = serde_json::Map::new();
                tr_map.insert("command".into(), json!(tc));
                tr_map.insert("ok".into(), json!(r.ok()));
                tr_map.insert("timedOut".into(), json!(r.timed_out()));
                tr_map.insert("stuck".into(), json!(r.stuck()));
                if !r.stuck_reason().is_empty() {
                    tr_map.insert("stuckReason".into(), json!(r.stuck_reason()));
                }
                if r.timed_out() || r.stuck() || !r.frozen_tail().is_empty() {
                    tr_map.insert("frozenTail".into(), json!(r.frozen_tail()));
                }
                if test_not_proved {
                    tr_map.insert("notProved".into(), json!(true));
                }
                if r.missing_runner_failure() {
                    tr_map.insert("hardSetupFailure".into(), json!(r.hard_setup_failure()));
                }
                if r.signal_terminated() {
                    tr_map.insert("interrupted".into(), json!(true));
                    tr_map.insert("signal".into(), json!(r.signal_label()));
                }
                tr_map.insert("exitCode".into(), json!(r.exit_code()));
                tr_map.insert("durationMs".into(), json!(r.duration_ms()));
                tr_map.insert("setupError".into(), json!(r.setup_error()));
                tr_map.insert("summary".into(), json!(r.summary()));
                test_result = Some(Value::Object(tr_map));
                test_tier_meta = Some((tc.clone(), r.ok(), test_not_proved));

                if r.timed_out() {
                    aborted_phase = Some("test".to_string());
                    not_proved_reasons.push(format!(
                        "Test suite timed out after {timeout_label_mins} min during phase \"test\" (`{tc}`); rerun with --timeout MIN. Completed phases: {}. Frozen log tail: {}",
                        format_completed_phases(&completed_phases),
                        format_frozen_tail(r.frozen_tail())
                    ));
                } else if r.stuck() {
                    aborted_phase = Some("test".to_string());
                    let sr = if r.stuck_reason().is_empty() {
                        "no progress"
                    } else {
                        r.stuck_reason()
                    };
                    not_proved_reasons.push(format!(
                        "Test suite aborted as stuck ({sr}) during phase \"test\" (`{tc}`). Completed phases: {}. Frozen log tail: {}",
                        format_completed_phases(&completed_phases),
                        format_frozen_tail(r.frozen_tail())
                    ));
                } else if r.signal_terminated() {
                    let detail = format_teaching_detail(
                        &format!(
                            "Test suite was interrupted by {} during phase \"test\" (`{tc}`) before it finished; its result is unknown",
                            r.signal_label()
                        ),
                        "Rerun without interrupting the test suite; pass --timeout MIN for a hard per-step limit",
                        "pdd prove",
                    );
                    not_proved_reasons.push(format!("[test-interrupted] {detail}"));
                    completed_phases.push(json!({ "phase": "test", "status": "interrupted" }));
                } else if r.missing_runner_failure() {
                    let exit_label = r
                        .exit_code()
                        .map(|c| c.to_string())
                        .unwrap_or_else(|| "error".to_string());
                    let cause = if !r.setup_error().is_empty() {
                        r.setup_error()
                    } else if !r.summary().is_empty() {
                        r.summary()
                    } else {
                        "command failed to start"
                    };
                    let detail = format_teaching_detail(
                        &format!(
                            "Test runner unavailable or environment setup failed (`{tc}`, exit {exit_label}): {cause}"
                        ),
                        "Install the test runner on PATH, create a repo-local environment (such as .venv), or configure \"verify\": { \"test\": \"<command>\" } in pdd.json",
                        "pdd prove",
                    );
                    not_proved_reasons.push(format!("[test-runner-unavailable] {detail}"));
                    completed_phases.push(json!({ "phase": "test", "status": "not-proved" }));
                } else {
                    if !r.ok() {
                        test_failed_msg = Some(format!(
                            "Test suite failed (`{tc}`, exit {}): {}",
                            r.exit_code()
                                .map(|c| c.to_string())
                                .unwrap_or_else(|| "null".to_string()),
                            r.summary()
                        ));
                    }
                    completed_phases.push(json!({
                        "phase": "test",
                        "status": if r.ok() { "ok" } else { "failed" }
                    }));
                }
            } else {
                not_proved_reasons.push(
                    "No verify.test command configured in merge-base pdd.json and no standard test runner detected."
                        .to_string(),
                );
            }
        }
    }

    if !changed_referenced_scripts.is_empty() {
        let withheld = if repo_commands_blocked {
            "all repository test/verify/formal commands".to_string()
        } else if withheld_phases.is_empty() {
            "none (no phase that would run references them)".to_string()
        } else {
            withheld_phases.join(", ")
        };
        not_proved_reasons.insert(
            referenced_reason_index,
            format!(
                "Working-tree/branch edits to verify-referenced script(s) ({}) are not yet trusted on merge base; human review required. Withheld: {withheld}.",
                changed_referenced_scripts.join(", ")
            ),
        );
    }

    if !matched_res.unmapped_surfaces().is_empty() {
        let focused_note = if opts.focused {
            " --focused skipped repo-wide verify.test; add a verify.paths recipe for them, or rerun without --focused to run the full suite."
        } else {
            ""
        };
        not_proved_reasons.push(format!(
            "No verify.paths recipe covers changed production surface(s): {}.{focused_note}",
            matched_res.unmapped_surfaces().join(", ")
        ));
    }

    let proved_ids: HashSet<String> = path_results
        .iter()
        .filter(|p| p.status == "proved" && p.ok)
        .map(|p| p.id.clone())
        .collect();
    for p in path_results
        .iter()
        .filter(|p| !(p.status == "proved" && p.ok))
    {
        let outcome = if p.untrusted_scripts.is_some() {
            "withheld".to_string()
        } else if p.missing_capabilities.is_some() {
            "missing-capabilities".to_string()
        } else if p.interrupted == Some(true) {
            "interrupted".to_string()
        } else {
            p.status.clone()
        };
        recipe_outcomes.insert(p.id.clone(), outcome);
    }
    let multi_part = inspect_multi_part_integration_guard(
        &root,
        &base_verify,
        Some(&proved_ids),
        Some(matched_res.changed_surfaces()),
        Some(&recipe_outcomes),
    );
    if multi_part.applicable() && !multi_part.covered() {
        not_proved_reasons.extend(multi_part.reasons().iter().cloned());
    }

    let touched_set: HashSet<&str> = diff.touched_files().iter().map(String::as_str).collect();
    for finding in lint.findings() {
        if finding.code() == "story-missing-scenario" {
            not_proved_reasons.push(format!(
                "{}:{} [story-missing-scenario] {}",
                finding.path(),
                finding.line(),
                finding.message()
            ));
        } else if finding.code() == "story-unbound-criteria" {
            let base_name = finding.path().rsplit('/').next().unwrap_or(finding.path());
            let slug = base_name
                .strip_suffix(".md")
                .or_else(|| base_name.strip_suffix(".MD"))
                .unwrap_or(base_name);
            let touched = touched_set.contains(finding.path())
                || diff.touched_files().iter().any(|tf| {
                    is_test_scenario_json_path(tf)
                        && (tf.ends_with(&format!("/{slug}.json"))
                            || tf.contains(&format!("/{slug}.")))
                });
            if touched {
                not_proved_reasons.push(format!(
                    "{}:{} [story-unbound-criteria] {}",
                    finding.path(),
                    finding.line(),
                    finding.message()
                ));
            }
        }
    }

    let mut failed_errors: Vec<String> = Vec::new();
    failed_errors.extend(lint.errors().iter().cloned());
    failed_errors.extend(
        diff.errors()
            .iter()
            .filter(|e| e.code() != "diff-base-unavailable")
            .map(|e| e.formatted().to_string()),
    );
    failed_errors.extend(extra_shadow_errors.iter().cloned());
    if let Some(msg) = test_failed_msg {
        failed_errors.push(msg);
    }
    for p in path_results.iter().filter(|p| p.status == "failed") {
        failed_errors.push(format!(
            "Verify path \"{}\" failed (`{}`, exit {}): {}",
            p.id,
            p.run,
            p.exit_code
                .map(|c| c.to_string())
                .unwrap_or_else(|| "null".to_string()),
            p.summary.as_deref().unwrap_or("")
        ));
    }
    if let Some(ref fr) = formal_result {
        failed_errors.extend(fr.errors.iter().cloned());
    }

    let (outcome, exit_code) = if !failed_errors.is_empty() {
        (OUTCOME_FAILED, EXIT_FAILED)
    } else if !not_proved_reasons.is_empty() {
        (OUTCOME_NOT_PROVED, EXIT_NOT_PROVED)
    } else {
        (OUTCOME_PROVED, EXIT_PROVED)
    };

    let test_tier_input = test_tier_meta
        .as_ref()
        .map(|(cmd, ok, not_proved)| ProofTierTestInput {
            command: cmd.as_str(),
            ok: *ok,
            timed_out: *not_proved,
        });
    let path_tier_inputs: Vec<ProofTierPathInput<'_>> = path_results
        .iter()
        .map(|p| ProofTierPathInput {
            id: p.id.as_str(),
            tier: Some(p.tier.as_str()),
            scope: p.scope.as_deref(),
            status: p.status.as_str(),
        })
        .collect();
    let proof_tiers = summarize_proof_tiers(test_tier_input.as_ref(), &path_tier_inputs);
    let proof_tiers_line = format_proof_tiers_line(&proof_tiers);

    let config_source: Option<String> = if base_verify.is_configured() {
        base_verify.source().map(String::from)
    } else if test_command.is_some() {
        Some("auto-detected".to_string())
    } else {
        None
    };

    let mut combined_diff_errs: Vec<String> = diff
        .errors()
        .iter()
        .map(|e| e.formatted().to_string())
        .collect();
    combined_diff_errs.extend(extra_shadow_errors.iter().cloned());
    let diff_ok = diff.ok() && extra_shadow_errors.is_empty();

    let mut receipt_map = serde_json::Map::new();
    receipt_map.insert("schema_version".into(), json!("pdd.prove.v1"));
    receipt_map.insert("mode".into(), json!("verify"));
    receipt_map.insert("outcome".into(), json!(outcome));
    receipt_map.insert("exit_code".into(), json!(exit_code));
    receipt_map.insert("baseRef".into(), json!(base_ref));
    receipt_map.insert("baseSha".into(), json!(base_sha));
    receipt_map.insert("headSha".into(), json!(head_sha));
    receipt_map.insert("dirty".into(), json!(dirty));
    receipt_map.insert("proofScope".into(), json!(proof_scope));
    if !dirty_files.is_empty() {
        let truncated: Vec<&String> = dirty_files.iter().take(12).collect();
        receipt_map.insert("dirtyFiles".into(), json!(truncated));
    }
    receipt_map.insert("configSource".into(), json!(config_source));
    receipt_map.insert("touchedFiles".into(), json!(diff.touched_files()));
    receipt_map.insert(
        "changedSurfaces".into(),
        json!(matched_res.changed_surfaces()),
    );
    receipt_map.insert("completedPhases".into(), json!(completed_phases));
    if let Some(ref ap) = aborted_phase {
        receipt_map.insert("abortedPhase".into(), json!(ap));
    }
    receipt_map.insert(
        "lint".into(),
        json!({ "ok": lint.ok(), "errors": lint.errors(), "warnings": lint.warnings() }),
    );
    receipt_map.insert(
        "diff".into(),
        json!({ "ok": diff_ok, "errors": combined_diff_errs, "advisories": diff.advisories() }),
    );
    receipt_map.insert("test".into(), test_result.unwrap_or(Value::Null));
    receipt_map.insert(
        "formal".into(),
        formal_result
            .as_ref()
            .and_then(|f| serde_json::to_value(f).ok())
            .unwrap_or(Value::Null),
    );
    receipt_map.insert(
        "paths".into(),
        serde_json::to_value(&path_results).unwrap_or_else(|_| json!([])),
    );
    receipt_map.insert(
        "proofTiers".into(),
        serde_json::to_value(&proof_tiers).unwrap_or(Value::Null),
    );
    receipt_map.insert("notProvedReasons".into(), json!(not_proved_reasons));
    let receipt = Value::Object(receipt_map);

    if req.json {
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&receipt).unwrap_or_default()
        ));
        return ProveOutput {
            exit_code,
            outcome: outcome.to_string(),
            receipt: Some(receipt),
        };
    }

    let scope_suffix = if status_failed {
        " (working-tree status unknown)".to_string()
    } else if dirty {
        if opts.verbose {
            let preview: Vec<&str> = dirty_files.iter().take(4).map(String::as_str).collect();
            format!(" (uncommitted changes: {})", preview.join(", "))
        } else {
            " (uncommitted changes)".to_string()
        }
    } else {
        String::new()
    };
    let formal_line = formal_result
        .as_ref()
        .map(|f| f.summary.as_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("Formal: not-applicable");
    let formal_state = formal_result
        .as_ref()
        .map(|f| f.state.as_str())
        .unwrap_or("not-applicable");
    let formal_applicable =
        !(formal_state == "not-applicable" && formal_line == "Formal: not-applicable");

    let base_ref_disp = base_ref.as_deref().unwrap_or("base");
    let sha7 = &base_sha[..base_sha.len().min(7)];
    let mut step_lines = vec![format!(
        "Compared with {base_ref_disp} ({sha7}){scope_suffix}:"
    )];
    if lint.ok() {
        step_lines.push("  ✓ Lint clean".to_string());
    } else {
        let n = lint.errors().len();
        step_lines.push(format!(
            "  ✗ Lint {n} error{}",
            if n == 1 { "" } else { "s" }
        ));
    }
    if let Some(tr) = receipt.get("test").filter(|v| v.is_object()) {
        let cmd = tr.get("command").and_then(Value::as_str).unwrap_or("");
        if tr.get("ok").and_then(Value::as_bool) == Some(true) {
            step_lines.push(format!("  ✓ Tests {cmd} passed"));
        } else if tr.get("notProved").and_then(Value::as_bool) == Some(true) {
            step_lines.push(format!("  – Tests {cmd} not proved"));
        } else {
            step_lines.push(format!("  ✗ Tests {cmd} failed"));
        }
    } else if withheld_phases.iter().any(|p| p == "test") {
        step_lines
            .push("  – Tests withheld (untrusted verify-referenced script edits)".to_string());
    } else if opts.focused && !repo_commands_blocked {
        step_lines.push("  – Tests skipped (--focused)".to_string());
    } else if test_command.is_some() {
        step_lines.push("  – Tests not run".to_string());
    } else {
        step_lines.push("  – Tests none detected".to_string());
    }

    if path_results.is_empty() {
        let unmapped = matched_res.unmapped_surfaces().len();
        if unmapped > 0 {
            step_lines.push(format!(
                "  – User paths {unmapped} unmapped surface{}",
                if unmapped == 1 { "" } else { "s" }
            ));
        } else {
            step_lines.push("  – User paths none needed".to_string());
        }
    } else {
        let ok_paths = path_results.iter().filter(|p| p.status == "proved").count();
        let failed_paths = path_results.iter().filter(|p| p.status == "failed").count();
        if failed_paths > 0 {
            step_lines.push(format!(
                "  ✗ User paths {ok_paths}/{} passed ({failed_paths} failed)",
                path_results.len()
            ));
        } else if ok_paths == path_results.len() {
            let n = path_results.len();
            step_lines.push(format!(
                "  ✓ User paths {n} path{} passed",
                if n == 1 { "" } else { "s" }
            ));
        } else {
            step_lines.push(format!(
                "  – User paths {ok_paths}/{} passed",
                path_results.len()
            ));
        }
    }
    if opts.verbose || formal_applicable {
        let has_formal_err = formal_result.as_ref().is_some_and(|f| !f.errors.is_empty());
        let icon = if has_formal_err {
            "✗"
        } else if formal_state == "proved_solver_code" || formal_state == "bounded" {
            "✓"
        } else {
            "–"
        };
        step_lines.push(format!("  {icon} {formal_line}"));
    }
    if opts.verbose {
        step_lines.push(proof_tiers_line);
    }

    if outcome == OUTCOME_PROVED {
        let _ = write_stdout_epipe_safe(&format!("{}\nProved.\n", step_lines.join("\n")));
    } else if outcome == OUTCOME_NOT_PROVED {
        let bullets = not_proved_reasons
            .iter()
            .map(|r| format!("  - {r}"))
            .collect::<Vec<_>>()
            .join("\n");
        let has_fix = not_proved_reasons.iter().any(|r| r.contains("Fix:"));
        let fix_line = if has_fix {
            ""
        } else {
            "\nFix: resolve the items above and rerun `pdd prove`."
        };
        let n = not_proved_reasons.len();
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n{bullets}\nNot proved. {n} thing{} to fix.{fix_line}\n",
            step_lines.join("\n"),
            if n == 1 { "" } else { "s" }
        ));
    } else {
        write_stderr_safe(&format!("{}\n", step_lines.join("\n")));
        for err in &failed_errors {
            write_stderr_safe(&format!("{err}\n"));
        }
        let n = failed_errors.len();
        write_stderr_safe(&format!(
            "Failed. {n} check{} failed.\n",
            if n == 1 { "" } else { "s" }
        ));
    }

    ProveOutput {
        exit_code,
        outcome: outcome.to_string(),
        receipt: Some(receipt),
    }
}

#[cfg(test)]
mod tests {
    use super::{extract_referenced_repo_scripts, npm_script_bodies, raw_verify_fingerprint};
    use serde_json::{json, Value};

    #[test]
    fn referenced_scripts_are_found_next_to_shell_punctuation() {
        for cmd in [
            "sh scripts/check.sh;",
            "sh scripts/check.sh&&echo ok",
            "sh scripts/check.sh || true",
            "sh scripts/check.sh|tee log",
            "(sh scripts/check.sh)",
            "echo $(sh scripts/check.sh)",
            "sh 'scripts/check.sh';",
            "sh \"scripts/check.sh\")",
            "sh `echo` scripts/check.sh>out",
        ] {
            assert_eq!(
                extract_referenced_repo_scripts(&[cmd]),
                vec!["scripts/check.sh".to_string()],
                "{cmd}"
            );
        }
        assert_eq!(
            extract_referenced_repo_scripts(&["node --import ./tools/setup.mjs;node t.js"]),
            vec!["t.js".to_string(), "tools/setup.mjs".to_string()]
        );
    }

    #[test]
    fn quoted_punctuation_stays_part_of_the_script_name() {
        assert_eq!(
            extract_referenced_repo_scripts(&["sh 'scripts/check.sh;'"]),
            vec!["scripts/check.sh;".to_string()]
        );
        assert_eq!(
            extract_referenced_repo_scripts(&["sh \"scripts/a&b.sh\" && echo ok"]),
            vec!["scripts/a&b.sh".to_string()]
        );
        // Unquoted operators still separate tokens.
        assert_eq!(
            extract_referenced_repo_scripts(&["sh scripts/check.sh;echo"]),
            vec!["scripts/check.sh".to_string()]
        );
    }

    #[test]
    fn npm_script_bodies_follow_nested_runs_and_hooks() {
        let pkg: Value = json!({
            "test": "npm run unit",
            "pretest": "sh scripts/pre.sh",
            "unit": "sh scripts/check.sh",
            "loop": "npm run loop",
            "other": "sh scripts/other.sh"
        });
        let scripts = pkg.as_object();
        let mut bodies = npm_script_bodies("npm test", scripts);
        bodies.sort();
        assert_eq!(
            bodies,
            vec!["npm run unit", "sh scripts/check.sh", "sh scripts/pre.sh"]
        );
        let refs: Vec<&str> = bodies.iter().map(String::as_str).collect();
        assert_eq!(
            extract_referenced_repo_scripts(&refs),
            vec!["scripts/check.sh".to_string(), "scripts/pre.sh".to_string()]
        );
        // A self-referencing script terminates.
        assert_eq!(
            npm_script_bodies("npm run loop", scripts),
            vec!["npm run loop"]
        );
        // Commands that do not call a package manager add nothing.
        assert!(npm_script_bodies("sh scripts/check.sh", scripts).is_empty());
        assert!(npm_script_bodies("npm test", None).is_empty());
    }

    #[test]
    fn verify_fingerprint_ignores_key_order_but_sees_real_changes() {
        let base = raw_verify_fingerprint(Some(r#"{"verify":{"paths":["a"],"cmd":"npm test"}}"#));
        let moved =
            raw_verify_fingerprint(Some(r#"{"x":1,"verify":{"cmd":"npm test","paths":["a"]}}"#));
        let edited =
            raw_verify_fingerprint(Some(r#"{"verify":{"cmd":"npm run x","paths":["a"]}}"#));
        assert_eq!(base, moved);
        assert_ne!(base, edited);
        assert_eq!(raw_verify_fingerprint(Some("{")), Some(Err(())));
        assert_eq!(raw_verify_fingerprint(Some("{}")), None);
    }
}

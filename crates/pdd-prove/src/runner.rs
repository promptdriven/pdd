//! Clean, predictable `pdd prove` verification runner (`pdd.prove.v2`).
//!
//! - Tracked-only `git diff` by default (`--include-untracked` opt-in; `--require-clean` supported).
//! - Diff-scoped offline `pdd lint` and diff checks (conflict markers, `.only`, shadow binaries).
//! - Runs matched `verify.checks[]` (alias `verify.paths[]`) + scoped `verify.test` (`verify.test_paths`).
//! - Clean `--focused` (skip repo-wide test) or `--focused <cmd>` execution with zero shell-lexing guards.
//! - Opt-in `--trust-base` mode (for CI/Autopilot) checking exact merge-base diffs on `pdd.json`
//!   `verify` + explicit `verify.trust_files[]` + base lint config overrides.

use crate::contrast::run_bug_contrast;
pub use crate::detect::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe, resolve_local_venv_pytest,
};
use crate::exec::{exec_shell, format_tail_snippet, CommandResult, ExecConfig, DEFAULT_TIMEOUT_MS};
use pdd_core::cli_version::{check_repo_cli_version, current_cli_version};
use pdd_core::verify_paths::{
    classify_verify_path_tier, detect_host_capabilities, format_proof_tiers_line,
    summarize_proof_tiers, ProofTierPathInput, ProofTierTestInput,
};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{
    git_exec, git_files, git_root, merge_base, resolve_commit, resolve_default_base_ref,
    split_null_tokens,
};
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::{cause_text, format_teaching_detail, scrub_child_env};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_lint::rules::diff_spotlight::{
    analyze_diff_entries, detect_shadow_binaries, format_shadow_binary_error, DiffSpotlightEntry,
};
use pdd_lint::rules::scope::{resolve_lint_scope, DiffEntryLite, LintScopeRequest};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

pub const OUTCOME_PROVED: &str = "Proved";
pub const OUTCOME_FAILED: &str = "Failed";
pub const OUTCOME_NOT_PROVED: &str = "Not proved";
pub const EXIT_PROVED: i32 = 0;
pub const EXIT_FAILED: i32 = 1;
pub const EXIT_USAGE: i32 = 2;
pub const EXIT_NOT_PROVED: i32 = 3;

const MAX_CHECKS: usize = 100;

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

#[derive(Debug, Clone, Default)]
pub struct ProveOptions {
    /// Bare `--focused` skips repo-wide `verify.test` and runs matched checks.
    /// Combined with `focused_command`, runs that focused command directly.
    pub focused: bool,
    /// Optional explicit command passed via `--focused <cmd>`.
    pub focused_command: Option<String>,
    /// Opt-in to include untracked files in diff/check matching (default: tracked-only).
    pub include_untracked: bool,
    /// Opt-in merge-base trust mode for CI/Autopilot: enforces base `pdd.json` `verify`,
    /// `verify.trust_files[]`, and base lint overrides.
    pub trust_base: bool,
    /// Fail closed (exit 3) when the worktree has uncommitted changes.
    pub require_clean: bool,
    /// Show proof-tier summary and dirty file preview in human output.
    pub verbose: bool,
    /// Bug-contrast only: run base worktree verbatim without overlaying changed tests.
    pub exact_base: bool,
    /// Bug-contrast only: `substring` (default), `regex`, or `exit-nonzero`.
    pub expect_match: Option<String>,
    /// Hard wall-clock per-step limit in whole minutes (`1..=120`).
    pub explicit_timeout_minutes: Option<i32>,
    /// Optional sub-minute timeout override (for tests).
    pub timeout_ms_override: Option<u64>,
}

#[derive(Debug, Clone)]
pub struct ProveOutput {
    pub exit_code: i32,
    pub outcome: String,
    pub receipt: Option<Value>,
}

#[derive(Debug, Clone)]
struct VerifyCheck {
    id: String,
    name: String,
    scope: Option<String>,
    tier: Option<String>,
    matchers: Vec<GlobMatcher>,
    run: String,
    needs: Vec<String>,
}

impl VerifyCheck {
    fn matches_file(&self, path: &str) -> bool {
        self.matchers.iter().any(|m| m.matches(path))
    }
}

#[derive(Debug, Clone, Default)]
struct ProveVerifyConfig {
    configured: bool,
    source: Option<String>,
    test: Option<String>,
    test_path_matchers: Vec<GlobMatcher>,
    trust_file_matchers: Vec<GlobMatcher>,
    checks: Vec<VerifyCheck>,
    errors: Vec<String>,
}

impl ProveVerifyConfig {
    fn matches_test_paths(&self, touched: &[String]) -> bool {
        self.test_path_matchers.is_empty()
            || touched.iter().any(|p| {
                let norm = p.trim().strip_prefix("./").unwrap_or(p.trim());
                !norm.is_empty() && self.test_path_matchers.iter().any(|m| m.matches(norm))
            })
    }

    fn matched_trust_files(&self, touched: &[String]) -> Vec<String> {
        if self.trust_file_matchers.is_empty() {
            return Vec::new();
        }
        touched
            .iter()
            .filter(|p| {
                let norm = p.trim().strip_prefix("./").unwrap_or(p.trim());
                !norm.is_empty() && self.trust_file_matchers.iter().any(|m| m.matches(norm))
            })
            .cloned()
            .collect()
    }
}

#[derive(Debug, Serialize)]
struct CheckRunResult {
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
    #[serde(skip_serializing_if = "Option::is_none")]
    interrupted: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    signal: Option<String>,
    #[serde(rename = "timedOut", skip_serializing_if = "Option::is_none")]
    timed_out: Option<bool>,
    #[serde(rename = "missingRunner", skip_serializing_if = "Option::is_none")]
    missing_runner: Option<bool>,
    #[serde(rename = "setupError", skip_serializing_if = "Option::is_none")]
    setup_error: Option<String>,
    #[serde(rename = "exitCode", skip_serializing_if = "Option::is_none")]
    exit_code: Option<i32>,
    #[serde(rename = "durationMs", skip_serializing_if = "Option::is_none")]
    duration_ms: Option<u64>,
    ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    summary: Option<String>,
    #[serde(rename = "tailLines", skip_serializing_if = "Option::is_none")]
    tail_lines: Option<Vec<String>>,
}

pub(crate) fn resolve_timeout_ms(
    req_minutes: i32,
    opts: &ProveOptions,
) -> Result<(u64, i32), ProveOutput> {
    if let Some(m) = opts.explicit_timeout_minutes {
        if !(1..=120).contains(&m) {
            write_stderr_safe("pdd prove --timeout takes whole minutes from 1 to 120.\n");
            return Err(ProveOutput {
                exit_code: EXIT_USAGE,
                outcome: OUTCOME_FAILED.to_string(),
                receipt: None,
            });
        }
        let ms = opts.timeout_ms_override.unwrap_or((m as u64) * 60_000);
        return Ok((ms, m));
    }
    let label_mins = if (1..=120).contains(&req_minutes) {
        req_minutes
    } else {
        10
    };
    let ms = opts
        .timeout_ms_override
        .unwrap_or(if (1..=120).contains(&req_minutes) {
            (req_minutes as u64) * 60_000
        } else {
            DEFAULT_TIMEOUT_MS
        });
    Ok((ms, label_mins))
}

pub(crate) fn inspect_worktree_status(root: &Path) -> (bool, bool, Vec<String>, &'static str) {
    let status_res = git_exec(root, &["status", "--porcelain=v1", "-z"]);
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
    (status_failed, dirty, dirty_files, proof_scope)
}

pub(crate) fn format_require_clean_reason(status_failed: bool, dirty_files: &[String]) -> String {
    let detail = if status_failed {
        format_teaching_detail(
            "--require-clean requires a clean committed worktree, but `git status` failed (proofScope: \"unknown\")",
            "Fix the Git repository status error and rerun `pdd prove --require-clean`",
            "pdd prove --require-clean",
        )
    } else {
        let preview: Vec<&str> = dirty_files.iter().take(12).map(String::as_str).collect();
        let more = if dirty_files.len() > 12 {
            format!(" (+{} more)", dirty_files.len() - 12)
        } else {
            String::new()
        };
        format_teaching_detail(
            &format!(
                "--require-clean requires a clean committed worktree, but uncommitted changes are present ({}{more})",
                preview.join(", ")
            ),
            "Commit or stash all uncommitted changes before rerunning `pdd prove --require-clean`",
            "pdd prove --require-clean",
        )
    };
    format!("[dirty-worktree] {detail}")
}

fn format_dirty_worktree_warning(dirty_files: &[String]) -> String {
    let count = dirty_files.len();
    let preview: Vec<&str> = dirty_files.iter().take(4).map(String::as_str).collect();
    let more = if count > 4 {
        format!(" (+{} more)", count - 4)
    } else {
        String::new()
    };
    let files_part = if preview.is_empty() {
        String::new()
    } else {
        format!(": {}{more}", preview.join(", "))
    };
    format!(
        "Warning: proof ran on an uncommitted dirty working tree (proofScope: \"working-tree\", {count} uncommitted file{}{files_part}) rather than a clean commit. Commit changes or pass --require-clean to enforce a clean worktree.",
        if count == 1 { "" } else { "s" }
    )
}

pub(crate) fn list_tracked_diff_files(root: &Path, git_ref: &str) -> Result<Vec<String>, String> {
    let diff = git_exec(
        root,
        &["diff", "--no-renames", "--name-only", "-z", git_ref, "--"],
    );
    if !diff.ok() {
        let err = cause_text(&diff.stderr_utf8(), &[]);
        return Err(format!(
            "git diff failed for ref \"{git_ref}\": {}",
            if err.is_empty() {
                "unknown error"
            } else {
                &err
            }
        ));
    }
    let mut seen = BTreeSet::new();
    for p in split_null_tokens(&diff.stdout_utf8()) {
        if is_canonical_repo_path(&p) {
            seen.insert(p);
        }
    }
    Ok(seen.into_iter().collect())
}

pub(crate) fn list_untracked_files(root: &Path) -> Result<Vec<String>, String> {
    let res = git_exec(root, &["ls-files", "--others", "--exclude-standard", "-z"]);
    if !res.ok() {
        let err = cause_text(&res.stderr_utf8(), &[]);
        return Err(format!(
            "git ls-files failed: {}",
            if err.is_empty() {
                "unknown error"
            } else {
                &err
            }
        ));
    }
    let mut seen = BTreeSet::new();
    for p in split_null_tokens(&res.stdout_utf8()) {
        if is_canonical_repo_path(&p) {
            seen.insert(p);
        }
    }
    Ok(seen.into_iter().collect())
}

struct CollectedDiff {
    touched_files: Vec<String>,
    deleted_paths: Vec<String>,
    spotlight_entries: Vec<DiffSpotlightEntry>,
    lite_entries: Vec<DiffEntryLite>,
}

fn collect_diff(
    root: &Path,
    base_sha: &str,
    include_untracked: bool,
) -> Result<CollectedDiff, String> {
    let diff_res = git_exec(
        root,
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--name-status",
            "-z",
            "--find-renames",
            base_sha,
            "--",
        ],
    );
    if !diff_res.ok() {
        let err = cause_text(&diff_res.stderr_utf8(), &[]);
        return Err(format!(
            "git diff against base \"{base_sha}\" failed: {}",
            if err.is_empty() {
                "unknown error"
            } else {
                &err
            }
        ));
    }

    let fields = split_null_tokens(&diff_res.stdout_utf8());
    let mut touched = BTreeSet::new();
    let mut deleted = BTreeSet::new();
    let mut seen_new = HashSet::new();
    let mut spotlight_entries = Vec::new();
    let mut lite_entries = Vec::new();
    let mut i = 0usize;
    while i < fields.len() {
        let st = fields[i].clone();
        i += 1;
        if i >= fields.len() {
            break;
        }
        let first = fields[i].clone();
        i += 1;
        let second = if st.starts_with('R') || st.starts_with('C') {
            if i >= fields.len() {
                break;
            }
            let s = fields[i].clone();
            i += 1;
            s
        } else {
            first.clone()
        };
        let old_path = if st == "A" { String::new() } else { first };
        let new_path = if st == "D" { String::new() } else { second };
        let after = if !new_path.is_empty() {
            read_safe_utf8(root, &new_path, DEFAULT_MAX_FILE_BYTES).unwrap_or_default()
        } else {
            String::new()
        };
        if !new_path.is_empty() && is_canonical_repo_path(&new_path) {
            touched.insert(new_path.clone());
            seen_new.insert(new_path.clone());
        }
        if !old_path.is_empty() && is_canonical_repo_path(&old_path) {
            touched.insert(old_path.clone());
            if st == "D" || (st.starts_with('R') && old_path != new_path) {
                deleted.insert(old_path.clone());
            }
        }
        lite_entries.push(DiffEntryLite::new(
            st.clone(),
            old_path.clone(),
            new_path.clone(),
        ));
        spotlight_entries.push(DiffSpotlightEntry {
            status: st,
            old_path,
            new_path,
            before: String::new(),
            after,
            untracked: Some(false),
        });
    }

    if include_untracked {
        for rel in list_untracked_files(root)? {
            if seen_new.contains(&rel) {
                continue;
            }
            touched.insert(rel.clone());
            let after = read_safe_utf8(root, &rel, DEFAULT_MAX_FILE_BYTES).unwrap_or_default();
            lite_entries.push(DiffEntryLite::new("A", "", rel.clone()));
            spotlight_entries.push(DiffSpotlightEntry {
                status: "A".to_string(),
                old_path: String::new(),
                new_path: rel,
                before: String::new(),
                after,
                untracked: Some(true),
            });
        }
    }

    Ok(CollectedDiff {
        touched_files: touched.into_iter().collect(),
        deleted_paths: deleted.into_iter().collect(),
        spotlight_entries,
        lite_entries,
    })
}

fn read_pdd_json_text(root: &Path, git_ref: Option<&str>) -> (Option<String>, Option<String>) {
    if let Some(gref) = git_ref {
        let src = format!("{gref}:pdd.json");
        let show = git_exec(root, &["show", &src]);
        if show.ok() {
            (Some(show.stdout_utf8()), Some(src))
        } else {
            (None, Some(src))
        }
    } else if root.join("pdd.json").exists() || fs::symlink_metadata(root.join("pdd.json")).is_ok()
    {
        (
            read_safe_utf8(root, "pdd.json", DEFAULT_MAX_FILE_BYTES),
            Some("pdd.json".to_string()),
        )
    } else {
        (None, None)
    }
}

fn parse_glob_array(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    source: &str,
    errors: &mut Vec<String>,
) -> Vec<GlobMatcher> {
    let Some(val) = obj.get(key) else {
        return Vec::new();
    };
    let Some(arr) = val.as_array() else {
        errors.push(format!("{source}: verify.{key} must be an array of globs."));
        return Vec::new();
    };
    let mut out = Vec::new();
    for (idx, item) in arr.iter().enumerate() {
        match item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            Some(pat) => match compile_glob_matcher(pat) {
                Some(m) => out.push(m),
                None => errors.push(format!(
                    "{source}: verify.{key}[{idx}] has invalid glob \"{pat}\"."
                )),
            },
            None => errors.push(format!(
                "{source}: verify.{key}[{idx}] must be a non-empty string."
            )),
        }
    }
    out
}

fn parse_checks_array(
    arr: &[Value],
    field: &str,
    source: &str,
    seen_ids: &mut HashSet<String>,
    out: &mut Vec<VerifyCheck>,
    errors: &mut Vec<String>,
) {
    if out.len() + arr.len() > MAX_CHECKS {
        errors.push(format!(
            "{source}: verify.{field} exceeds maximum of {MAX_CHECKS} checks."
        ));
        return;
    }
    for (idx, item) in arr.iter().enumerate() {
        let Some(obj) = item.as_object() else {
            errors.push(format!(
                "{source}: verify.{field}[{idx}] must be an object."
            ));
            continue;
        };
        let id = obj
            .get("id")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty());
        let run = obj
            .get("run")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty());
        let Some(id) = id else {
            errors.push(format!(
                "{source}: verify.{field}[{idx}].id must be a non-empty string."
            ));
            continue;
        };
        let Some(run) = run else {
            errors.push(format!(
                "{source}: verify.{field}[{idx}].run must be a non-empty string."
            ));
            continue;
        };
        if !seen_ids.insert(id.to_string()) {
            errors.push(format!("{source}: duplicate verify check id \"{id}\"."));
            continue;
        }
        let name = obj
            .get("name")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or(id)
            .to_string();
        let scope = obj
            .get("scope")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from);
        let tier = match obj.get("tier") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => {
                let t = s.trim().to_ascii_lowercase();
                if matches!(t.as_str(), "simulated" | "real-host" | "adversarial") {
                    Some(t)
                } else {
                    errors.push(format!(
                        "{source}: verify.{field}[{idx}].tier must be simulated, real-host, or adversarial."
                    ));
                    None
                }
            }
            Some(_) => {
                errors.push(format!(
                    "{source}: verify.{field}[{idx}].tier must be a string."
                ));
                None
            }
        };
        let when_matchers = match obj.get("when") {
            Some(Value::Array(w)) if !w.is_empty() => {
                let mut ms = Vec::new();
                for (wi, pat_val) in w.iter().enumerate() {
                    match pat_val.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                        Some(pat) => match compile_glob_matcher(pat) {
                            Some(m) => ms.push(m),
                            None => errors.push(format!(
                                "{source}: verify.{field}[{idx}].when[{wi}] has invalid glob \"{pat}\"."
                            )),
                        },
                        None => errors.push(format!(
                            "{source}: verify.{field}[{idx}].when[{wi}] must be a non-empty string."
                        )),
                    }
                }
                ms
            }
            _ => {
                errors.push(format!(
                    "{source}: verify.{field}[{idx}].when must be a non-empty array of globs."
                ));
                continue;
            }
        };
        let needs = match obj.get("needs") {
            None | Some(Value::Null) => Vec::new(),
            Some(Value::Array(n)) => n
                .iter()
                .filter_map(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(String::from)
                .collect(),
            Some(_) => {
                errors.push(format!(
                    "{source}: verify.{field}[{idx}].needs must be an array of strings."
                ));
                Vec::new()
            }
        };
        out.push(VerifyCheck {
            id: id.to_string(),
            name,
            scope,
            tier,
            matchers: when_matchers,
            run: run.to_string(),
            needs,
        });
    }
}

fn load_prove_verify_config(
    root: &Path,
    git_ref: Option<&str>,
) -> (ProveVerifyConfig, Option<String>) {
    let (raw_opt, source) = read_pdd_json_text(root, git_ref);
    let Some(raw) = raw_opt else {
        return (ProveVerifyConfig::default(), None);
    };
    let src_label = source.clone().unwrap_or_else(|| "pdd.json".to_string());
    let parsed: Value = match serde_json::from_str(&raw) {
        Ok(v) => v,
        Err(_) => {
            return (
                ProveVerifyConfig {
                    configured: true,
                    source: Some(src_label.clone()),
                    errors: vec![format!("{src_label}: invalid JSON.")],
                    ..Default::default()
                },
                Some(raw),
            );
        }
    };
    let Some(verify_val) = parsed.get("verify").filter(|v| !v.is_null()) else {
        return (ProveVerifyConfig::default(), Some(raw));
    };
    let Some(obj) = verify_val.as_object() else {
        return (
            ProveVerifyConfig {
                configured: true,
                source: Some(src_label.clone()),
                errors: vec![format!("{src_label}: verify must be an object.")],
                ..Default::default()
            },
            Some(raw),
        );
    };

    let mut errors = Vec::new();
    let test = match obj.get("test") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if !s.trim().is_empty() => Some(s.trim().to_string()),
        Some(_) => {
            errors.push(format!(
                "{src_label}: verify.test must be a non-empty string."
            ));
            None
        }
    };
    let test_path_matchers = parse_glob_array(obj, "test_paths", &src_label, &mut errors);
    let trust_file_matchers = parse_glob_array(obj, "trust_files", &src_label, &mut errors);

    let mut checks = Vec::new();
    let mut seen_ids = HashSet::new();
    for field in ["checks", "paths"] {
        if let Some(val) = obj.get(field) {
            if let Some(arr) = val.as_array() {
                parse_checks_array(
                    arr,
                    field,
                    &src_label,
                    &mut seen_ids,
                    &mut checks,
                    &mut errors,
                );
            } else {
                errors.push(format!("{src_label}: verify.{field} must be an array."));
            }
        }
    }

    let configured = test.is_some()
        || !test_path_matchers.is_empty()
        || !trust_file_matchers.is_empty()
        || !checks.is_empty()
        || !errors.is_empty();
    (
        ProveVerifyConfig {
            configured,
            source: Some(src_label),
            test,
            test_path_matchers,
            trust_file_matchers,
            checks,
            errors,
        },
        Some(raw),
    )
}

/// Compare the `verify` section semantically (key-order independent).
fn raw_verify_fingerprint(raw_text: Option<&str>) -> Option<Result<Value, ()>> {
    let text = raw_text?;
    match serde_json::from_str::<Value>(text) {
        Ok(Value::Object(map)) => map.get("verify").cloned().map(Ok),
        Ok(_) => None,
        Err(_) => Some(Err(())),
    }
}

fn command_result_json(cmd: &str, r: &CommandResult, focused: bool) -> Value {
    let not_proved = r.timed_out || r.signal_terminated || r.missing_runner;
    let mut map = serde_json::Map::new();
    map.insert("command".into(), json!(cmd));
    if focused {
        map.insert("focused".into(), json!(true));
    }
    map.insert("ok".into(), json!(r.ok));
    map.insert("timedOut".into(), json!(r.timed_out));
    if not_proved {
        map.insert("notProved".into(), json!(true));
    }
    if r.missing_runner {
        map.insert("missingRunner".into(), json!(true));
    }
    if r.signal_terminated {
        map.insert("interrupted".into(), json!(true));
        map.insert("signal".into(), json!(r.signal_label()));
    }
    map.insert("exitCode".into(), json!(r.exit_code));
    map.insert("durationMs".into(), json!(r.duration_ms));
    map.insert("setupError".into(), json!(r.setup_error));
    map.insert("summary".into(), json!(r.summary));
    if r.timed_out && !r.tail_lines.is_empty() {
        map.insert("tailLines".into(), json!(r.tail_lines));
    }
    Value::Object(map)
}

fn emit_verify_outcome_text(
    step_lines: &mut Vec<String>,
    outcome: &str,
    dirty_warning: Option<&str>,
    not_proved_reasons: &[String],
    failed_errors: &[String],
) {
    if outcome == OUTCOME_PROVED {
        if let Some(warn) = dirty_warning {
            step_lines.push(warn.to_string());
            write_stderr_safe(&format!("{warn}\n"));
        }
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
        for err in failed_errors {
            write_stderr_safe(&format!("{err}\n"));
        }
        let n = failed_errors.len();
        write_stderr_safe(&format!(
            "Failed. {n} check{} failed.\n",
            if n == 1 { "" } else { "s" }
        ));
    }
}

pub fn run_prove(req: &ProveRequest<'_>) -> ProveOutput {
    let opts = ProveOptions {
        explicit_timeout_minutes: Some(req.timeout_minutes),
        ..Default::default()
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

    if req.test.is_some() || req.expect.is_some() || opts.exact_base || opts.expect_match.is_some()
    {
        return run_bug_contrast(&root, req, opts);
    }

    let (timeout_ms, timeout_label_mins) = match resolve_timeout_ms(req.timeout_minutes, opts) {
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
    let cli_version_check = check_repo_cli_version(&root, current_cli_version());

    let Some(base_sha) = base_sha else {
        let msg = format!(
            "Base ref \"{}\" could not be resolved locally; refusing to assume an empty diff.",
            base_ref.as_deref().unwrap_or("default")
        );
        let receipt = json!({
            "schema_version": "pdd.prove.v2",
            "mode": "verify",
            "outcome": OUTCOME_NOT_PROVED,
            "exit_code": EXIT_NOT_PROVED,
            "baseRef": base_ref,
            "baseSha": Value::Null,
            "headSha": head_sha,
            "trustBase": opts.trust_base,
            "includeUntracked": opts.include_untracked,
            "configSource": Value::Null,
            "touchedFiles": [],
            "completedPhases": [],
            "cliVersionCheck": cli_version_check.to_prove_json(),
            "lint": Value::Null,
            "diff": { "ok": false, "errors": [], "advisories": [] },
            "test": Value::Null,
            "checks": [],
            "paths": [],
            "notProvedReasons": [msg],
        });
        if req.json {
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            ));
        } else {
            let _ = write_stdout_epipe_safe(&format!(
                "Not proved. {msg}\nFix: pdd prove --base <branch> (for example: pdd prove --base HEAD~1)\n"
            ));
        }
        return ProveOutput {
            exit_code: EXIT_NOT_PROVED,
            outcome: OUTCOME_NOT_PROVED.to_string(),
            receipt: Some(receipt),
        };
    };

    let collected = match collect_diff(&root, &base_sha, opts.include_untracked) {
        Ok(c) => c,
        Err(msg) => {
            let receipt = json!({
                "schema_version": "pdd.prove.v2",
                "mode": "verify",
                "outcome": OUTCOME_NOT_PROVED,
                "exit_code": EXIT_NOT_PROVED,
                "baseRef": base_ref,
                "baseSha": base_sha,
                "headSha": head_sha,
                "notProvedReasons": [msg],
            });
            if req.json {
                let _ = write_stdout_epipe_safe(&format!(
                    "{}\n",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                ));
            } else {
                let _ = write_stdout_epipe_safe(&format!("Not proved. {msg}\n"));
            }
            return ProveOutput {
                exit_code: EXIT_NOT_PROVED,
                outcome: OUTCOME_NOT_PROVED.to_string(),
                receipt: Some(receipt),
            };
        }
    };

    let mut completed_phases: Vec<Value> = Vec::new();
    let mut not_proved_reasons: Vec<String> = Vec::new();

    // 1. Diff-scoped offline lint (never scans unrelated repo files).
    let repo_files = git_files(&root).unwrap_or_else(|_| collected.touched_files.clone());
    let mut lint_scope = resolve_lint_scope(&LintScopeRequest {
        root: &root,
        cwd: req.cwd,
        files: &repo_files,
        words: &[],
        diff_base_sha: Some(&base_sha),
        touched_files: Some(&collected.touched_files),
        diff_entries: Some(&collected.lite_entries),
        extra_deleted_paths: Some(&collected.deleted_paths),
        workspace_policy: None,
    });
    let effective_lint_files = lint_scope.effective_files().to_vec();
    let lint = lint_repo_project(ProjectLintRequest {
        root: &root,
        files: Some(&effective_lint_files),
        prompt_paths: None,
        test_paths: None,
        scope: Some(&mut lint_scope),
        config: None,
        workspace_policy: None,
        trust_base_ref: Some(&base_sha),
        enforce_base_trust: opts.trust_base,
        require_full_story_criteria: false,
    });
    completed_phases.push(json!({
        "phase": "lint",
        "status": if lint.ok() { "ok" } else { "failed" }
    }));

    // 2. Diff hygiene (focus markers, conflict markers, shadow binaries).
    let diff = analyze_diff_entries(&collected.spotlight_entries);
    let deleted_set: HashSet<&str> = collected.deleted_paths.iter().map(String::as_str).collect();
    let active_touched: Vec<String> = collected
        .touched_files
        .iter()
        .filter(|p| !deleted_set.contains(p.as_str()))
        .cloned()
        .collect();
    let shadow_bins = detect_shadow_binaries(Some(&root), &active_touched, Some(&base_sha));
    let mut diff_errors: Vec<String> = diff
        .errors()
        .iter()
        .map(|e| e.formatted().to_string())
        .collect();
    for hit in &shadow_bins {
        if !diff
            .errors()
            .iter()
            .any(|e| e.code() == "diff-shadow-bin" && e.path() == hit.path())
        {
            diff_errors.push(
                format_shadow_binary_error(hit.path(), Some(hit.source()), "pdd prove")
                    .formatted()
                    .to_string(),
            );
        }
    }
    let diff_ok = diff_errors.is_empty();
    completed_phases.push(json!({
        "phase": "diff",
        "status": if diff_ok { "ok" } else { "failed" }
    }));

    // 3. Load verify config (working tree by default; merge-base enforced when `--trust-base`).
    let (wt_verify, wt_raw) = load_prove_verify_config(&root, None);
    let config_errors = wt_verify.errors.clone();
    let mut untrusted_files: Vec<String> = Vec::new();
    let active_verify = if opts.trust_base {
        let (base_verify, base_raw) = load_prove_verify_config(&root, Some(&base_sha));
        let base_fp = raw_verify_fingerprint(base_raw.as_deref());
        let wt_fp = raw_verify_fingerprint(wt_raw.as_deref());
        if !base_verify.configured && wt_verify.configured {
            not_proved_reasons.push(
                "[trust-base-verify-config] verify config in pdd.json exists only in the working tree/branch and is not yet trusted on merge base; human review required."
                    .to_string(),
            );
        } else if base_verify.configured && wt_fp != base_fp {
            not_proved_reasons.push(
                "[trust-base-verify-config] Working-tree/branch edits to \"verify\" in pdd.json are not yet trusted on merge base; executed merge-base checks only."
                    .to_string(),
            );
        }
        if !lint.untrusted_config_overrides().is_empty() {
            not_proved_reasons.push(format!(
                "[trust-base-lint-config] Working-tree/branch lint overrides ({}) are not yet trusted on merge base; human review required.",
                lint.untrusted_config_overrides().join(", ")
            ));
        }
        untrusted_files = base_verify.matched_trust_files(&collected.touched_files);
        if !untrusted_files.is_empty() {
            not_proved_reasons.push(format!(
                "[trust-base-files] Working-tree/branch edits to verify.trust_files ({}) require human review before execution.",
                untrusted_files.join(", ")
            ));
        }
        base_verify
    } else {
        wt_verify
    };

    // 4. Worktree cleanliness check.
    let (status_failed, dirty, dirty_files, proof_scope) = inspect_worktree_status(&root);
    if opts.require_clean && (dirty || status_failed) {
        not_proved_reasons.push(format_require_clean_reason(status_failed, &dirty_files));
    }

    // 5. Match `verify.checks[]` / `verify.paths[]` against touched files (no denylist guessing).
    let matched_checks: Vec<(&VerifyCheck, Vec<String>)> = active_verify
        .checks
        .iter()
        .filter_map(|chk| {
            let files: Vec<String> = collected
                .touched_files
                .iter()
                .filter(|f| chk.matches_file(f))
                .cloned()
                .collect();
            (!files.is_empty()).then_some((chk, files))
        })
        .collect();

    let scrubbed_env = scrub_child_env(req.env);
    let exec_cfg = ExecConfig::with_timeout_ms(timeout_ms, true);
    let cap_env_hash: HashMap<String, String> = req
        .env
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let all_needs: Vec<String> = matched_checks
        .iter()
        .flat_map(|(c, _)| c.needs.iter().cloned())
        .collect();
    let cap_state = detect_host_capabilities(&all_needs, Some(&cap_env_hash));

    let commands_blocked = !shadow_bins.is_empty() || !untrusted_files.is_empty();
    let mut check_results: Vec<CheckRunResult> = Vec::new();
    let mut test_result: Option<Value> = None;
    let mut test_tier_meta: Option<(String, bool, bool)> = None;
    let mut test_failed_msg: Option<String> = None;
    let mut test_skipped_reason: Option<String> = None;

    let default_test_cmd = active_verify
        .test
        .clone()
        .or_else(|| detect_repo_test_command_with_env(&root, req.env));

    if !commands_blocked {
        // 5a. Run matched `verify.checks[]` / `verify.paths[]`.
        for (chk, matched_files) in &matched_checks {
            let tier =
                classify_verify_path_tier(chk.tier.as_deref(), chk.scope.as_deref()).to_string();
            let missing = cap_state.missing_for(&chk.needs);
            if !missing.is_empty() {
                not_proved_reasons.push(format!(
                    "Check \"{}\" ({}) skipped: missing required capability [{}].",
                    chk.id,
                    chk.name,
                    missing.join(", ")
                ));
                check_results.push(CheckRunResult {
                    id: chk.id.clone(),
                    name: chk.name.clone(),
                    scope: chk.scope.clone(),
                    tier,
                    run: chk.run.clone(),
                    matched_files: matched_files.clone(),
                    needs: chk.needs.clone(),
                    status: "not-proved".to_string(),
                    missing_capabilities: Some(missing),
                    interrupted: None,
                    signal: None,
                    timed_out: None,
                    missing_runner: None,
                    setup_error: None,
                    exit_code: None,
                    duration_ms: None,
                    ok: false,
                    summary: None,
                    tail_lines: None,
                });
                continue;
            }
            let r = exec_shell(&chk.run, &root, &scrubbed_env, &exec_cfg);
            let status = if r.timed_out {
                not_proved_reasons.push(format!(
                    "Check \"{}\" timed out after {timeout_label_mins} min (`{}`); rerun with --timeout MIN. Log tail: {}",
                    chk.id,
                    chk.run,
                    format_tail_snippet(&r.tail_lines)
                ));
                "not-proved"
            } else if r.signal_terminated {
                not_proved_reasons.push(format!(
                    "[check-interrupted] Check \"{}\" was interrupted by {} (`{}`) before it finished.",
                    chk.id,
                    r.signal_label(),
                    chk.run
                ));
                "not-proved"
            } else if r.missing_runner {
                let code_str = r
                    .exit_code
                    .map(|c| c.to_string())
                    .unwrap_or_else(|| "error".to_string());
                not_proved_reasons.push(format!(
                    "[check-runner-unavailable] Check \"{}\" runner unavailable (`{}`, exit {code_str}): {}",
                    chk.id,
                    chk.run,
                    if !r.setup_error.is_empty() { &r.setup_error } else { &r.summary }
                ));
                "not-proved"
            } else if r.ok {
                "proved"
            } else {
                "failed"
            };
            check_results.push(CheckRunResult {
                id: chk.id.clone(),
                name: chk.name.clone(),
                scope: chk.scope.clone(),
                tier,
                run: chk.run.clone(),
                matched_files: matched_files.clone(),
                needs: chk.needs.clone(),
                status: status.to_string(),
                missing_capabilities: None,
                interrupted: r.signal_terminated.then_some(true),
                signal: r.signal_terminated.then(|| r.signal_label()),
                timed_out: Some(r.timed_out),
                missing_runner: r.missing_runner.then_some(true),
                setup_error: (!r.setup_error.is_empty()).then(|| r.setup_error.clone()),
                exit_code: r.exit_code,
                duration_ms: Some(r.duration_ms),
                ok: r.ok,
                summary: Some(r.summary.clone()),
                tail_lines: (r.timed_out && !r.tail_lines.is_empty()).then(|| r.tail_lines.clone()),
            });
        }
        if !matched_checks.is_empty() {
            let total = check_results.len();
            let ok_n = check_results
                .iter()
                .filter(|c| c.status == "proved")
                .count();
            let fail_n = check_results
                .iter()
                .filter(|c| c.status == "failed")
                .count();
            let np_n = check_results
                .iter()
                .filter(|c| c.status == "not-proved")
                .count();
            let status_str = if fail_n > 0 {
                format!("{ok_n}/{total} ok, {fail_n} failed")
            } else if np_n > 0 {
                format!("{ok_n}/{total} ok, {np_n} not-proved")
            } else {
                format!("{ok_n}/{total} ok")
            };
            completed_phases.push(json!({ "phase": "checks", "status": status_str }));
        }

        // 5b. Run focused command OR scoped `verify.test` / auto-detected runner.
        let skip_by_test_paths = !opts.focused
            && !active_verify.test_path_matchers.is_empty()
            && !active_verify.matches_test_paths(&collected.touched_files);

        if let Some(ref focused_cmd) = opts.focused_command {
            let r = exec_shell(focused_cmd, &root, &scrubbed_env, &exec_cfg);
            let test_np = r.timed_out || r.signal_terminated || r.missing_runner;
            record_test_outcome(
                focused_cmd,
                &r,
                timeout_label_mins,
                &mut not_proved_reasons,
                &mut test_failed_msg,
                &mut completed_phases,
            );
            test_result = Some(command_result_json(focused_cmd, &r, true));
            test_tier_meta = Some((focused_cmd.clone(), r.ok, test_np));
        } else if opts.focused {
            test_skipped_reason = Some("--focused skipped repo-wide verify.test".to_string());
            completed_phases.push(json!({
                "phase": "test",
                "status": "skipped",
                "reason": "focused"
            }));
        } else if skip_by_test_paths {
            test_skipped_reason = Some("no touched files matched verify.test_paths".to_string());
            completed_phases.push(json!({
                "phase": "test",
                "status": "skipped",
                "reason": "test_paths"
            }));
        } else if let Some(ref tc) = default_test_cmd {
            let r = exec_shell(tc, &root, &scrubbed_env, &exec_cfg);
            let test_np = r.timed_out || r.signal_terminated || r.missing_runner;
            record_test_outcome(
                tc,
                &r,
                timeout_label_mins,
                &mut not_proved_reasons,
                &mut test_failed_msg,
                &mut completed_phases,
            );
            test_result = Some(command_result_json(tc, &r, false));
            test_tier_meta = Some((tc.clone(), r.ok, test_np));
        } else if matched_checks.is_empty() {
            not_proved_reasons.push(
                "No verify.test command configured in pdd.json and no standard test runner detected."
                    .to_string(),
            );
        }
    }

    // 6. Aggregate outcome.
    let mut failed_errors: Vec<String> = config_errors.clone();
    failed_errors.extend(lint.errors().iter().cloned());
    failed_errors.extend(diff_errors.iter().cloned());
    if let Some(msg) = test_failed_msg {
        failed_errors.push(msg);
    }
    for c in check_results.iter().filter(|c| c.status == "failed") {
        failed_errors.push(format!(
            "Check \"{}\" failed (`{}`, exit {}): {}",
            c.id,
            c.run,
            c.exit_code
                .map(|x| x.to_string())
                .unwrap_or_else(|| "null".to_string()),
            c.summary.as_deref().unwrap_or("")
        ));
    }

    let (outcome, exit_code) = if !failed_errors.is_empty() {
        (OUTCOME_FAILED, EXIT_FAILED)
    } else if !not_proved_reasons.is_empty() {
        (OUTCOME_NOT_PROVED, EXIT_NOT_PROVED)
    } else {
        (OUTCOME_PROVED, EXIT_PROVED)
    };

    // 7. Declarative proof-tier metadata.
    let test_tier_input = test_tier_meta
        .as_ref()
        .map(|(cmd, ok, not_proved)| ProofTierTestInput {
            command: cmd.as_str(),
            ok: *ok,
            timed_out: *not_proved,
        });
    let check_tier_inputs: Vec<ProofTierPathInput<'_>> = check_results
        .iter()
        .map(|c| ProofTierPathInput {
            id: c.id.as_str(),
            tier: Some(c.tier.as_str()),
            scope: c.scope.as_deref(),
            status: c.status.as_str(),
        })
        .collect();
    let proof_tiers = summarize_proof_tiers(test_tier_input.as_ref(), &check_tier_inputs);
    let proof_tiers_line = format_proof_tiers_line(&proof_tiers);

    let config_source: Option<String> = if active_verify.configured {
        active_verify.source.clone()
    } else if default_test_cmd.is_some() {
        Some("auto-detected".to_string())
    } else {
        None
    };

    let checks_json = serde_json::to_value(&check_results).unwrap_or_else(|_| json!([]));
    let mut rec = serde_json::Map::new();
    rec.insert("schema_version".into(), json!("pdd.prove.v2"));
    rec.insert("mode".into(), json!("verify"));
    rec.insert("outcome".into(), json!(outcome));
    rec.insert("exit_code".into(), json!(exit_code));
    rec.insert("baseRef".into(), json!(base_ref));
    rec.insert("baseSha".into(), json!(base_sha));
    rec.insert("headSha".into(), json!(head_sha));
    rec.insert("trustBase".into(), json!(opts.trust_base));
    rec.insert("includeUntracked".into(), json!(opts.include_untracked));
    rec.insert("dirty".into(), json!(dirty));
    rec.insert("proofScope".into(), json!(proof_scope));
    if !dirty_files.is_empty() {
        let truncated: Vec<&String> = dirty_files.iter().take(12).collect();
        rec.insert("dirtyFiles".into(), json!(truncated));
    }
    rec.insert("configSource".into(), json!(config_source));
    if !config_errors.is_empty() {
        rec.insert("configErrors".into(), json!(config_errors));
    }
    if !untrusted_files.is_empty() {
        rec.insert("untrustedFiles".into(), json!(untrusted_files));
    }
    rec.insert("touchedFiles".into(), json!(collected.touched_files));
    rec.insert("completedPhases".into(), json!(completed_phases));
    rec.insert("cliVersionCheck".into(), cli_version_check.to_prove_json());
    rec.insert(
        "lint".into(),
        json!({ "ok": lint.ok(), "errors": lint.errors(), "warnings": lint.warnings() }),
    );
    rec.insert(
        "diff".into(),
        json!({ "ok": diff_ok, "errors": diff_errors, "advisories": diff.advisories() }),
    );
    rec.insert("test".into(), test_result.unwrap_or(Value::Null));
    if let Some(ref skip_reason) = test_skipped_reason {
        rec.insert("testSkippedReason".into(), json!(skip_reason));
    }
    rec.insert("checks".into(), checks_json.clone());
    rec.insert("paths".into(), checks_json);
    rec.insert(
        "proofTiers".into(),
        serde_json::to_value(&proof_tiers).unwrap_or(Value::Null),
    );
    rec.insert("notProvedReasons".into(), json!(not_proved_reasons));
    let receipt = Value::Object(rec);

    let dirty_warning = if dirty && !opts.require_clean && exit_code == EXIT_PROVED {
        Some(format_dirty_worktree_warning(&dirty_files))
    } else {
        None
    };

    if req.json {
        if let Some(ref warn) = dirty_warning {
            write_stderr_safe(&format!("{warn}\n"));
        }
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

    let base_ref_disp = base_ref.as_deref().unwrap_or("base");
    let sha7 = &base_sha[..base_sha.len().min(7)];
    let mut step_lines = vec![format!(
        "Compared with {base_ref_disp} ({sha7}){scope_suffix}:"
    )];
    step_lines.extend(cli_version_check.warning_lines("  ⚠ CLI version: ", "    fix: "));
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
    } else if let Some(ref skip_reason) = test_skipped_reason {
        step_lines.push(format!("  – Tests skipped ({skip_reason})"));
    } else if commands_blocked {
        step_lines.push("  – Tests withheld".to_string());
    } else if default_test_cmd.is_some() {
        step_lines.push("  – Tests not run".to_string());
    } else {
        step_lines.push("  – Tests none detected".to_string());
    }

    if check_results.is_empty() {
        step_lines.push("  – Checks none matched".to_string());
    } else {
        let ok_n = check_results
            .iter()
            .filter(|c| c.status == "proved")
            .count();
        let fail_n = check_results
            .iter()
            .filter(|c| c.status == "failed")
            .count();
        let total = check_results.len();
        if fail_n > 0 {
            step_lines.push(format!(
                "  ✗ Checks {ok_n}/{total} passed ({fail_n} failed)"
            ));
        } else if ok_n == total {
            step_lines.push(format!(
                "  ✓ Checks {total} check{} passed",
                if total == 1 { "" } else { "s" }
            ));
        } else {
            step_lines.push(format!("  – Checks {ok_n}/{total} passed"));
        }
    }
    if opts.verbose {
        step_lines.push(proof_tiers_line);
    }

    emit_verify_outcome_text(
        &mut step_lines,
        outcome,
        dirty_warning.as_deref(),
        &not_proved_reasons,
        &failed_errors,
    );

    ProveOutput {
        exit_code,
        outcome: outcome.to_string(),
        receipt: Some(receipt),
    }
}

fn record_test_outcome(
    cmd: &str,
    r: &CommandResult,
    timeout_label_mins: i32,
    not_proved_reasons: &mut Vec<String>,
    test_failed_msg: &mut Option<String>,
    completed_phases: &mut Vec<Value>,
) {
    if r.timed_out {
        not_proved_reasons.push(format!(
            "Test suite timed out after {timeout_label_mins} min (`{cmd}`); rerun with --timeout MIN. Log tail: {}",
            format_tail_snippet(&r.tail_lines)
        ));
        completed_phases.push(json!({ "phase": "test", "status": "timeout" }));
    } else if r.signal_terminated {
        let detail = format_teaching_detail(
            &format!(
                "Test suite was interrupted by {} (`{cmd}`) before it finished; its result is unknown",
                r.signal_label()
            ),
            "Rerun without interrupting the test suite; pass --timeout MIN for a hard per-step limit",
            "pdd prove",
        );
        not_proved_reasons.push(format!("[test-interrupted] {detail}"));
        completed_phases.push(json!({ "phase": "test", "status": "interrupted" }));
    } else if r.missing_runner {
        let exit_label = r
            .exit_code
            .map(|c| c.to_string())
            .unwrap_or_else(|| "error".to_string());
        let cause = if !r.setup_error.is_empty() {
            r.setup_error.as_str()
        } else if !r.summary.is_empty() {
            r.summary.as_str()
        } else {
            "command failed to start"
        };
        let detail = format_teaching_detail(
            &format!("Test runner unavailable or environment setup failed (`{cmd}`, exit {exit_label}): {cause}"),
            "Install the test runner on PATH, create a repo-local environment (such as .venv), or configure \"verify\": { \"test\": \"<command>\" } in pdd.json",
            "pdd prove",
        );
        not_proved_reasons.push(format!("[test-runner-unavailable] {detail}"));
        completed_phases.push(json!({ "phase": "test", "status": "not-proved" }));
    } else if r.ok {
        completed_phases.push(json!({ "phase": "test", "status": "ok" }));
    } else {
        let exit_str = r
            .exit_code
            .map(|c| c.to_string())
            .unwrap_or_else(|| "null".to_string());
        *test_failed_msg = Some(format!(
            "Test suite failed (`{cmd}`, exit {exit_str}): {}",
            r.summary
        ));
        completed_phases.push(json!({ "phase": "test", "status": "failed" }));
    }
}

#[cfg(test)]
mod tests {
    use super::raw_verify_fingerprint;

    #[test]
    fn verify_fingerprint_ignores_key_order_but_sees_real_changes() {
        let base = raw_verify_fingerprint(Some(r#"{"verify":{"checks":["a"],"test":"npm test"}}"#));
        let moved = raw_verify_fingerprint(Some(
            r#"{"x":1,"verify":{"test":"npm test","checks":["a"]}}"#,
        ));
        let edited =
            raw_verify_fingerprint(Some(r#"{"verify":{"test":"npm run x","checks":["a"]}}"#));
        assert_eq!(base, moved);
        assert_ne!(base, edited);
        assert_eq!(raw_verify_fingerprint(Some("{")), Some(Err(())));
        assert_eq!(raw_verify_fingerprint(Some("{}")), None);
    }
}

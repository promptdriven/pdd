// Prompt: prompts/cli/prove.prompt.md

//! Clean, predictable `pdd prove` verification runner (`pdd.prove.v2`).
//!
//! - Tracked-only `git diff` by default (`--include-untracked` opt-in; `--require-clean` aborts
//!   immediately before executing any recipe or test).
//! - Unified diff-scoped offline `pdd lint` gate (identical to `pdd lint`, including Story
//!   coverage `unchecked-criteria` and runtime preflight refusals).
//! - Unified `pdd-core::verify_paths` config reader supporting `verify.checks[]` (alias
//!   `verify.paths[]`), `verify.test`, `verify.test_paths`, `verify.formal_command`, and
//!   `verify.trust_files[]`.
//! - Clean `--focused` (skip repo-wide test when checks cover changed code/tests) and
//!   `--focused <cmd>` execution with changed-test evidence enforcement.
//! - Merge-base trust by default (`--trust-base` accepted as an explicit alias): enforces
//!   `<base_sha>:pdd.json` `verify`, `verify.trust_files[]`, and base lint overrides.
//!   `--trust-worktree` opts out for local iteration while still refusing `Proved` when
//!   working-tree `verify` differs from merge-base or `verify.trust_files[]` changed.

use crate::contrast::run_bug_contrast;
pub use crate::detect::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe, resolve_local_venv_pytest,
};
use crate::exec::{exec_shell, format_tail_snippet, CommandResult, ExecConfig};
use crate::types::{
    format_require_clean_reason, inspect_worktree_status, list_untracked_files, resolve_timeout_ms,
};
pub use crate::types::{
    ProveOptions, ProveOutput, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED, EXIT_PROVED, EXIT_USAGE,
    OUTCOME_FAILED, OUTCOME_NOT_PROVED, OUTCOME_PROVED,
};
use pdd_core::cli_version::{check_repo_cli_version, current_cli_version};
use pdd_core::ownership::is_test_owned_path;
use pdd_core::verify_paths::{
    check_command_covers_test_file, classify_verify_path_tier, detect_host_capabilities,
    format_proof_tiers_line, load_verify_config, summarize_proof_tiers, ProofTierPathInput,
    ProofTierTestInput, VerifyLoadStatus, VerifyPathRecipe,
};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{
    git_exec, git_files, git_root, merge_base, resolve_commit, resolve_default_base_ref,
    split_null_tokens,
};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::{cause_text, format_teaching_detail, scrub_child_env};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_infra::test_paths::{is_colocated_test_path, is_test_target_file, NON_SCENARIO_TEST_DIRS};
use pdd_lint::rules::diff_spotlight::{
    analyze_diff_entries, detect_shadow_binaries, format_shadow_binary_error, DiffSpotlightEntry,
};
use pdd_lint::rules::scope::{resolve_lint_scope, DiffEntryLite, LintScopeRequest};
use pdd_lint::runner::run_offline_lint_gate;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

const NON_EXECUTABLE_EXTENSIONS: &[&str] = &[
    ".json", ".jsonl", ".md", ".mdx", ".txt", ".yml", ".yaml", ".toml", ".ini", ".cfg", ".snap",
    ".svg", ".png", ".jpg", ".jpeg", ".gif", ".webp", ".pdf", ".csv", ".tsv", ".xml", ".html",
    ".css", ".lock", ".sql",
];

const HELPER_DIR_NAMES: &[&str] = &["common", "helpers", "helper", "support"];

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

fn is_changed_test_file(path: &str) -> bool {
    if !is_canonical_repo_path(path) {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if NON_EXECUTABLE_EXTENSIONS
        .iter()
        .any(|ext| lower.ends_with(ext))
    {
        return false;
    }
    let parts: Vec<&str> = lower.split('/').collect();
    if parts.len() > 1 {
        let dirs = &parts[..parts.len() - 1];
        if dirs
            .iter()
            .any(|seg| NON_SCENARIO_TEST_DIRS.contains(seg) || HELPER_DIR_NAMES.contains(seg))
        {
            return false;
        }
    }
    if is_test_target_file(path) || is_colocated_test_path(path) {
        return true;
    }
    if is_test_owned_path(path) {
        let base = parts.last().copied().unwrap_or("");
        if lower.ends_with(".rs") {
            return !matches!(base, "mod.rs" | "lib.rs" | "main.rs");
        }
        return base.ends_with(".py")
            || base.ends_with(".js")
            || base.ends_with(".mjs")
            || base.ends_with(".cjs")
            || base.ends_with(".ts")
            || base.ends_with(".tsx")
            || base.ends_with(".jsx")
            || base.ends_with(".go")
            || base.ends_with(".rb")
            || base.ends_with(".sh")
            || base.ends_with(".java")
            || base.ends_with(".kt")
            || base.ends_with(".swift");
    }
    false
}

/// Returns true when `path` is a code or executable test file (excludes docs, prompts,
/// contracts, CI workflows, verify helper scripts, and static assets).
fn is_code_or_test_file(path: &str) -> bool {
    if is_changed_test_file(path) {
        return true;
    }
    let lower = path.to_ascii_lowercase();
    !(lower.starts_with("docs/")
        || lower.starts_with("prompts/")
        || lower.starts_with("user_stories/")
        || lower.starts_with("contracts/")
        || lower.starts_with("product/")
        || lower.starts_with("skills/")
        || lower.starts_with(".github/")
        || lower.starts_with("verify/")
        || NON_EXECUTABLE_EXTENSIONS
            .iter()
            .any(|ext| lower.ends_with(ext)))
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

fn read_pdd_json_raw(root: &Path, git_ref: Option<&str>) -> Option<String> {
    if let Some(gref) = git_ref {
        let show = git_exec(root, &["show", &format!("{gref}:pdd.json")]);
        show.ok().then(|| show.stdout_utf8())
    } else {
        read_safe_utf8(root, "pdd.json", DEFAULT_MAX_FILE_BYTES)
    }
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
    if opts.trust_base && opts.trust_worktree {
        write_stderr_safe(
            "pdd prove cannot combine --trust-base and --trust-worktree.\nFix: omit both for default merge-base trust, or pass only --trust-worktree for local iteration.\n",
        );
        return ProveOutput {
            exit_code: EXIT_USAGE,
            outcome: OUTCOME_FAILED.to_string(),
            receipt: None,
        };
    }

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

    if req.test.is_some()
        || req.expect.is_some()
        || opts.exact_base
        || opts.no_overlay
        || opts.expect_match.is_some()
    {
        return run_bug_contrast(&root, req, opts);
    }

    let (timeout_ms, timeout_label_mins) = match resolve_timeout_ms(req.timeout_minutes, opts) {
        Ok(v) => v,
        Err(out) => return out,
    };

    let trust_base = !opts.trust_worktree;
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
            "trustBase": trust_base,
            "trustWorktree": opts.trust_worktree,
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

    // 0. Check worktree cleanliness FIRST so `--require-clean` aborts immediately before
    // executing any check or test recipe on an uncommitted working tree.
    let (status_failed, dirty, dirty_files, proof_scope) = inspect_worktree_status(&root);
    if opts.require_clean && (dirty || status_failed) {
        let reason_msg = format_require_clean_reason(status_failed, &dirty_files);
        let mut rec = serde_json::Map::new();
        rec.insert("schema_version".into(), json!("pdd.prove.v2"));
        rec.insert("mode".into(), json!("verify"));
        rec.insert("outcome".into(), json!(OUTCOME_NOT_PROVED));
        rec.insert("exit_code".into(), json!(EXIT_NOT_PROVED));
        rec.insert("baseRef".into(), json!(base_ref));
        rec.insert("baseSha".into(), json!(base_sha));
        rec.insert("headSha".into(), json!(head_sha));
        rec.insert("trustBase".into(), json!(trust_base));
        rec.insert("trustWorktree".into(), json!(opts.trust_worktree));
        rec.insert("includeUntracked".into(), json!(opts.include_untracked));
        rec.insert("dirty".into(), json!(dirty));
        rec.insert("proofScope".into(), json!(proof_scope));
        if !dirty_files.is_empty() {
            let truncated: Vec<&String> = dirty_files.iter().take(12).collect();
            rec.insert("dirtyFiles".into(), json!(truncated));
        }
        rec.insert("completedPhases".into(), json!([]));
        rec.insert("cliVersionCheck".into(), cli_version_check.to_prove_json());
        rec.insert("test".into(), Value::Null);
        rec.insert("checks".into(), json!([]));
        rec.insert("paths".into(), json!([]));
        rec.insert("notProvedReasons".into(), json!([reason_msg]));
        let receipt = Value::Object(rec);
        if req.json {
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            ));
        } else {
            let base_ref_disp = base_ref.as_deref().unwrap_or("base");
            let sha7 = &base_sha[..base_sha.len().min(7)];
            let mut step_lines = vec![format!(
                "Compared with {base_ref_disp} ({sha7}) (uncommitted changes):"
            )];
            emit_verify_outcome_text(
                &mut step_lines,
                OUTCOME_NOT_PROVED,
                None,
                &[reason_msg],
                &[],
            );
        }
        return ProveOutput {
            exit_code: EXIT_NOT_PROVED,
            outcome: OUTCOME_NOT_PROVED.to_string(),
            receipt: Some(receipt),
        };
    }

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

    // 1. Unified diff-scoped offline lint gate (identical to `pdd lint`: structural rules +
    // Story coverage `unchecked-criteria` + runtime preflight refusals).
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
    let (lint_ok, lint_errors, lint_warnings, untrusted_lint_overrides) =
        match run_offline_lint_gate(
            &root,
            &mut lint_scope,
            Some(&base_sha),
            trust_base,
            true,
            false,
        ) {
            Ok(gate) => (
                gate.ok,
                gate.errors,
                gate.warnings,
                gate.untrusted_config_overrides,
            ),
            Err(ws_err) => (
                false,
                vec![format!("Local lint failed. Reason: {}", ws_err.message())],
                Vec::new(),
                Vec::new(),
            ),
        };
    completed_phases.push(json!({
        "phase": "lint",
        "status": if lint_ok { "ok" } else { "failed" }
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

    // 3. Load verify config via unified `pdd_core::verify_paths::load_verify_config`
    // (merge-base enforced by default; `--trust-worktree` opts out for local iteration
    // while still refusing `Proved` when working-tree `verify` differs from merge-base
    // or `verify.trust_files[]` changed).
    let base_verify = load_verify_config(&root, Some(&base_sha));
    let wt_verify = load_verify_config(&root, None);
    let base_raw = read_pdd_json_raw(&root, Some(&base_sha));
    let wt_raw = read_pdd_json_raw(&root, None);
    let base_fp = raw_verify_fingerprint(base_raw.as_deref());
    let wt_fp = raw_verify_fingerprint(wt_raw.as_deref());
    let wt_unreadable_or_invalid = matches!(
        wt_verify.load_status(),
        VerifyLoadStatus::Unreadable | VerifyLoadStatus::Invalid
    );
    let untrusted_files: Vec<String>;
    let mut trust_base_blocked = false;
    let active_verify = if trust_base {
        if matches!(
            base_verify.load_status(),
            VerifyLoadStatus::Unreadable | VerifyLoadStatus::Invalid
        ) {
            trust_base_blocked = true;
            let state = if *base_verify.load_status() == VerifyLoadStatus::Unreadable {
                "unreadable"
            } else {
                "invalid"
            };
            not_proved_reasons.push(format!(
                "[trust-base-verify-config] Merge-base pdd.json verify config is {state}; refusing to execute repository commands."
            ));
        } else if !base_verify.is_configured()
            && (wt_verify.is_configured() || wt_unreadable_or_invalid)
        {
            not_proved_reasons.push(
                "[trust-base-verify-config] verify config in pdd.json exists only in the working tree/branch and is not yet trusted on merge base; human review required."
                    .to_string(),
            );
        } else if base_verify.is_configured() && (wt_unreadable_or_invalid || wt_fp != base_fp) {
            not_proved_reasons.push(
                "[trust-base-verify-config] Working-tree/branch edits to \"verify\" in pdd.json are not yet trusted on merge base; executed merge-base checks only."
                    .to_string(),
            );
        }
        if !untrusted_lint_overrides.is_empty() {
            not_proved_reasons.push(format!(
                "[trust-base-lint-config] Working-tree/branch lint overrides ({}) are not yet trusted on merge base; human review required.",
                untrusted_lint_overrides.join(", ")
            ));
        }
        untrusted_files = base_verify.matched_trust_files(&collected.touched_files);
        if !untrusted_files.is_empty() {
            not_proved_reasons.push(format!(
                "[trust-base-files] Working-tree/branch edits to verify.trust_files ({}) require human review before execution.",
                untrusted_files.join(", ")
            ));
        }
        if opts.focused_command.is_some() {
            trust_base_blocked = true;
            not_proved_reasons.push(
                "[trust-base-focused-command] Custom --focused CMD overrides are disallowed under merge-base trust; run merge-base checks, full verify.test, or pass --trust-worktree for local iteration."
                    .to_string(),
            );
        }
        base_verify
    } else {
        if matches!(
            base_verify.load_status(),
            VerifyLoadStatus::Unreadable | VerifyLoadStatus::Invalid
        ) {
            let state = if *base_verify.load_status() == VerifyLoadStatus::Unreadable {
                "unreadable"
            } else {
                "invalid"
            };
            not_proved_reasons.push(format!(
                "[trust-worktree-verify-config] --trust-worktree used working-tree pdd.json while merge-base pdd.json verify config is {state}; merge-base trust is required for Proved."
            ));
        } else if !base_verify.is_configured()
            && (wt_verify.is_configured() || wt_unreadable_or_invalid)
        {
            not_proved_reasons.push(
                "[trust-worktree-verify-config] --trust-worktree used untrusted working-tree \"verify\" config in pdd.json that does not exist on merge base; human review required before Proved."
                    .to_string(),
            );
        } else if base_verify.is_configured() && (wt_unreadable_or_invalid || wt_fp != base_fp) {
            not_proved_reasons.push(
                "[trust-worktree-verify-config] --trust-worktree used untrusted working-tree \"verify\" config in pdd.json that differs from merge base; human review required before Proved."
                    .to_string(),
            );
        }
        let mut trust_file_set: BTreeSet<String> = base_verify
            .matched_trust_files(&collected.touched_files)
            .into_iter()
            .collect();
        for f in wt_verify.matched_trust_files(&collected.touched_files) {
            trust_file_set.insert(f);
        }
        untrusted_files = trust_file_set.into_iter().collect();
        if !untrusted_files.is_empty() {
            not_proved_reasons.push(format!(
                "[trust-worktree-files] --trust-worktree executed with working-tree edits to verify.trust_files ({}); human review required before Proved.",
                untrusted_files.join(", ")
            ));
        }
        wt_verify
    };

    let mut config_errors: Vec<String> = active_verify.errors().to_vec();
    let config_blocked = matches!(
        active_verify.load_status(),
        VerifyLoadStatus::Invalid | VerifyLoadStatus::Unreadable
    );
    if *active_verify.load_status() == VerifyLoadStatus::Invalid && config_errors.is_empty() {
        config_errors.push(format!(
            "{}: verify config is invalid.",
            active_verify.source().unwrap_or("pdd.json")
        ));
    }
    if !trust_base && *active_verify.load_status() == VerifyLoadStatus::Unreadable {
        not_proved_reasons.push(format!(
            "[verify-config-unreadable] {} is unreadable; refusing to fall back to auto-detected test commands.",
            active_verify.source().unwrap_or("pdd.json")
        ));
    }

    // 4. Match `verify.checks[]` / `verify.paths[]` against touched files (no denylist guessing).
    let matched_checks: Vec<(&VerifyPathRecipe, Vec<String>)> = active_verify
        .checks()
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

    let changed_test_files: Vec<String> = active_touched
        .iter()
        .filter(|p| is_changed_test_file(p))
        .cloned()
        .collect();
    let deleted_test_files: Vec<String> = collected
        .spotlight_entries
        .iter()
        .filter_map(|e| {
            let deleted_test = (e.status == "D" && is_changed_test_file(&e.old_path))
                || (e.status.starts_with('R')
                    && is_changed_test_file(&e.old_path)
                    && !is_changed_test_file(&e.new_path));
            deleted_test.then(|| e.old_path.clone())
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let changed_code_files: Vec<String> = collected
        .touched_files
        .iter()
        .filter(|p| is_code_or_test_file(p) && !is_changed_test_file(p))
        .cloned()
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
        .flat_map(|(c, _)| c.needs().iter().cloned())
        .collect();
    let cap_state = detect_host_capabilities(&all_needs, Some(&cap_env_hash));

    let commands_blocked = !shadow_bins.is_empty()
        || (trust_base && !untrusted_files.is_empty())
        || trust_base_blocked
        || config_blocked;
    let mut check_results: Vec<CheckRunResult> = Vec::new();
    let mut test_result: Option<Value> = None;
    let mut test_tier_meta: Option<(String, bool, bool)> = None;
    let mut test_failed_msg: Option<String> = None;
    let mut test_skipped_reason: Option<String> = None;
    let mut formal_result: Option<Value> = None;
    let mut formal_failed_msg: Option<String> = None;
    let mut full_test_ran = false;
    let mut focused_cmd_ran = false;
    let mut unverified_changed_tests: Vec<String> = Vec::new();
    let mut uncovered_focused_files: Vec<String> = Vec::new();
    let mut uncovered_changed_files: Vec<String> = Vec::new();

    let default_test_cmd = if config_blocked {
        None
    } else {
        active_verify
            .test_cmd()
            .map(String::from)
            .or_else(|| detect_repo_test_command_with_env(&root, req.env))
    };

    if !commands_blocked {
        // 4a. Run matched `verify.checks[]` / `verify.paths[]`.
        for (chk, matched_files) in &matched_checks {
            let tier = classify_verify_path_tier(chk.tier(), chk.scope()).to_string();
            let missing = cap_state.missing_for(chk.needs());
            if !missing.is_empty() {
                not_proved_reasons.push(format!(
                    "Check \"{}\" ({}) skipped: missing required capability [{}].",
                    chk.id(),
                    chk.name(),
                    missing.join(", ")
                ));
                check_results.push(CheckRunResult {
                    id: chk.id().to_string(),
                    name: chk.name().to_string(),
                    scope: chk.scope().map(String::from),
                    tier,
                    run: chk.run().to_string(),
                    matched_files: matched_files.clone(),
                    needs: chk.needs().to_vec(),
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
            let r = exec_shell(chk.run(), &root, &scrubbed_env, &exec_cfg);
            let status = if r.timed_out {
                not_proved_reasons.push(format!(
                    "Check \"{}\" timed out after {timeout_label_mins} min (`{}`); rerun with --timeout MIN. Log tail: {}",
                    chk.id(),
                    chk.run(),
                    format_tail_snippet(&r.tail_lines)
                ));
                "not-proved"
            } else if r.signal_terminated {
                not_proved_reasons.push(format!(
                    "[check-interrupted] Check \"{}\" was interrupted by {} (`{}`) before it finished.",
                    chk.id(),
                    r.signal_label(),
                    chk.run()
                ));
                "not-proved"
            } else if r.missing_runner {
                let code_str = r
                    .exit_code
                    .map(|c| c.to_string())
                    .unwrap_or_else(|| "error".to_string());
                not_proved_reasons.push(format!(
                    "[check-runner-unavailable] Check \"{}\" runner unavailable (`{}`, exit {code_str}): {}",
                    chk.id(),
                    chk.run(),
                    if !r.setup_error.is_empty() {
                        &r.setup_error
                    } else {
                        &r.summary
                    }
                ));
                "not-proved"
            } else if r.ok {
                "proved"
            } else {
                "failed"
            };
            check_results.push(CheckRunResult {
                id: chk.id().to_string(),
                name: chk.name().to_string(),
                scope: chk.scope().map(String::from),
                tier,
                run: chk.run().to_string(),
                matched_files: matched_files.clone(),
                needs: chk.needs().to_vec(),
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

        // 4b. Run focused command OR scoped `verify.test` / auto-detected runner.
        let is_test_covered_by_passed_check = |test_file: &str| {
            check_results.iter().any(|c| {
                c.status == "proved"
                    && c.matched_files.iter().any(|m| m == test_file)
                    && check_command_covers_test_file(&c.run, test_file)
            })
        };
        let all_changed_tests_covered_by_checks = deleted_test_files.is_empty()
            && changed_test_files
                .iter()
                .all(|t| is_test_covered_by_passed_check(t));

        // Never skip `verify.test` via `verify.test_paths` when a changed or deleted test
        // file lacks passing test-executing check coverage.
        let skip_by_test_paths = !opts.focused
            && !active_verify.test_paths().is_empty()
            && !active_verify.matches_test_paths(&collected.touched_files)
            && all_changed_tests_covered_by_checks;

        if let Some(ref focused_cmd) = opts.focused_command {
            focused_cmd_ran = true;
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
            full_test_ran = true;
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
        } else if matched_checks.is_empty() && active_verify.formal_command().is_none() {
            not_proved_reasons.push(
                "No verify.test command configured in pdd.json and no standard test runner detected."
                    .to_string(),
            );
        }

        // 4b-formal. Execute configured `verify.formal_command` (never silently skip it).
        if let Some(formal_cmd) = active_verify.formal_command() {
            let r = exec_shell(formal_cmd, &root, &scrubbed_env, &exec_cfg);
            record_formal_outcome(
                formal_cmd,
                &r,
                timeout_label_mins,
                &mut not_proved_reasons,
                &mut formal_failed_msg,
                &mut completed_phases,
            );
            formal_result = Some(command_result_json(formal_cmd, &r, false));
        }

        // 4c. Require execution evidence for changed/deleted test files and uncovered code edits.
        if !full_test_ran && !focused_cmd_ran {
            let mut unverified_set: BTreeSet<String> = changed_test_files
                .iter()
                .filter(|t| !is_test_covered_by_passed_check(t))
                .cloned()
                .collect();
            for dt in &deleted_test_files {
                unverified_set.insert(dt.clone());
            }
            unverified_changed_tests = unverified_set.into_iter().collect();
            if !unverified_changed_tests.is_empty() {
                let detail = format_teaching_detail(
                    &format!(
                        "Changed or deleted test file(s) were not verified because repo-wide verify.test was skipped and no passing test-executing verify.checks/verify.paths entry covers them: {}",
                        unverified_changed_tests.join(", ")
                    ),
                    "Add a test-executing verify.checks/verify.paths entry matching these test file(s), pass --trust-worktree --focused CMD for local iteration, or rerun without --focused",
                    "pdd prove",
                );
                not_proved_reasons.push(format!("[unverified-changed-tests] {detail}"));
            }
            let matched_check_files: HashSet<&str> = matched_checks
                .iter()
                .flat_map(|(_, files)| files.iter().map(String::as_str))
                .collect();
            let uncovered_code_files: Vec<String> = changed_code_files
                .iter()
                .filter(|f| !matched_check_files.contains(f.as_str()))
                .cloned()
                .collect();
            if opts.focused {
                uncovered_focused_files = uncovered_code_files;
                if matched_checks.is_empty() && !changed_code_files.is_empty() {
                    let detail = format_teaching_detail(
                        "--focused skipped repo-wide verify.test, but no verify.checks/verify.paths entry matched the changed code/test files",
                        "Add a matching verify.checks/verify.paths entry, pass --focused CMD, or rerun without --focused to run verify.test",
                        "pdd prove",
                    );
                    not_proved_reasons.push(format!("[focused-no-checks-matched] {detail}"));
                } else if !uncovered_focused_files.is_empty() {
                    let detail = format_teaching_detail(
                        &format!(
                            "--focused skipped repo-wide verify.test, but changed code file(s) have no matching verify.checks/verify.paths entry: {}",
                            uncovered_focused_files.join(", ")
                        ),
                        "Add matching verify.checks/verify.paths entries for all changed code files, pass --focused CMD, or rerun without --focused to run verify.test",
                        "pdd prove",
                    );
                    not_proved_reasons.push(format!("[focused-uncovered-files] {detail}"));
                }
            } else if !uncovered_code_files.is_empty() {
                uncovered_changed_files = uncovered_code_files;
                let reason_prefix = if skip_by_test_paths {
                    "Changed code file(s) fell outside verify.test_paths and had no matching verify.checks/verify.paths entry"
                } else {
                    "Changed code file(s) were not covered by verify.test or any matching verify.checks/verify.paths entry"
                };
                let detail = format_teaching_detail(
                    &format!("{reason_prefix}: {}", uncovered_changed_files.join(", ")),
                    "Expand verify.test_paths or add matching verify.checks/verify.paths entries in pdd.json so every changed code file is verified",
                    "pdd prove",
                );
                not_proved_reasons.push(format!("[uncovered-changed-files] {detail}"));
            }
        }
    }

    // 5. Aggregate outcome.
    let mut failed_errors: Vec<String> = config_errors.clone();
    failed_errors.extend(lint_errors.iter().cloned());
    failed_errors.extend(diff_errors.iter().cloned());
    if let Some(msg) = test_failed_msg {
        failed_errors.push(msg);
    }
    if let Some(msg) = formal_failed_msg {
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

    // 6. Declarative proof-tier metadata.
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

    let config_source: Option<String> = if active_verify.is_configured() || config_blocked {
        active_verify.source().map(String::from)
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
    rec.insert("trustBase".into(), json!(trust_base));
    rec.insert("trustWorktree".into(), json!(opts.trust_worktree));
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
    if !unverified_changed_tests.is_empty() {
        rec.insert(
            "unverifiedChangedTests".into(),
            json!(unverified_changed_tests),
        );
    }
    if !uncovered_focused_files.is_empty() {
        rec.insert(
            "uncoveredFocusedFiles".into(),
            json!(uncovered_focused_files),
        );
    }
    if !uncovered_changed_files.is_empty() {
        rec.insert(
            "uncoveredChangedFiles".into(),
            json!(uncovered_changed_files),
        );
    }
    rec.insert("touchedFiles".into(), json!(collected.touched_files));
    rec.insert("completedPhases".into(), json!(completed_phases));
    rec.insert("cliVersionCheck".into(), cli_version_check.to_prove_json());
    rec.insert(
        "lint".into(),
        json!({ "ok": lint_ok, "errors": lint_errors, "warnings": lint_warnings }),
    );
    rec.insert(
        "diff".into(),
        json!({ "ok": diff_ok, "errors": diff_errors, "advisories": diff.advisories() }),
    );
    rec.insert("test".into(), test_result.unwrap_or(Value::Null));
    if let Some(ref skip_reason) = test_skipped_reason {
        rec.insert("testSkippedReason".into(), json!(skip_reason));
    }
    if let Some(val) = formal_result {
        rec.insert("formal".into(), val);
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
    if lint_ok {
        step_lines.push("  ✓ Lint clean".to_string());
    } else {
        let n = lint_errors.len();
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
    if let Some(fr) = receipt.get("formal").filter(|v| v.is_object()) {
        let cmd = fr.get("command").and_then(Value::as_str).unwrap_or("");
        if fr.get("ok").and_then(Value::as_bool) == Some(true) {
            step_lines.push(format!("  ✓ Formal {cmd} passed"));
        } else if fr.get("notProved").and_then(Value::as_bool) == Some(true) {
            step_lines.push(format!("  – Formal {cmd} not proved"));
        } else {
            step_lines.push(format!("  ✗ Formal {cmd} failed"));
        }
    } else if commands_blocked && active_verify.formal_command().is_some() {
        step_lines.push("  – Formal withheld".to_string());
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
            &format!(
                "Test runner unavailable or environment setup failed (`{cmd}`, exit {exit_label}): {cause}"
            ),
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

fn record_formal_outcome(
    cmd: &str,
    r: &CommandResult,
    timeout_label_mins: i32,
    not_proved_reasons: &mut Vec<String>,
    formal_failed_msg: &mut Option<String>,
    completed_phases: &mut Vec<Value>,
) {
    if r.timed_out {
        not_proved_reasons.push(format!(
            "Formal check timed out after {timeout_label_mins} min (`{cmd}`); rerun with --timeout MIN. Log tail: {}",
            format_tail_snippet(&r.tail_lines)
        ));
        completed_phases.push(json!({ "phase": "formal", "status": "timeout" }));
    } else if r.signal_terminated {
        let detail = format_teaching_detail(
            &format!(
                "Formal check was interrupted by {} (`{cmd}`) before it finished; its result is unknown",
                r.signal_label()
            ),
            "Rerun without interrupting the formal check; pass --timeout MIN for a hard per-step limit",
            "pdd prove",
        );
        not_proved_reasons.push(format!("[formal-interrupted] {detail}"));
        completed_phases.push(json!({ "phase": "formal", "status": "interrupted" }));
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
            &format!(
                "Formal check runner unavailable or environment setup failed (`{cmd}`, exit {exit_label}): {cause}"
            ),
            "Install the formal check runner on PATH or update \"verify.formal_command\" in pdd.json",
            "pdd prove",
        );
        not_proved_reasons.push(format!("[formal-runner-unavailable] {detail}"));
        completed_phases.push(json!({ "phase": "formal", "status": "not-proved" }));
    } else if r.ok {
        completed_phases.push(json!({ "phase": "formal", "status": "ok" }));
    } else {
        let exit_str = r
            .exit_code
            .map(|c| c.to_string())
            .unwrap_or_else(|| "null".to_string());
        *formal_failed_msg = Some(format!(
            "Formal check failed (`{cmd}`, exit {exit_str}): {}",
            r.summary
        ));
        completed_phases.push(json!({ "phase": "formal", "status": "failed" }));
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

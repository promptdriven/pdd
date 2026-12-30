// Prompt: prompts/cli/prove.prompt.md

//! Diff-scoped branch verification and proof receipts.

use crate::blind_audit::sandbox::load_and_verify_cached_receipt;
use crate::contrast::run_bug_contrast;
pub use crate::detect::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe, resolve_local_venv_pytest,
};
use crate::exec::{exec_shell, format_tail_snippet, CommandResult, ExecConfig};
use crate::gates::{
    collect_native_only_boundaries, shadow_binary_errors, untrusted_lint_config_reason,
};
use crate::lock::WorktreeLock;
use crate::types::{
    format_require_clean_reason, inspect_worktree_status, list_untracked_files, resolve_timeout_ms,
};
pub use crate::types::{
    ProveOptions, ProveOutput, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED, EXIT_PROVED, EXIT_USAGE,
    OUTCOME_FAILED, OUTCOME_NOT_PROVED, OUTCOME_PROVED,
};
use crate::worktree::{execution_env, ProofWorktrees};
use pdd_core::cli_version::{check_repo_cli_version, current_cli_version};
use pdd_core::live_local::{
    build_live_report, parse_live_local_declarations, raw_live_local_fingerprint,
    LiveLocalDeclarations, LiveLocalReport,
};
use pdd_core::test_runner::is_test_runner_input;
use pdd_core::verify_paths::{
    classify_verify_path_tier, detect_host_capabilities, format_proof_tiers_line,
    load_verify_config, summarize_proof_tiers, ProofTierPathInput, ProofTierTestInput,
    VerifyLoadStatus, VerifyPathRecipe,
};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{
    git_exec, git_root, git_workspace_files, merge_base, resolve_commit, resolve_default_base_ref,
    split_null_tokens, GitWorkspaceFiles,
};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::{cause_text, format_teaching_detail, scrub_child_env};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_infra::test_paths::{
    is_candidate_scenario_json_path, is_pdd_scenario_json_file, looks_like_pdd_scenario_text,
    DEFAULT_SCENARIO_SNIFF_BYTES,
};
use pdd_lint::rules::diff_spotlight::{analyze_diff_entries, DiffSpotlightEntry};
use pdd_lint::rules::scope::{resolve_lint_scope, DiffEntryLite, LintScopeRequest};
use pdd_lint::runner::run_offline_lint_gate;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

const PROMPT_ONLY_SUMMARY: &str = "Lint clean · no code files changed";
const LIVE_RUNBOOK: &str = ".pdd/live-test.md";

/// Returns `true` when a `verify.checks[]` entry belongs to the sandboxed live-local
/// stage and MUST NEVER execute unsandboxed on the host during Phase 4a.
fn delegated_check_outcome(
    chk: &VerifyPathRecipe,
    decl: &LiveLocalDeclarations,
    live_local_report: Option<&LiveLocalReport>,
    live_local_exit: Option<i32>,
) -> (&'static str, Option<i32>) {
    if let Some(report) = live_local_report {
        let mut matched_clauses: Vec<&str> = Vec::new();
        for (cid, clause) in decl.proof_clauses() {
            if clause.level() != pdd_core::live_local::ProofLevel::LiveLocal {
                continue;
            }
            let direct_match = chk.id() == cid
                || clause.parts().iter().any(|p| {
                    chk.id() == format!("{cid}:{p}")
                        || chk.id() == format!("{cid}-{p}")
                        || chk.id() == format!("{cid}_{p}")
                        || chk.scope() == Some(p.as_str())
                });
            if direct_match {
                matched_clauses.push(cid.as_str());
            }
        }
        if !matched_clauses.is_empty() {
            if report.all_clauses_proved_live(&matched_clauses) {
                return ("proved", Some(EXIT_PROVED));
            }
            if live_local_exit == Some(EXIT_FAILED) {
                return ("failed", Some(EXIT_FAILED));
            }
            return ("not-proved", live_local_exit.or(Some(EXIT_NOT_PROVED)));
        }
    }
    match live_local_exit {
        Some(EXIT_PROVED) => ("proved", Some(EXIT_PROVED)),
        Some(EXIT_FAILED) => ("failed", Some(EXIT_FAILED)),
        other => ("not-proved", other),
    }
}

fn is_live_local_verify_check(chk: &VerifyPathRecipe, decl: &LiveLocalDeclarations) -> bool {
    if chk.tier() == Some("local-live") {
        return true;
    }
    if !decl.is_declared() {
        return false;
    }
    if chk.needs().iter().any(|n| decl.needs().contains_key(n)) {
        return true;
    }
    decl.proof_clauses().iter().any(|(cid, clause)| {
        clause.level() == pdd_core::live_local::ProofLevel::LiveLocal
            && (chk.id() == cid
                || clause.parts().iter().any(|p| {
                    chk.id() == format!("{cid}:{p}")
                        || chk.id() == format!("{cid}-{p}")
                        || chk.id() == format!("{cid}_{p}")
                        || chk.scope() == Some(p.as_str())
                }))
    })
}

fn is_prompt_space_file(root: &Path, base_sha: &str, path: &str, deleted: bool) -> bool {
    if path.ends_with(".md")
        || path == ".pdd/.gitignore"
        || path
            .strip_prefix(".pdd/records/")
            .is_some_and(|file| !file.contains('/') && file.ends_with(".json"))
        || path.ends_with(".prompt.svg")
        || path.ends_with(".ui.svg")
    {
        return true;
    }
    if !is_candidate_scenario_json_path(path, false) {
        return false;
    }
    if deleted {
        let blob = format!("{base_sha}:{path}");
        let size = git_exec(root, &["cat-file", "-s", &blob]);
        if size.ok()
            && size
                .stdout_utf8()
                .trim()
                .parse::<usize>()
                .is_ok_and(|bytes| bytes <= DEFAULT_SCENARIO_SNIFF_BYTES)
        {
            let previous = git_exec(root, &["show", &blob]);
            return previous.ok() && looks_like_pdd_scenario_text(&previous.stdout_utf8());
        }
        return false;
    }
    is_pdd_scenario_json_file(root, path, DEFAULT_SCENARIO_SNIFF_BYTES)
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
            deleted.remove(&rel);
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
    let contrast = opts.contrast
        || req.test.is_some()
        || req.expect.is_some()
        || req.setup.is_some()
        || req.overlay.is_some()
        || opts.exact_base
        || opts.no_overlay
        || opts.expect_match.is_some();
    if contrast
        && (opts.focused
            || opts.focused_command.is_some()
            || opts.trust_base
            || opts.trust_worktree
            || opts.isolated
            || opts.verbose)
    {
        write_stderr_safe(
            "pdd prove contrast cannot combine contrast and branch verification flags.\n",
        );
        return ProveOutput {
            exit_code: EXIT_USAGE,
            outcome: OUTCOME_FAILED.to_string(),
            receipt: None,
        };
    }
    if opts.trust_base && opts.trust_worktree {
        write_stderr_safe(
            "pdd prove cannot combine --trust-base and --trust-worktree.\nFix: omit both for merge-base trust, or pass only --trust-worktree to trust local configuration.\n",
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

    let live_runbook = root.join(LIVE_RUNBOOK).is_file();
    if live_runbook {
        write_stderr_safe(&format!("Live-test runbook: {LIVE_RUNBOOK}\n"));
    }
    if contrast {
        return run_bug_contrast(&root, req, opts);
    }
    if let Err(out) = resolve_timeout_ms(req.timeout_minutes, opts) {
        return out;
    }

    let trust_base = !opts.trust_worktree;
    let trust_mode = if trust_base { "base" } else { "worktree" };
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
            "isolated": opts.isolated,
            "lockWaitMs": 0,
            "proofScope": "unknown",
            "baseSha": Value::Null,
            "headSha": head_sha,
            "trustBase": trust_base,
            "trustMode": trust_mode,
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

    let lock_start = std::time::Instant::now();
    let lock = if opts.isolated {
        None
    } else {
        match WorktreeLock::acquire(&root) {
            Ok(lock) => Some(lock),
            Err(reason) => {
                let reason = format!("[worktree-lock] {reason}");
                let receipt = json!({
                    "schema_version": "pdd.prove.v2",
                    "mode": "verify",
                    "outcome": OUTCOME_NOT_PROVED,
                    "exit_code": EXIT_NOT_PROVED,
                    "baseRef": base_ref,
                    "baseSha": base_sha,
                    "headSha": head_sha,
                    "trustMode": trust_mode,
                    "isolated": false,
                    "lockWaitMs": lock_start.elapsed().as_millis(),
                    "proofScope": "unknown",
                    "touchedFiles": [],
                    "checks": [],
                    "test": null,
                    "lint": null,
                    "trustBase": trust_base,
                    "trustWorktree": opts.trust_worktree,
                    "notProvedReasons": [reason],
                });
                if req.json {
                    let _ = write_stdout_epipe_safe(&format!("{receipt}\n"));
                } else {
                    let _ = write_stdout_epipe_safe(&format!("Not proved. {reason}\n"));
                }
                return ProveOutput {
                    exit_code: EXIT_NOT_PROVED,
                    outcome: OUTCOME_NOT_PROVED.to_string(),
                    receipt: Some(receipt),
                };
            }
        }
    };

    let lock_wait_ms = lock.as_ref().map_or(0, |l| l.wait_ms);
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
        rec.insert("isolated".into(), json!(opts.isolated));
        rec.insert("lockWaitMs".into(), json!(lock_wait_ms));
        rec.insert("trustBase".into(), json!(trust_base));
        rec.insert("trustMode".into(), json!(trust_mode));
        rec.insert("trustWorktree".into(), json!(opts.trust_worktree));
        rec.insert("includeUntracked".into(), json!(opts.include_untracked));
        rec.insert("dirty".into(), json!(dirty));
        rec.insert("proofScope".into(), json!(proof_scope));
        if !dirty_files.is_empty() {
            let truncated: Vec<&String> = dirty_files.iter().take(12).collect();
            rec.insert("dirtyFiles".into(), json!(truncated));
        }
        rec.insert("touchedFiles".into(), json!([]));
        rec.insert("lint".into(), Value::Null);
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
                "trustMode": trust_mode,
                "trustBase": trust_base,
                "trustWorktree": opts.trust_worktree,
                "proofScope": proof_scope,
                "isolated": opts.isolated,
                "lockWaitMs": lock_wait_ms,
                "checks": [],
                "touchedFiles": [],
                "lint": null,
                "test": null,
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

    let base_raw = read_pdd_json_raw(&root, Some(&base_sha));
    let wt_raw = read_pdd_json_raw(&root, None);
    let active_raw = if trust_base {
        base_raw.as_deref()
    } else {
        wt_raw.as_deref()
    };
    let active_live_decl = match active_raw {
        Some(raw) => parse_live_local_declarations(raw),
        None => LiveLocalDeclarations::default(),
    };
    let active_json_syntax_ok =
        active_raw.is_some_and(|raw| serde_json::from_str::<Value>(raw).is_ok());
    if active_json_syntax_ok && active_live_decl.is_declared() && !active_live_decl.is_valid() {
        for err in active_live_decl.errors() {
            write_stderr_safe(&format!("{}\n", err.message()));
        }
        return ProveOutput {
            exit_code: EXIT_USAGE,
            outcome: OUTCOME_FAILED.to_string(),
            receipt: None,
        };
    }
    let active_live_decl = active_live_decl.with_default_live_clause_if_needed();

    let mut completed_phases: Vec<Value> = Vec::new();
    let mut not_proved_reasons: Vec<String> = Vec::new();

    // 1. Unified diff-scoped offline lint gate (identical to `pdd lint`: structural rules +
    // Story coverage `unchecked-criteria` + runtime preflight refusals).
    let listing = git_workspace_files(&root).unwrap_or_else(|_| GitWorkspaceFiles {
        files: collected.touched_files.clone(),
        ..Default::default()
    });
    let mut lint_scope = resolve_lint_scope(&LintScopeRequest {
        root: &root,
        cwd: req.cwd,
        files: &listing.files,
        words: &[],
        diff_base_sha: Some(&base_sha),
        touched_files: Some(&collected.touched_files),
        diff_entries: Some(&collected.lite_entries),
        extra_deleted_paths: Some(&collected.deleted_paths),
        workspace_policy: None,
    });
    lint_scope.set_sparse_exclusions(listing.sparse_exclusions);
    let (
        lint_ok,
        lint_errors,
        lint_warnings,
        lint_infos,
        untrusted_lint_overrides,
        lint_ignore_paths,
    ) = match run_offline_lint_gate(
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
            gate.infos,
            gate.untrusted_config_overrides,
            gate.ignore_paths,
        ),
        Err(ws_err) => (
            false,
            vec![format!("Local lint failed. Reason: {}", ws_err.message())],
            Vec::new(),
            Vec::new(),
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
    let mut diff_errors: Vec<String> = diff
        .errors()
        .iter()
        .map(|e| e.formatted().to_string())
        .collect();
    diff_errors.extend(shadow_binary_errors(&root, &active_touched, &base_sha));
    let diff_ok = diff_errors.is_empty();
    completed_phases.push(json!({
        "phase": "diff",
        "status": if diff_ok { "ok" } else { "failed" }
    }));

    let base_verify = load_verify_config(&root, Some(&base_sha));
    let wt_verify = load_verify_config(&root, None);
    let base_fp = raw_verify_fingerprint(base_raw.as_deref());
    let wt_fp = raw_verify_fingerprint(wt_raw.as_deref());
    let base_ll_fp = raw_live_local_fingerprint(base_raw.as_deref());
    let wt_ll_fp = raw_live_local_fingerprint(wt_raw.as_deref());
    let mut untrusted_files = Vec::new();
    let mut protected_candidates = collected.touched_files.clone();
    let active_verify = if trust_base {
        if matches!(
            base_verify.load_status(),
            VerifyLoadStatus::Unreadable | VerifyLoadStatus::Invalid
        ) || *wt_verify.load_status() == VerifyLoadStatus::Unreadable
            || wt_fp != base_fp
        {
            not_proved_reasons.push(
                "[trust-base-verify-config] Verification config is invalid, unreadable, or differs from base; commands withheld.".to_string()
            );
        }
        if let Some(reason) = untrusted_lint_config_reason(
            base_raw.as_deref(),
            wt_raw.as_deref(),
            &untrusted_lint_overrides,
        ) {
            not_proved_reasons.push(reason);
        }
        if !opts.include_untracked
            && (!base_verify.trust_files().is_empty() || base_verify.test_cmd().is_none())
        {
            match list_untracked_files(&root) {
                Ok(files) => protected_candidates.extend(files),
                Err(error) => not_proved_reasons.push(format!("[trust-base-files] {error}")),
            }
        }
        untrusted_files = base_verify.matched_trust_files(&protected_candidates);
        if !untrusted_files.is_empty() {
            not_proved_reasons.push(format!(
                "[trust-base-files] Edits to protected files ({}) require human review; commands withheld.",
                untrusted_files.join(", ")
            ));
        }
        if base_ll_fp != wt_ll_fp {
            not_proved_reasons.push(
                "[trust-base-live-local] Live-local declarations in pdd.json differ from merge-base; live-local stage withheld until --trust-worktree is passed.".to_string(),
            );
        }
        if opts.focused_command.is_some() {
            not_proved_reasons.push(
                "[trust-base-focused-command] Custom --focused CMD overrides are disallowed under merge-base trust.".to_string(),
            );
        }
        base_verify
    } else {
        if wt_fp != base_fp {
            write_stderr_safe("Note: using working-tree pdd.json (verify differs from base)\n");
        }
        wt_verify
    };
    for warning in active_verify.warnings() {
        write_stderr_safe(&format!("Warning: {warning}\n"));
    }
    let trust_base_blocked = trust_base && !not_proved_reasons.is_empty();

    let (timeout_ms, timeout_label_mins) = match resolve_timeout_ms(
        active_verify
            .timeout_minutes()
            .unwrap_or(req.timeout_minutes),
        opts,
    ) {
        Ok(value) => value,
        Err(out) => return out,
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
        .filter(|_| opts.focused_command.is_none())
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

    let skip_by_test_paths = !active_verify.matches_test_paths(&collected.touched_files);
    let explicit_test_selected =
        !opts.focused && !skip_by_test_paths && active_verify.test_cmd().is_some();
    let prompt_only = !collected.touched_files.is_empty()
        && matched_checks.is_empty()
        && !explicit_test_selected
        && opts.focused_command.is_none()
        && active_verify.formal_command().is_none()
        && collected.touched_files.iter().all(|path| {
            is_prompt_space_file(&root, &base_sha, path, deleted_set.contains(path.as_str()))
        });
    let test_selected = !opts.focused && !skip_by_test_paths && !prompt_only;
    let scrubbed_env = scrub_child_env(req.env);
    let exec_cfg = ExecConfig::with_timeout_ms(timeout_ms, true);
    let mut commands_blocked = !lint_ok || !diff_ok || trust_base_blocked || config_blocked;
    let mut proof_worktrees = None;
    let mut execution_path = root.clone();
    let mut isolation_env = None;
    if !commands_blocked && opts.isolated && !prompt_only {
        let path = ProofWorktrees::new(&root).and_then(|mut worktrees| {
            let path = worktrees.isolated_head(
                head_sha.as_deref().unwrap_or("HEAD"),
                &base_sha,
                opts.include_untracked,
            )?;
            proof_worktrees = Some(worktrees);
            Ok(path)
        });
        match path {
            Ok(path) => {
                isolation_env = Some(execution_env(&root, &path, &scrubbed_env));
                execution_path = path;
            }
            Err(error) => {
                not_proved_reasons.push(format!("[worktree-isolation] {error}"));
                commands_blocked = true;
            }
        }
    }
    let command_env = isolation_env.as_ref().unwrap_or(&scrubbed_env);
    let mut check_results: Vec<CheckRunResult> = Vec::new();
    let mut test_result: Option<Value> = None;
    let mut test_tier_meta: Option<(String, bool, bool)> = None;
    let mut test_failed_msg: Option<String> = None;
    let mut test_skipped_reason: Option<String> = None;
    let mut formal_result: Option<Value> = None;
    let mut formal_failed_msg: Option<String> = None;
    let mut default_test_cmd = active_verify.test_cmd().map(String::from);
    if !commands_blocked && test_selected && default_test_cmd.is_none() {
        if trust_base {
            let base_tree = match proof_worktrees.as_mut() {
                Some(worktrees) => worktrees.add("base", &base_sha),
                None => ProofWorktrees::new(&root).and_then(|mut worktrees| {
                    let path = worktrees.add("base", &base_sha)?;
                    proof_worktrees = Some(worktrees);
                    Ok(path)
                }),
            };
            match base_tree {
                Ok(path) => {
                    let detect_env = execution_env(&root, &path, &scrubbed_env);
                    default_test_cmd =
                        crate::detect::discover(&path, &execution_path, &root, &detect_env);
                    if default_test_cmd.is_some()
                        && protected_candidates
                            .iter()
                            .any(|path| is_test_runner_input(path))
                    {
                        commands_blocked = true;
                        not_proved_reasons.push(
                            "[trust-base-test-discovery] Automatic runner inputs changed; review the changes or declare verify.test on the base branch.".to_string(),
                        );
                    }
                }
                Err(error) => {
                    commands_blocked = true;
                    not_proved_reasons.push(format!("[trust-base-test-discovery] {error}"));
                }
            }
        } else {
            default_test_cmd =
                crate::detect::discover(&execution_path, &execution_path, &root, command_env);
        }
    }
    if active_verify.formal_command().is_some() {
        write_stderr_safe("Move verify.formal_command into verify.checks[]\n");
    }

    // Snapshot non-Prompt-Space presence and modified `kind: native-only` boundaries BEFORE
    // running checks/tests so commands cannot mutate ownership or prompt metadata mid-run.
    let has_non_prompt_changes = collected.touched_files.iter().any(|path| {
        !is_prompt_space_file(&root, &base_sha, path, deleted_set.contains(path.as_str()))
    });
    let pre_run_native_only = if !commands_blocked && !prompt_only && has_non_prompt_changes {
        Some(collect_native_only_boundaries(
            &root,
            &base_sha,
            trust_base,
            &collected.touched_files,
            &deleted_set,
            &lint_ignore_paths,
            |path, deleted| is_prompt_space_file(&root, &base_sha, path, deleted),
        ))
    } else {
        None
    };

    let mut delegated_live_checks: Vec<(&VerifyPathRecipe, Vec<String>)> = Vec::new();
    if !commands_blocked {
        let mut host_checks: Vec<(&VerifyPathRecipe, Vec<String>)> = Vec::new();
        for (chk, matched_files) in &matched_checks {
            if is_live_local_verify_check(chk, &active_live_decl) {
                delegated_live_checks.push((*chk, matched_files.clone()));
            } else {
                host_checks.push((*chk, matched_files.clone()));
            }
        }
        let mut cap_env_hash: HashMap<String, String> = command_env
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        if let Some(overrides) = req.env.get("PDD_CAPABILITIES") {
            cap_env_hash.insert("PDD_CAPABILITIES".to_string(), overrides.clone());
        }
        let all_needs: Vec<String> = host_checks
            .iter()
            .flat_map(|(check, _)| check.needs().iter().cloned())
            .collect();
        let cap_state = detect_host_capabilities(&all_needs, Some(&cap_env_hash));
        // 4a. Run matched pure-host `verify.checks[]` / `verify.paths[]` (NEVER live-local checks!).
        for (chk, matched_files) in &host_checks {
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
            let r = exec_shell(chk.run(), &execution_path, command_env, &exec_cfg);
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

        // Run the requested or selected repository command.
        if let Some(ref focused_cmd) = opts.focused_command {
            let r = exec_shell(focused_cmd, &execution_path, command_env, &exec_cfg);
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
        } else if prompt_only {
            test_skipped_reason = Some(PROMPT_ONLY_SUMMARY.to_string());
        } else if opts.focused {
            if matched_checks.is_empty() && active_verify.formal_command().is_none() {
                not_proved_reasons.push(
                    "[focused-no-checks-matched] No declared check matched this diff.".to_string(),
                );
            }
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
            let r = exec_shell(tc, &execution_path, command_env, &exec_cfg);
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
        } else if matched_checks.is_empty()
            && active_verify.formal_command().is_none()
            && !active_live_decl.has_live_clauses()
        {
            not_proved_reasons.push(
                "No verify.test command configured in pdd.json and no standard test runner detected."
                    .to_string(),
            );
        }

        // 4b-formal. Execute configured `verify.formal_command` (never silently skip it).
        if let Some(formal_cmd) = active_verify.formal_command() {
            let r = exec_shell(formal_cmd, &execution_path, command_env, &exec_cfg);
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
    }

    // 4c. Live-local proof stage when project declares live-local proof clauses or explicit local-proof options are passed.
    let mut live_local_report: Option<LiveLocalReport> = None;
    let mut live_local_exit: Option<i32> = None;
    if active_live_decl.is_declared() && !active_live_decl.is_valid() {
        for err in active_live_decl.errors() {
            write_stderr_safe(&format!("{}\n", err.message()));
        }
        live_local_exit = Some(EXIT_USAGE);
    } else if active_live_decl.has_live_clauses() || opts.explicit_local_proof {
        if opts.mock {
            let mut blocked = BTreeSet::new();
            let mut reasons = std::collections::BTreeMap::new();
            for (cid, clause) in active_live_decl.proof_clauses() {
                if clause.level() == pdd_core::live_local::ProofLevel::LiveLocal {
                    blocked.insert(cid.clone());
                    reasons.insert(cid.clone(), "Skipped local proof (--mock).".to_string());
                }
            }
            let (rep, code) = build_live_report(&active_live_decl, &[], &[], &blocked, true);
            live_local_report = Some(rep.with_reasons(reasons));
            live_local_exit = Some(code);
            not_proved_reasons.push(
                "[mock-mode] Local proof skipped (--mock); run pdd prove without --mock for full proof."
                    .to_string(),
            );
            completed_phases.push(json!({ "phase": "live_local", "status": "skipped-mock" }));
        } else if commands_blocked {
            let blocked: BTreeSet<String> =
                active_live_decl.proof_clauses().keys().cloned().collect();
            let (rep, code) = build_live_report(&active_live_decl, &[], &[], &blocked, true);
            live_local_report = Some(rep);
            live_local_exit = Some(code);
            completed_phases.push(json!({ "phase": "live_local", "status": "withheld" }));
        } else if let Some(ref hook) = opts.live_local_hook {
            let ll_ref = trust_base.then_some(base_sha.as_str());
            let ll_out = hook.run(&root, ll_ref, req.env);
            let status_str = match ll_out.exit_code {
                0 => "ok",
                1 => "failed",
                2 => "usage-error",
                _ => "not-proved",
            };
            completed_phases.push(json!({ "phase": "live_local", "status": status_str }));
            if ll_out.exit_code == 1 {
                config_errors.push("Live-local proof check failed.".to_string());
            } else if ll_out.exit_code == 3 {
                not_proved_reasons.push(
                    "[live-local-incomplete] One or more required live-local clauses are Not proved."
                        .to_string(),
                );
            }
            live_local_report = Some(ll_out.report);
            live_local_exit = Some(ll_out.exit_code);
        }
        for (chk, matched_files) in &delegated_live_checks {
            let (row_status, row_exit) = delegated_check_outcome(
                chk,
                &active_live_decl,
                live_local_report.as_ref(),
                live_local_exit,
            );
            check_results.push(CheckRunResult {
                id: chk.id().to_string(),
                name: chk.name().to_string(),
                scope: chk.scope().map(String::from),
                tier: "local-live".to_string(),
                run: chk.run().to_string(),
                matched_files: matched_files.clone(),
                needs: chk.needs().to_vec(),
                status: row_status.to_string(),
                missing_capabilities: None,
                interrupted: None,
                signal: None,
                timed_out: None,
                missing_runner: None,
                setup_error: None,
                exit_code: row_exit,
                duration_ms: None,
                ok: row_status == "proved",
                summary: Some("Delegated to sandboxed live-local proof stage.".to_string()),
                tail_lines: None,
            });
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

    if !prompt_only
        && !collected.touched_files.is_empty()
        && test_result.is_none()
        && failed_errors.is_empty()
        && not_proved_reasons.is_empty()
    {
        let covered: HashSet<&str> = check_results
            .iter()
            .filter(|c| c.status == "proved")
            .flat_map(|c| c.matched_files.iter().map(String::as_str))
            .collect();
        let uncovered: Vec<&str> = collected
            .touched_files
            .iter()
            .filter(|path| {
                !is_prompt_space_file(&root, &base_sha, path, deleted_set.contains(path.as_str()))
                    && !covered.contains(path.as_str())
            })
            .map(String::as_str)
            .collect();
        if !uncovered.is_empty() {
            let code = if check_results.is_empty() {
                "no-proof-commands"
            } else {
                "uncovered-files"
            };
            not_proved_reasons.push(format!(
                "[{code}] Changed files not covered by any passing verify.checks entry ({}). Run a matching check or expand verify.test_paths.",
                uncovered.join(", ")
            ));
        }
    }
    // 5b. Summarize proof tiers before final outcome so native-only and required_tiers floors apply.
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
    let mut proof_tiers = summarize_proof_tiers(test_tier_input.as_ref(), &check_tier_inputs);
    let blind_audit_status = head_sha
        .as_deref()
        .and_then(|sha| load_and_verify_cached_receipt(&root, sha));
    if let Some(ref ba) = blind_audit_status {
        if ba.verification.valid {
            if let Some(ref sha) = ba.verification.manifest_sha256 {
                proof_tiers = proof_tiers.with_blind_consumer_adversarial(sha);
            }
        }
    }

    // 5c. Record modified `kind: native-only` boundaries and enforce real-host / required_tiers floors.
    let mut native_only_boundaries: Vec<Value> = Vec::new();
    if let Some(native_res) = pre_run_native_only {
        match native_res {
            Ok(touched_native_only) => {
                let mut real_host_passed: HashSet<&str> = HashSet::new();
                let mut real_host_failed: HashSet<&str> = HashSet::new();
                for chk in &check_results {
                    if classify_verify_path_tier(Some(chk.tier.as_str()), chk.scope.as_deref())
                        != "real-host"
                    {
                        continue;
                    }
                    if chk.status == "proved" {
                        real_host_passed.extend(chk.matched_files.iter().map(String::as_str));
                    } else if chk.status == "failed" {
                        real_host_failed.extend(chk.matched_files.iter().map(String::as_str));
                    }
                }
                let mut uncovered_native_only: Vec<String> = Vec::new();
                for (path, prompts) in touched_native_only {
                    let covered = real_host_passed.contains(path.as_str());
                    let failed_real_host = real_host_failed.contains(path.as_str());
                    if !covered && !failed_real_host {
                        uncovered_native_only.push(format!("{path} ({})", prompts.join(", ")));
                    }
                    native_only_boundaries.push(json!({
                        "path": path,
                        "prompts": prompts,
                        "covered": covered,
                    }));
                }
                if !commands_blocked
                    && !uncovered_native_only.is_empty()
                    && failed_errors.is_empty()
                {
                    not_proved_reasons.push(format!(
                        "[native-only-real-host-required] Modified kind: native-only boundary files lack a passing real-host verify.checks recipe ({}). Bind a verify.checks[] entry with tier: \"real-host\" matching these paths.",
                        uncovered_native_only.join(", ")
                    ));
                }
            }
            Err(err) => {
                if !commands_blocked {
                    not_proved_reasons.push(format!("[native-only-discovery-failed] {err}"));
                }
            }
        }
    }
    if has_non_prompt_changes
        && !commands_blocked
        && !active_verify.required_tiers().is_empty()
        && failed_errors.is_empty()
    {
        let unproved_tiers: Vec<&str> = active_verify
            .required_tiers()
            .iter()
            .map(String::as_str)
            .filter(|tier| proof_tiers.status_for(tier) != "Proved")
            .collect();
        if !unproved_tiers.is_empty() {
            not_proved_reasons.push(format!(
                "[required-tier-not-proved] Required proof tier(s) not proved ({}). Add and pass matching verify.checks[] entries for each required tier.",
                unproved_tiers.join(", ")
            ));
        }
    }

    let (outcome, exit_code) = if !failed_errors.is_empty() {
        (OUTCOME_FAILED, EXIT_FAILED)
    } else if live_local_exit == Some(EXIT_USAGE) {
        (OUTCOME_FAILED, EXIT_USAGE)
    } else if !not_proved_reasons.is_empty() || live_local_exit == Some(EXIT_NOT_PROVED) {
        (OUTCOME_NOT_PROVED, EXIT_NOT_PROVED)
    } else {
        (OUTCOME_PROVED, EXIT_PROVED)
    };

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
    rec.insert("trustMode".into(), json!(trust_mode));
    rec.insert("timeoutMinutes".into(), json!(timeout_label_mins));
    rec.insert("isolated".into(), json!(opts.isolated));
    rec.insert("lockWaitMs".into(), json!(lock_wait_ms));
    if live_runbook {
        rec.insert("liveTestRunbook".into(), json!(LIVE_RUNBOOK));
    }
    if prompt_only && exit_code == EXIT_PROVED {
        rec.insert("summary".into(), json!(PROMPT_ONLY_SUMMARY));
    }
    rec.insert("touchedFiles".into(), json!(collected.touched_files));
    rec.insert("completedPhases".into(), json!(completed_phases));
    rec.insert("cliVersionCheck".into(), cli_version_check.to_prove_json());
    let mut lint_rec = serde_json::Map::new();
    lint_rec.insert("ok".into(), json!(lint_ok));
    lint_rec.insert("errors".into(), json!(lint_errors));
    lint_rec.insert("warnings".into(), json!(lint_warnings));
    if !lint_infos.is_empty() {
        lint_rec.insert("infos".into(), json!(lint_infos));
    }
    rec.insert("lint".into(), Value::Object(lint_rec));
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
    if let Some(ref ba) = blind_audit_status {
        let mut ba_obj = serde_json::Map::new();
        ba_obj.insert("status".into(), json!(ba.verification.status));
        if let Some(ref sha) = ba.verification.manifest_sha256 {
            ba_obj.insert("manifestSha256".into(), json!(sha));
        }
        if let Some(fc) = ba.file_count {
            ba_obj.insert("fileCount".into(), json!(fc));
        }
        if let Some(ref hs) = ba.head_sha {
            ba_obj.insert("headSha".into(), json!(hs));
        }
        if let Some(ref out_s) = ba.outcome {
            ba_obj.insert("outcome".into(), json!(out_s));
        }
        if let Some(ref reason) = ba.verification.reason {
            ba_obj.insert("reason".into(), json!(reason));
        }
        rec.insert("blindAudit".into(), Value::Object(ba_obj));
    }
    if !native_only_boundaries.is_empty() {
        rec.insert("nativeOnlyBoundaries".into(), json!(native_only_boundaries));
    }
    if let Some(ref ll_rep) = live_local_report {
        rec.insert(
            "live_local".into(),
            serde_json::to_value(ll_rep).unwrap_or(Value::Null),
        );
    }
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
        let label = if prompt_only && exit_code == EXIT_PROVED {
            PROMPT_ONLY_SUMMARY
        } else {
            "Lint clean"
        };
        step_lines.push(format!("  ✓ {label}"));
    } else {
        let n = lint_errors.len();
        step_lines.push(format!(
            "  ✗ Lint {n} error{}",
            if n == 1 { "" } else { "s" }
        ));
    }
    for info in &lint_infos {
        step_lines.push(format!("  ℹ {info}"));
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
    } else if let Some(skip_reason) = test_skipped_reason.as_ref().filter(|_| !prompt_only) {
        step_lines.push(format!("  – Tests skipped ({skip_reason})"));
    } else if commands_blocked {
        step_lines.push("  – Tests withheld".to_string());
    } else if default_test_cmd.is_some() {
        step_lines.push("  – Tests not run".to_string());
    } else if !prompt_only {
        step_lines.push("  – Tests none detected".to_string());
    }

    for check in &check_results {
        let marker = match check.status.as_str() {
            "proved" => "✓",
            "failed" => "✗",
            _ => "–",
        };
        let duration = check
            .duration_ms
            .map(|ms| format!(" {:.1}s", ms as f64 / 1000.0))
            .unwrap_or_default();
        let exit = check
            .exit_code
            .map(|code| format!(", exit {code}"))
            .unwrap_or_default();
        step_lines.push(format!(
            "  {marker} {} [{}]{duration} ({:?}{exit})",
            check.id, check.tier, check.run
        ));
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

    if let Some(ref ll_rep) = live_local_report {
        for line in ll_rep.format_plain().lines() {
            step_lines.push(format!("  {line}"));
        }
    }
    step_lines.push(format!("  {}", format_proof_tiers_line(&proof_tiers)));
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

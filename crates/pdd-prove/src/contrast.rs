// Prompt: prompts/cli/prove.prompt.md

//! Isolated base-vs-head bug-contrast verification (`pdd prove --base REF --test CMD --expect TEXT`).
//!
//! Supports `--exact-base` / `--no-overlay` (fixing `#3941` false `base-passes` when overlaying
//! modified tests onto base) and explicit `--expect-match` (`substring` | `regex` | `exit-nonzero`).

use crate::detect::symlink_local_dependency_dirs;
use crate::exec::{exec_shell, format_tail_snippet, CommandResult, ExecConfig};
use crate::types::{
    format_require_clean_reason, inspect_worktree_status, list_tracked_diff_files,
    list_untracked_files, resolve_timeout_ms, ProveOptions, ProveOutput, ProveRequest, EXIT_FAILED,
    EXIT_NOT_PROVED, EXIT_PROVED, EXIT_USAGE, OUTCOME_FAILED, OUTCOME_NOT_PROVED, OUTCOME_PROVED,
};
use pdd_core::cli_version::{check_repo_cli_version, current_cli_version};
use pdd_core::ownership::is_test_owned_path;
use pdd_infra::fs_safe::remove_symlink_cross_platform;
use pdd_infra::git::{git_exec, merge_base, resolve_commit, resolve_default_base_ref};
use pdd_infra::glob_regex::compile_glob_matcher;
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::cause_text;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_infra::test_paths::{
    is_colocated_test_path, is_configured_test_path, read_pytest_testpaths,
};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExpectMatchMode {
    Substring,
    Regex,
    ExitNonZero,
}

impl ExpectMatchMode {
    fn parse(raw: Option<&str>) -> Result<Self, String> {
        match raw.map(str::trim).filter(|s| !s.is_empty()) {
            None | Some("substring") => Ok(Self::Substring),
            Some("regex") => Ok(Self::Regex),
            Some("exit-nonzero") => Ok(Self::ExitNonZero),
            Some(other) => Err(format!(
                "Invalid --expect-match value \"{other}\". Expected one of: substring, regex, exit-nonzero."
            )),
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Substring => "substring",
            Self::Regex => "regex",
            Self::ExitNonZero => "exit-nonzero",
        }
    }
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
        mirrored.push(rel.clone());
    }
    Ok(mirrored)
}

fn phase_json(phase: Option<&CommandResult>, expected_found: Option<bool>) -> Value {
    let Some(p) = phase else {
        return Value::Null;
    };
    let mut map = serde_json::Map::new();
    map.insert("exitCode".into(), json!(p.exit_code));
    map.insert("signal".into(), json!(p.signal));
    map.insert("ok".into(), json!(p.ok));
    map.insert("timedOut".into(), json!(p.timed_out));
    if p.signal_terminated {
        map.insert("interrupted".into(), json!(true));
    }
    if p.missing_runner {
        map.insert("missingRunner".into(), json!(true));
    }
    map.insert("durationMs".into(), json!(p.duration_ms));
    map.insert("setupError".into(), json!(p.setup_error));
    if let Some(found) = expected_found {
        map.insert("expectedFound".into(), json!(found));
    }
    map.insert("summary".into(), json!(p.summary));
    if p.timed_out && !p.tail_lines.is_empty() {
        map.insert("tailLines".into(), json!(p.tail_lines));
    }
    Value::Object(map)
}

fn require_clean_failure(root: &Path, json_mode: bool) -> Option<ProveOutput> {
    let (status_failed, dirty, dirty_files, proof_scope) = inspect_worktree_status(root);
    if !dirty && !status_failed {
        return None;
    }
    let reason_msg = format_require_clean_reason(status_failed, &dirty_files);
    let mut rec = serde_json::Map::new();
    rec.insert("schema_version".into(), json!("pdd.prove.v2"));
    rec.insert("mode".into(), json!("bug-contrast"));
    rec.insert("outcome".into(), json!(OUTCOME_NOT_PROVED));
    rec.insert("reason".into(), json!("dirty-worktree"));
    rec.insert("exit_code".into(), json!(EXIT_NOT_PROVED));
    rec.insert("dirty".into(), json!(dirty));
    rec.insert("proofScope".into(), json!(proof_scope));
    if !dirty_files.is_empty() {
        let truncated: Vec<&String> = dirty_files.iter().take(12).collect();
        rec.insert("dirtyFiles".into(), json!(truncated));
    }
    rec.insert("notProvedReasons".into(), json!([reason_msg]));
    let receipt = Value::Object(rec);
    if json_mode {
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&receipt).unwrap_or_default()
        ));
    } else {
        write_stderr_safe(&format!(
            "{OUTCOME_NOT_PROVED} [dirty-worktree]: {reason_msg}\n"
        ));
    }
    Some(ProveOutput {
        exit_code: EXIT_NOT_PROVED,
        outcome: OUTCOME_NOT_PROVED.to_string(),
        receipt: Some(receipt),
    })
}

/// Run isolated base-vs-head bug-contrast verification in temporary worktrees.
pub fn run_bug_contrast(root: &Path, req: &ProveRequest<'_>, opts: &ProveOptions) -> ProveOutput {
    let match_mode = match ExpectMatchMode::parse(opts.expect_match.as_deref()) {
        Ok(m) => m,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return ProveOutput {
                exit_code: EXIT_USAGE,
                outcome: OUTCOME_FAILED.to_string(),
                receipt: None,
            };
        }
    };

    let test = req.test.unwrap_or("");
    let expect = req.expect.unwrap_or("");
    if test.trim().is_empty()
        || (match_mode != ExpectMatchMode::ExitNonZero && expect.trim().is_empty())
    {
        write_stderr_safe(
            "pdd prove bug-contrast mode requires nonblank --test CMD and --expect TEXT (or --expect-match exit-nonzero).\n",
        );
        return ProveOutput {
            exit_code: EXIT_USAGE,
            outcome: OUTCOME_FAILED.to_string(),
            receipt: None,
        };
    }

    let expect_regex = if match_mode == ExpectMatchMode::Regex {
        match Regex::new(expect) {
            Ok(re) => Some(re),
            Err(err) => {
                write_stderr_safe(&format!("pdd prove --expect is not a valid regex: {err}\n"));
                return ProveOutput {
                    exit_code: EXIT_USAGE,
                    outcome: OUTCOME_FAILED.to_string(),
                    receipt: None,
                };
            }
        }
    } else {
        None
    };

    let skip_overlay = opts.exact_base || opts.no_overlay;
    let overlay_opt = req.overlay.filter(|s| !s.trim().is_empty());
    if skip_overlay && overlay_opt.is_some() {
        write_stderr_safe(
            "pdd prove --exact-base / --no-overlay cannot be combined with --overlay.\n",
        );
        return ProveOutput {
            exit_code: EXIT_USAGE,
            outcome: OUTCOME_FAILED.to_string(),
            receipt: None,
        };
    }

    let overlay_matcher = match overlay_opt {
        Some(ov) => match compile_glob_matcher(ov) {
            Some(m) => Some(m),
            None => {
                write_stderr_safe("pdd prove --overlay contains an invalid glob pattern.\n");
                return ProveOutput {
                    exit_code: EXIT_USAGE,
                    outcome: OUTCOME_FAILED.to_string(),
                    receipt: None,
                };
            }
        },
        None => None,
    };

    let (timeout_ms, timeout_label_mins) = match resolve_timeout_ms(req.timeout_minutes, opts) {
        Ok(v) => v,
        Err(out) => return out,
    };

    if opts.require_clean {
        if let Some(out) = require_clean_failure(root, req.json) {
            return out;
        }
    }

    let head_sha = resolve_commit(root, "HEAD");
    let requested_base = req
        .base
        .map(String::from)
        .or_else(|| resolve_default_base_ref(root))
        .unwrap_or_else(|| "HEAD~1".to_string());
    let resolved_base_commit = resolve_commit(root, &requested_base);
    let base_sha = if opts.exact_base {
        resolved_base_commit
    } else {
        match (head_sha.as_deref(), resolved_base_commit.as_deref()) {
            (Some(h), Some(b)) => merge_base(root, h, b),
            _ => None,
        }
    };

    let (Some(base_sha), Some(head_sha)) = (base_sha, head_sha) else {
        let receipt = json!({
            "schema_version": "pdd.prove.v2",
            "mode": "bug-contrast",
            "outcome": OUTCOME_NOT_PROVED,
            "reason": "base-unavailable",
            "exit_code": EXIT_NOT_PROVED,
            "baseRef": requested_base,
            "baseSha": Value::Null,
            "headSha": Value::Null,
            "exactBase": opts.exact_base,
            "noOverlay": skip_overlay,
            "expectMatch": match_mode.as_str(),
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

    let exec_cfg = ExecConfig::with_timeout_ms(timeout_ms, false);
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
    let mut base_phase: Option<CommandResult> = None;
    let mut head_phase: Option<CommandResult> = None;
    let mut setup_error = String::new();
    let mut copied_paths: Vec<String> = Vec::new();

    let run_res: Result<(), String> = (|| {
        let tracked_from_base = list_tracked_diff_files(root, &base_sha)?;
        let untracked_all = list_untracked_files(root)?;
        let configured_testpaths = read_pytest_testpaths(root, Some(&base_sha));

        let is_overlay_candidate = |f: &str| {
            is_colocated_test_path(f)
                || is_test_owned_path(f)
                || is_configured_test_path(f, &configured_testpaths)
                || overlay_matcher.as_ref().is_some_and(|m| m.matches(f))
        };

        let overlay_paths: Vec<String> = if skip_overlay {
            Vec::new()
        } else {
            let mut set = BTreeSet::new();
            for f in &tracked_from_base {
                if is_overlay_candidate(f) {
                    set.insert(f.clone());
                }
            }
            for f in &untracked_all {
                if is_overlay_candidate(f) {
                    set.insert(f.clone());
                }
            }
            set.into_iter().collect()
        };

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
        if !overlay_paths.is_empty() {
            copied_paths = copy_working_tree_overlay(root, &base_worktree, &overlay_paths, true)?;
        }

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

        // Mirror tracked uncommitted changes onto head worktree, plus overlay candidates
        // (and all untracked files if `--include-untracked` was opted into).
        let mut head_mirror: BTreeSet<String> = list_tracked_diff_files(root, &head_sha)?
            .into_iter()
            .collect();
        for p in &overlay_paths {
            head_mirror.insert(p.clone());
        }
        if opts.include_untracked {
            for p in &untracked_all {
                head_mirror.insert(p.clone());
            }
        }
        let head_mirror_vec: Vec<String> = head_mirror.into_iter().collect();
        if !head_mirror_vec.is_empty() {
            let _ = copy_working_tree_overlay(root, &head_worktree, &head_mirror_vec, true)?;
        }

        if let Some(setup_cmd) = req.setup.filter(|s| !s.trim().is_empty()) {
            let bs = exec_shell(setup_cmd, &base_worktree, req.env, &exec_cfg);
            if !bs.ok {
                return Err(format!(
                    "base --setup failed (exit {}): {}",
                    bs.exit_code
                        .map(|c| c.to_string())
                        .unwrap_or_else(|| "none".to_string()),
                    bs.summary
                ));
            }
            let hs = exec_shell(setup_cmd, &head_worktree, req.env, &exec_cfg);
            if !hs.ok {
                return Err(format!(
                    "head --setup failed (exit {}): {}",
                    hs.exit_code
                        .map(|c| c.to_string())
                        .unwrap_or_else(|| "none".to_string()),
                    hs.summary
                ));
            }
        } else if !opts.exact_base {
            // Under `--exact-base`, never symlink caller's local dependency directories into
            // either worktree so base and head run under symmetric dependency isolation
            // (preventing false `Proved` on zero-diff branches when caller deps exist).
            let target_wts = [base_worktree.as_path(), head_worktree.as_path()];
            let (links, dirs) =
                symlink_local_dependency_dirs(root, &target_wts, &tracked_from_base);
            linked_dep_links = links;
            linked_dep_dirs = dirs;
        }

        base_phase = Some(exec_shell(test, &base_worktree, req.env, &exec_cfg));
        head_phase = Some(exec_shell(test, &head_worktree, req.env, &exec_cfg));
        Ok(())
    })();

    if let Err(err) = run_res {
        setup_error = cause_text(&err, &[]);
    }
    for link_path in &linked_dep_links {
        let _ = remove_symlink_cross_platform(link_path);
    }
    for wt in &created_worktrees {
        let s = wt.to_string_lossy();
        let _ = git_exec(root, &["worktree", "remove", "--force", &s]);
    }
    drop(worktree_parent);

    let expected_found = base_phase.as_ref().is_some_and(|bp| {
        !bp.ok
            && !bp.timed_out
            && !bp.signal_terminated
            && !bp.missing_runner
            && match match_mode {
                ExpectMatchMode::ExitNonZero => true,
                ExpectMatchMode::Substring => {
                    bp.stdout.contains(expect) || bp.stderr.contains(expect)
                }
                ExpectMatchMode::Regex => expect_regex
                    .as_ref()
                    .is_some_and(|re| re.is_match(&bp.stdout) || re.is_match(&bp.stderr)),
            }
    });

    let mut not_proved_reasons = Vec::new();
    let (outcome, reason, exit_code) = if !setup_error.is_empty() {
        not_proved_reasons.push(format!(
            "Setup failure prevented bug-contrast proof: {setup_error}. Pass --setup CMD if dependencies must be installed in fresh worktrees."
        ));
        (OUTCOME_NOT_PROVED, "setup-error", EXIT_NOT_PROVED)
    } else if base_phase.as_ref().is_some_and(|p| p.timed_out)
        || head_phase.as_ref().is_some_and(|p| p.timed_out)
    {
        let (which, phase_ref) = if base_phase.as_ref().is_some_and(|p| p.timed_out) {
            ("base", base_phase.as_ref())
        } else {
            ("head", head_phase.as_ref())
        };
        let tail = format_tail_snippet(phase_ref.map(|p| p.tail_lines.as_slice()).unwrap_or(&[]));
        not_proved_reasons.push(format!(
            "Bug-contrast {which} run timed out after {timeout_label_mins} min; rerun with --timeout MIN. Log tail: {tail}"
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
    } else if base_phase.as_ref().is_some_and(|p| p.signal_terminated)
        || head_phase.as_ref().is_some_and(|p| p.signal_terminated)
    {
        let (which, label) = if base_phase.as_ref().is_some_and(|p| p.signal_terminated) {
            ("base", base_phase.as_ref().unwrap().signal_label())
        } else {
            ("head", head_phase.as_ref().unwrap().signal_label())
        };
        not_proved_reasons.push(format!(
            "Bug-contrast {which} run was interrupted by {label} before completion."
        ));
        (
            OUTCOME_NOT_PROVED,
            if which == "base" {
                "base-interrupted"
            } else {
                "head-interrupted"
            },
            EXIT_NOT_PROVED,
        )
    } else if base_phase.as_ref().is_some_and(|p| p.missing_runner)
        || head_phase.as_ref().is_some_and(|p| p.missing_runner)
    {
        let detail = base_phase
            .as_ref()
            .filter(|p| p.missing_runner)
            .or_else(|| head_phase.as_ref().filter(|p| p.missing_runner))
            .map(|p| {
                if !p.setup_error.is_empty() {
                    p.setup_error.as_str()
                } else {
                    p.summary.as_str()
                }
            })
            .unwrap_or("command failed to start");
        not_proved_reasons.push(format!(
            "Runner unavailable prevented bug-contrast proof: {detail}. Pass --setup CMD or install the runner on PATH."
        ));
        (OUTCOME_NOT_PROVED, "runner-unavailable", EXIT_NOT_PROVED)
    } else if !head_phase.as_ref().is_some_and(|p| p.ok) {
        (OUTCOME_FAILED, "head-fails", EXIT_FAILED)
    } else if base_phase.as_ref().is_some_and(|p| p.ok) {
        (OUTCOME_FAILED, "base-passes", EXIT_FAILED)
    } else if !expected_found {
        let bp_code = base_phase
            .as_ref()
            .and_then(|p| p.exit_code)
            .map(|c| c.to_string())
            .unwrap_or_else(|| "null".to_string());
        let obs = base_phase
            .as_ref()
            .map(|p| p.summary.as_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("no output");
        not_proved_reasons.push(format!(
            "Base failed (exit {bp_code}), but output did not match expected ({}) {} (observed: {obs}).",
            match_mode.as_str(),
            serde_json::to_string(expect).unwrap_or_else(|_| format!("\"{expect}\""))
        ));
        (OUTCOME_NOT_PROVED, "wrong-reason", EXIT_NOT_PROVED)
    } else {
        (OUTCOME_PROVED, "proved", EXIT_PROVED)
    };

    let cli_version_check = check_repo_cli_version(root, current_cli_version());
    let mut rec = serde_json::Map::new();
    rec.insert("schema_version".into(), json!("pdd.prove.v2"));
    rec.insert("mode".into(), json!("bug-contrast"));
    rec.insert("outcome".into(), json!(outcome));
    rec.insert("reason".into(), json!(reason));
    rec.insert("exit_code".into(), json!(exit_code));
    rec.insert("baseRef".into(), json!(requested_base));
    rec.insert("baseSha".into(), json!(base_sha));
    rec.insert("headSha".into(), json!(head_sha));
    rec.insert("exactBase".into(), json!(opts.exact_base));
    rec.insert("noOverlay".into(), json!(skip_overlay));
    rec.insert("expectMatch".into(), json!(match_mode.as_str()));
    rec.insert("overlayPaths".into(), json!(copied_paths));
    if !linked_dep_dirs.is_empty() {
        rec.insert("linkedDependencyDirs".into(), json!(linked_dep_dirs));
    }
    rec.insert("test".into(), json!(test));
    rec.insert("expect".into(), json!(expect));
    rec.insert(
        "base".into(),
        phase_json(base_phase.as_ref(), Some(expected_found)),
    );
    rec.insert("head".into(), phase_json(head_phase.as_ref(), None));
    rec.insert("cliVersionCheck".into(), cli_version_check.to_prove_json());
    rec.insert("notProvedReasons".into(), json!(not_proved_reasons));
    let receipt = Value::Object(rec);

    if req.json {
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&receipt).unwrap_or_default()
        ));
    } else {
        for line in cli_version_check.warning_lines("Warning: CLI version: ", "  fix: ") {
            let _ = write_stdout_epipe_safe(&format!("{line}\n"));
        }
        if outcome == OUTCOME_PROVED {
            let short_sha: String = base_sha.chars().take(7).collect();
            let match_desc = if match_mode == ExpectMatchMode::ExitNonZero {
                "non-zero exit".to_string()
            } else {
                format!(
                    "expected {}",
                    serde_json::to_string(expect).unwrap_or_else(|_| format!("\"{expect}\""))
                )
            };
            let _ = write_stdout_epipe_safe(&format!(
                "Proved: `{test}` failed on base ({short_sha}) with {match_desc} and passed on head.\n"
            ));
        } else {
            let exit_of = |p: Option<&CommandResult>| {
                p.and_then(|r| r.exit_code)
                    .map_or_else(|| "none".to_string(), |c| c.to_string())
            };
            let mut detail = not_proved_reasons.first().cloned().unwrap_or_else(|| {
                format!(
                    "base exit {}, head exit {}",
                    exit_of(base_phase.as_ref()),
                    exit_of(head_phase.as_ref())
                )
            });
            if reason == "base-passes" && !copied_paths.is_empty() {
                detail.push_str(
                    " (hint: pass --exact-base or --no-overlay if overlaying modified tests caused base to pass)",
                );
            }
            write_stderr_safe(&format!("{outcome} [{reason}]: {detail}\n"));
        }
    }

    ProveOutput {
        exit_code,
        outcome: outcome.to_string(),
        receipt: Some(receipt),
    }
}

// Prompt: prompts/cli/live-local-integrity.prompt.md

//! Real sandboxed disposable-copy weak-Story mutation checker (`pdd prove --check-mutations`).
//!
//! Security & integrity invariants:
//! - Canonicalizes prompt paths and rejects any path escaping `repo_root` (no `..`/symlink escape)
//! - Respects `--trust-base` when loading `verify` configuration
//! - Acquires a machine-wide live slot and executes BOTH the baseline pre-check AND every
//!   mutant check strictly INSIDE `SandboxRunner` (never unsandboxed host `/bin/sh -c`)
//! - Mandatory baseline pre-check: if the check fails on the UNMUTATED repository, aborts
//!   honestly with `status: "baseline_failed"` / exit `1` instead of falsely claiming `Proved`!
//! - Scans all `.prompt.md` files under `prompts/` when no single prompt is pinned.

use super::policy::{BLOCKED_BY_SANDBOX_LINE, BLOCKED_BY_VM_SANDBOX_LINE, NOT_READY_LINE};
use super::sandbox::{PrepareFailure, SandboxMode, SandboxRunner};
use super::slots::LiveRunSlot;
use pdd_core::live_local::{
    check_story_mutation, detect_repo_trust, extract_prompt_rules, probe_host_readiness_readonly,
    LiveLocalDeclarations, MutantStoryResult, MutationCheckResult, MutationRuleOutcome, RepoTrust,
};
use pdd_core::verify_paths::load_verify_config;
use pdd_infra::git::{resolve_commit, resolve_default_base_ref};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

const MUTATION_TIMEOUT_MS: u64 = 30_000;

/// Resolve & canonicalize target `.prompt.md` files strictly inside `repo_root`.
fn discover_target_prompts(
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Vec<(PathBuf, String)>, String> {
    let canon_repo = fs::canonicalize(repo_root)
        .map_err(|e| format!("Failed to canonicalize repository root: {e}"))?;

    if let Some(rel) = env
        .get("PDD_MUTATION_PROMPT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        if Path::new(rel).is_absolute()
            || Path::new(rel)
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            return Err(format!(
                "Invalid PDD_MUTATION_PROMPT \"{rel}\": path must stay within repository."
            ));
        }
        let candidate = canon_repo.join(rel);
        let canon_prompt = fs::canonicalize(&candidate)
            .map_err(|e| format!("Invalid PDD_MUTATION_PROMPT \"{rel}\": cannot resolve ({e})."))?;
        if !canon_prompt.starts_with(&canon_repo) || !canon_prompt.is_file() {
            return Err(format!(
                "Invalid PDD_MUTATION_PROMPT \"{rel}\": path escapes repository root."
            ));
        }
        let norm_rel = canon_prompt
            .strip_prefix(&canon_repo)
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .map_err(|_| "Prompt path outside repository.".to_string())?;
        return Ok(vec![(canon_prompt, norm_rel)]);
    }

    let mut found = Vec::new();
    collect_files_with_suffix(
        &canon_repo,
        &canon_repo.join("prompts"),
        ".prompt.md",
        &mut found,
    );
    if found.is_empty() {
        collect_files_with_suffix(&canon_repo, &canon_repo, ".prompt.md", &mut found);
    }
    found.sort_by(|a, b| a.1.cmp(&b.1));
    Ok(found)
}

/// Find the first Story markdown file under `user_stories/` or `stories/` in lexical order.
fn discover_target_story(repo_root: &Path, env: &BTreeMap<String, String>) -> String {
    if let Some(rel) = env
        .get("PDD_MUTATION_STORY")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return rel.to_string();
    }
    let canon_repo = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
    let mut found = Vec::new();
    for dir in ["user_stories", "stories"] {
        collect_files_with_suffix(&canon_repo, &canon_repo.join(dir), ".md", &mut found);
    }
    found.sort_by(|a, b| a.1.cmp(&b.1));
    found
        .into_iter()
        .next()
        .map(|(_, rel)| rel)
        .unwrap_or_else(|| "user_stories/story.md".to_string())
}

fn collect_files_with_suffix(
    canon_repo: &Path,
    dir: &Path,
    suffix: &str,
    out: &mut Vec<(PathBuf, String)>,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut sorted: Vec<_> = entries.flatten().collect();
    sorted.sort_by_key(|e| e.file_name());
    for entry in sorted {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') || name == "node_modules" || name == "target" {
            continue;
        }
        let Ok(lmeta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if lmeta.file_type().is_symlink() {
            continue;
        }
        if lmeta.file_type().is_dir() {
            collect_files_with_suffix(canon_repo, &path, suffix, out);
        } else if lmeta.file_type().is_file() && name.ends_with(suffix) {
            if let Ok(canon) = fs::canonicalize(&path) {
                if canon.starts_with(canon_repo) {
                    if let Ok(rel) = canon.strip_prefix(canon_repo) {
                        let rel_str = rel.to_string_lossy().replace('\\', "/");
                        out.push((canon, rel_str));
                    }
                }
            }
        }
    }
}

/// Remove a single line (by 0-based index) from `text`.
fn remove_line(text: &str, line_idx: usize) -> String {
    let mut out = String::new();
    for (idx, line) in text.lines().enumerate() {
        if idx == line_idx {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// Safely write mutated content inside `work_dir` after checking symlink_metadata & containment.
fn write_mutated_copy_safe(work_dir: &Path, rel_prompt: &str, content: &str) -> Result<(), String> {
    let canon_work =
        fs::canonicalize(work_dir).map_err(|e| format!("Invalid sandbox work_dir: {e}"))?;
    let target = canon_work.join(rel_prompt);
    let lmeta = fs::symlink_metadata(&target)
        .map_err(|e| format!("Mutated prompt target missing in disposable copy: {e}"))?;
    if lmeta.file_type().is_symlink() || !lmeta.file_type().is_file() {
        return Err("Refusing to overwrite symlink or non-regular prompt target.".to_string());
    }
    let canon_target = fs::canonicalize(&target)
        .map_err(|e| format!("Failed to canonicalize mutated target: {e}"))?;
    if !canon_target.starts_with(&canon_work) {
        return Err("Refusing to write mutated prompt outside sandbox work_dir.".to_string());
    }
    fs::write(&canon_target, content).map_err(|e| format!("Failed to write mutated copy: {e}"))
}

/// Execute the sandboxed weak-Story mutation check against disposable copies of `repo_root`.
pub fn evaluate_repo_mutations(
    repo_root: &Path,
    trust_base: bool,
    base_ref_opt: Option<&str>,
    sandbox_mode_opt: Option<&str>,
    env: &BTreeMap<String, String>,
) -> Result<MutationCheckResult, String> {
    let repo_trust = detect_repo_trust(env);
    if let Some(mode_raw) = sandbox_mode_opt {
        if mode_raw != "os" && mode_raw != "vm" {
            return Err("Invalid --sandbox value; expected os or vm.".to_string());
        }
        if mode_raw == "os" && repo_trust == RepoTrust::Untrusted {
            return Err(
                "Untrusted repos require VM isolation; --sandbox os is forbidden.".to_string(),
            );
        }
    }
    let effective_mode = if sandbox_mode_opt == Some("vm") || repo_trust == RepoTrust::Untrusted {
        SandboxMode::Vm
    } else {
        SandboxMode::Os
    };

    let prompts = discover_target_prompts(repo_root, env)?;
    if prompts.is_empty() {
        return Err("empty_rules: no .prompt.md file found in repository.".to_string());
    }
    let story_rel = discover_target_story(repo_root, env);
    let multi_prompt = prompts.len() > 1;

    let mut rule_jobs: Vec<(String, String, String, String, usize)> = Vec::new();
    for (abs_path, rel_path) in &prompts {
        let text =
            fs::read_to_string(abs_path).map_err(|e| format!("Failed to read {rel_path}: {e}"))?;
        let rules = extract_prompt_rules(&text);
        let stem = abs_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("prompt")
            .trim_end_matches(".prompt");
        for (rule_id, rule_text, line_idx) in rules {
            let full_id = if multi_prompt {
                format!("{stem}:{rule_id}")
            } else {
                rule_id
            };
            rule_jobs.push((rel_path.clone(), text.clone(), full_id, rule_text, line_idx));
        }
    }
    if rule_jobs.is_empty() {
        return Err("empty_rules: no mutable rules found in repository prompts.".to_string());
    }

    let trust_ref = if trust_base {
        let requested = base_ref_opt
            .map(String::from)
            .or_else(|| resolve_default_base_ref(repo_root));
        requested.and_then(|r| resolve_commit(repo_root, &r))
    } else {
        None
    };
    if trust_base && trust_ref.is_none() {
        let unevaluated_rules = rule_jobs.into_iter().map(|(_, _, id, _, _)| id).collect();
        return Ok(MutationCheckResult {
            status: "not_proved".to_string(),
            outcome: "Not proved".to_string(),
            exit_code: 3,
            killed_rules: Vec::new(),
            surviving_rules: Vec::new(),
            unevaluated_rules,
            diagnostic: "Mutation check skipped: base ref could not be resolved under --trust-base; refusing worktree verify config fallback.".to_string(),
        });
    }

    let check_cmd = {
        #[cfg(any(test, debug_assertions))]
        let override_cmd = env
            .get("PDD_MUTATION_CHECK_CMD")
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());
        #[cfg(not(any(test, debug_assertions)))]
        let override_cmd: Option<String> = None;

        override_cmd.or_else(|| {
            let cfg = load_verify_config(repo_root, trust_ref.as_deref());
            cfg.test_cmd()
                .map(String::from)
                .or_else(|| cfg.paths().first().map(|p| p.run().to_string()))
        })
    };

    let primary_prompt_rel = prompts[0].1.clone();

    let Some(cmd_str) = check_cmd else {
        let outcomes: Vec<MutationRuleOutcome> = rule_jobs
            .into_iter()
            .map(|(_, _, rule_id, rule_text, _)| MutationRuleOutcome {
                id: rule_id,
                rule: rule_text,
                mutant_story_result: MutantStoryResult::NotProved,
            })
            .collect();
        return check_story_mutation(&primary_prompt_rel, &story_rel, &outcomes);
    };

    // Enforce repo or signed-owner skip-mode approval BEFORE executing repo verify commands!
    let snap =
        probe_host_readiness_readonly(repo_root, &LiveLocalDeclarations::default(), env, 1_000);
    let approved = snap.approved() || (snap.owner_approved() && snap.auto_approve_signed());
    if !approved {
        write_stderr_safe(&format!("{NOT_READY_LINE}\n"));
        let unevaluated_rules = rule_jobs.into_iter().map(|(_, _, id, _, _)| id).collect();
        return Ok(MutationCheckResult {
            status: "not_proved".to_string(),
            outcome: "Not proved".to_string(),
            exit_code: 3,
            killed_rules: Vec::new(),
            surviving_rules: Vec::new(),
            unevaluated_rules,
            diagnostic: format!(
                "Mutation check skipped: repository is not approved for sandbox execution. {NOT_READY_LINE}"
            ),
        });
    }

    // Acquire machine-wide live slot and prepare a verified OS or VM sandbox (NEVER run unsandboxed!).
    let slot = LiveRunSlot::acquire(env, None)
        .map_err(|e| format!("Failed to acquire sandbox slot for mutation check: {e}"))?;
    let runner = match SandboxRunner::prepare_with_mode(
        slot.run_id(),
        repo_root,
        env,
        &BTreeMap::new(),
        Vec::new(),
        Vec::new(),
        effective_mode,
        false,
    ) {
        Ok(r) => r,
        Err((PrepareFailure::VmUnavailable | PrepareFailure::VmSelfTestFailed, _)) => {
            write_stderr_safe(&format!("{BLOCKED_BY_VM_SANDBOX_LINE}\n"));
            let outcomes: Vec<MutationRuleOutcome> = rule_jobs
                .into_iter()
                .map(|(_, _, rule_id, rule_text, _)| MutationRuleOutcome {
                    id: rule_id,
                    rule: rule_text,
                    mutant_story_result: MutantStoryResult::NotProved,
                })
                .collect();
            return check_story_mutation(&primary_prompt_rel, &story_rel, &outcomes);
        }
        Err((PrepareFailure::Unavailable | PrepareFailure::SelfTestFailed, _)) => {
            write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
            let outcomes: Vec<MutationRuleOutcome> = rule_jobs
                .into_iter()
                .map(|(_, _, rule_id, rule_text, _)| MutationRuleOutcome {
                    id: rule_id,
                    rule: rule_text,
                    mutant_story_result: MutantStoryResult::NotProved,
                })
                .collect();
            return check_story_mutation(&primary_prompt_rel, &story_rel, &outcomes);
        }
    };
    slot.record_active_resources(runner.scratch_root(), &[]);

    // MANDATORY BASELINE PRE-CHECK on the UNMUTATED disposable sandbox copy!
    let base_args = vec!["-c".to_string(), cmd_str.clone()];
    let baseline = runner.run_command("/bin/sh", &base_args, &BTreeMap::new(), MUTATION_TIMEOUT_MS);
    let baseline_passed = baseline
        .as_ref()
        .is_ok_and(|out| out.ok() && !out.timed_out());
    if !baseline_passed {
        let _ = runner.release();
        return Ok(MutationCheckResult {
            status: "baseline_failed".to_string(),
            outcome: "Failed".to_string(),
            exit_code: 1,
            killed_rules: Vec::new(),
            surviving_rules: Vec::new(),
            unevaluated_rules: rule_jobs.into_iter().map(|(_, _, id, _, _)| id).collect(),
            diagnostic: format!(
                "Mutation check aborted: baseline check failed on unmutated {story_rel}."
            ),
        });
    }

    // Mutate one rule at a time strictly inside the sandbox work_dir, then restore original text.
    let mut outcomes = Vec::with_capacity(rule_jobs.len());
    for (rel_prompt, orig_text, rule_id, rule_text, line_idx) in rule_jobs {
        let mutated_text = remove_line(&orig_text, line_idx);
        let mutant_result =
            if write_mutated_copy_safe(runner.work_dir(), &rel_prompt, &mutated_text).is_err() {
                MutantStoryResult::NotProved
            } else {
                let mut extra = BTreeMap::new();
                extra.insert("PDD_MUTATED_PROMPT".to_string(), rel_prompt.clone());
                extra.insert("PDD_MUTATED_RULE_ID".to_string(), rule_id.clone());
                let args = vec!["-c".to_string(), cmd_str.clone()];
                let res = runner.run_command("/bin/sh", &args, &extra, MUTATION_TIMEOUT_MS);
                let _ = write_mutated_copy_safe(runner.work_dir(), &rel_prompt, &orig_text);
                match res {
                    Ok(out) if out.timed_out() => MutantStoryResult::NotProved,
                    Ok(out) if out.ok() => MutantStoryResult::Passed,
                    Ok(_) => MutantStoryResult::Failed,
                    Err(_) => MutantStoryResult::NotProved,
                }
            };

        outcomes.push(MutationRuleOutcome {
            id: rule_id,
            rule: rule_text,
            mutant_story_result: mutant_result,
        });
    }

    let _ = runner.release();
    check_story_mutation(&primary_prompt_rel, &story_rel, &outcomes)
}

/// CLI entry point for `pdd prove --check-mutations [--trust-base | --trust-worktree] [--base REF] [--sandbox os|vm] [--json]`.
pub fn run_mutation_check_cli(
    repo_root: &Path,
    trust_base: bool,
    base_ref: Option<&str>,
    sandbox_mode: Option<&str>,
    json: bool,
    env: &BTreeMap<String, String>,
) -> i32 {
    match evaluate_repo_mutations(repo_root, trust_base, base_ref, sandbox_mode, env) {
        Ok(result) => {
            if json {
                let encoded =
                    serde_json::to_string_pretty(&result).unwrap_or_else(|_| "{}".to_string());
                let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
            } else {
                let _ = write_stdout_epipe_safe(&format!("{}\n", result.diagnostic));
            }
            result.exit_code
        }
        Err(err) => {
            write_stderr_safe(&format!("{err}\n"));
            2
        }
    }
}

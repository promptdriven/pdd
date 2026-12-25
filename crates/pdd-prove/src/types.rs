// Prompt: prompts/cli/prove.prompt.md

//! Shared request/option/output types, exit codes, and worktree/git helpers for `pdd-prove`.

use crate::exec::DEFAULT_TIMEOUT_MS;
use pdd_core::live_local::LiveLocalReport;
use pdd_infra::git::{git_exec, split_null_tokens};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::{cause_text, format_teaching_detail};
use pdd_infra::subprocess::write_stderr_safe;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::sync::Arc;

/// Outcome returned by the optional native live-local proof stage hook.
#[derive(Debug, Clone)]
pub struct LiveLocalProveOutcome {
    pub exit_code: i32,
    pub report: LiveLocalReport,
}

type LiveLocalHookFn =
    dyn Fn(&Path, Option<&str>, &BTreeMap<String, String>) -> LiveLocalProveOutcome + Send + Sync;

/// Cloneable callback invoked by `pdd prove` to run sandboxed live-local proof.
#[derive(Clone)]
pub struct LiveLocalProveHook {
    func: Arc<LiveLocalHookFn>,
}

impl LiveLocalProveHook {
    pub fn new<F>(f: F) -> Self
    where
        F: Fn(&Path, Option<&str>, &BTreeMap<String, String>) -> LiveLocalProveOutcome
            + Send
            + Sync
            + 'static,
    {
        Self { func: Arc::new(f) }
    }

    pub fn run(
        &self,
        repo_root: &Path,
        git_ref: Option<&str>,
        env: &BTreeMap<String, String>,
    ) -> LiveLocalProveOutcome {
        (self.func)(repo_root, git_ref, env)
    }
}

impl fmt::Debug for LiveLocalProveHook {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("LiveLocalProveHook(..)")
    }
}

pub const OUTCOME_PROVED: &str = "Proved";
pub const OUTCOME_FAILED: &str = "Failed";
pub const OUTCOME_NOT_PROVED: &str = "Not proved";
pub const EXIT_PROVED: i32 = 0;
pub const EXIT_FAILED: i32 = 1;
pub const EXIT_USAGE: i32 = 2;
pub const EXIT_NOT_PROVED: i32 = 3;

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
    pub contrast: bool,
    pub isolated: bool,
    /// Bare `--focused` skips repo-wide `verify.test` and runs matched checks.
    /// Combined with `focused_command`, runs that focused command directly.
    pub focused: bool,
    /// Optional explicit command passed via `--focused <cmd>`.
    pub focused_command: Option<String>,
    /// Opt-in to include untracked files in diff/check matching (default: tracked-only).
    pub include_untracked: bool,
    /// Enforce merge-base verification config, protected files, and lint overrides.
    /// Cannot be combined with `trust_worktree`.
    pub trust_base: bool,
    /// Opt in to working-tree verification instead of merge-base trust.
    pub trust_worktree: bool,
    /// Fail closed (exit 3) when the worktree has uncommitted changes.
    pub require_clean: bool,
    /// Show the dirty file preview in human output.
    pub verbose: bool,
    /// Bug-contrast only: run exact `--base` commit without overlays or caller dep symlinks.
    pub exact_base: bool,
    /// Bug-contrast only: skip test overlays while still comparing against merge-base.
    pub no_overlay: bool,
    /// Bug-contrast only: `substring` (default), `regex`, or `exit-nonzero`.
    pub expect_match: Option<String>,
    /// Hard wall-clock per-step limit in whole minutes (`1..=120`).
    pub explicit_timeout_minutes: Option<i32>,
    /// Optional sub-minute timeout override (for tests).
    pub timeout_ms_override: Option<u64>,
    /// Skip the local sandboxed proof stage (`--mock`), leaving required live clauses Not proved.
    pub mock: bool,
    /// True when the caller passed an explicit local-proof option (`--sandbox`, `--real`,
    /// `--dangerously-skip-permissions`, or `--agent-sandbox`), requiring exit `3` if no live
    /// clauses are mapped rather than silently succeeding.
    pub explicit_local_proof: bool,
    /// Optional sandboxed live-local proof stage hook supplied by `pdd-cli`.
    pub live_local_hook: Option<LiveLocalProveHook>,
}

#[derive(Debug, Clone)]
pub struct ProveOutput {
    pub exit_code: i32,
    pub outcome: String,
    pub receipt: Option<Value>,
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
    untracked_paths(root, &[])
}

/// Dependency trees are linked as units, never mirrored as individual untracked files.
pub(crate) fn untracked_overlay_files(root: &Path) -> Result<Vec<String>, String> {
    untracked_paths(
        root,
        &[
            ":(exclude,top)node_modules/",
            ":(exclude,top).venv/",
            ":(exclude,top)venv/",
        ],
    )
}

fn untracked_paths(root: &Path, exclusions: &[&str]) -> Result<Vec<String>, String> {
    let mut args = vec!["ls-files", "--others", "--exclude-standard", "-z", "--"];
    args.extend_from_slice(exclusions);
    let res = git_exec(root, &args);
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

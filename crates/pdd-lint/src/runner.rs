// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use crate::autofix::{apply_safe_lint_fixes, LintFixApplied};
use crate::exit_status::lint_exit_status;
use crate::rules::config::load_project_lint_config;
use crate::rules::diff_spotlight::{
    run_diff_spotlight_with_options, DiffSpotlightResult, GIT_EMPTY_TREE_SHA,
};
use crate::rules::negative_probes::{
    check_negative_probe_retention_indexed, StoryCriteriaIndex, DROPPED_NEGATIVE_PROBES_CODE,
};
use crate::rules::scenario_compile_lint::collect_planned_scenario_findings;
use crate::rules::scope::{is_fixture_dir, resolve_lint_scope, LintScope, LintScopeRequest};
use crate::rules::{
    extract_prompt_card_path, is_ci_env, is_scoped_slice_worker, lint_repo_project_with_options,
    lint_repo_project_with_svg, LintFinding, ProjectLintCounts, ProjectLintRequest,
    ProjectLintResult, PromptMetrics, SparseCardFilter,
};
use crate::story::is_candidate_scenario_json;
use pdd_core::discovery::preflight::{standalone_prompt_problems, PreflightCache};
use pdd_core::discovery::story_plan::{plan_for_lint, PlanOptions, NAMED_CRITERIA_WARNING};
use pdd_core::discovery::{
    discover_project_for_lint, match_tests_for_lint, sparse_story_dependencies, DiscoveredProject,
};
use pdd_core::graph::facts::is_lintable_story_path;
use pdd_core::workspace::{load_workspace_policy, WorkspaceError};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{
    git_exec, git_root, git_show, git_workspace_files, sparse_scope_note, split_null_tokens,
    walk_workspace_files, GitWorkspaceFiles, SPARSE_PATH_GUIDANCE,
};
use pdd_infra::redact::{format_diagnostic_line, DiagnosticSpec};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct LocalLintRequest<'a> {
    pub cwd: &'a Path,
    pub words: &'a [String],
    pub json: bool,
    pub diff: Option<Option<&'a str>>,
    pub base_ref: Option<&'a str>,
    pub include_svg: bool,
}

impl<'a> LocalLintRequest<'a> {
    pub fn new(cwd: &'a Path, words: &'a [String]) -> Self {
        Self {
            cwd,
            words,
            json: false,
            diff: None,
            base_ref: None,
            include_svg: true,
        }
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct LocalLintOptions {
    pub no_git: bool,
    pub metrics: bool,
    pub max_warnings: Option<usize>,
    pub fix: bool,
    pub no_fix: bool,
    /// When `true`, enables default safe local auto-fix (`prompt-card-sync`, `trailing-newline`,
    /// and unambiguous relative link path/case normalization) outside CI, scoped slice workers,
    /// sparse checkouts, and `--no-fix`.
    pub auto_fix_default: bool,
    pub contracts_only: bool,
    /// Explicit CI override (from CLI `opts.env` or tests); `None` checks process `CI`/`GITHUB_ACTIONS`.
    pub ci: Option<bool>,
}

#[derive(Debug, Clone, Serialize)]
struct LocalLintPayload<'a> {
    schema_version: &'static str,
    ok: bool,
    exit_code: i32,
    local_only: bool,
    summary_line: String,
    counts: ProjectLintCounts,
    #[serde(skip_serializing_if = "Option::is_none")]
    metrics: Option<LintMetrics<'a>>,
    problems: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unmatched: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    infos: Vec<String>,
    warnings: Vec<String>,
    findings: Vec<LintFinding>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    notes: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    diff: Option<&'a DiffSpotlightResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    fixes_applied: Option<Vec<LintFixApplied>>,
}

#[derive(Debug, Clone, Serialize)]
struct LintMetrics<'a> {
    prompts: &'a [PromptMetrics],
}

fn plural(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

fn is_prompt_card_drift_code(code: &str) -> bool {
    matches!(code, "prompt-card-missing" | "prompt-card-stale")
}

fn format_prompt_card_info_summary(count: usize) -> String {
    if count == 1 {
        "Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this.".to_string()
    } else {
        format!("Info: {count} prompt cards are missing/stale. Run pdd lint --fix. CI checks this.")
    }
}

fn format_offline_summary_with_info(
    ok: bool,
    counts: ProjectLintCounts,
    error_count: usize,
    warning_count: usize,
    info_count: usize,
) -> String {
    let base = format_offline_summary(ok, counts, error_count, warning_count);
    if info_count == 0 {
        base
    } else if let Some(prefix) = base.strip_suffix(')') {
        format!("{prefix}, {info_count} info)")
    } else {
        base
    }
}

pub fn format_offline_summary(
    ok: bool,
    counts: ProjectLintCounts,
    error_count: usize,
    warning_count: usize,
) -> String {
    let status = if ok { "Lint OK" } else { "Lint FAILED" };
    let mut parts = vec![
        plural(counts.prompts, "prompt", "prompts"),
        plural(counts.stories, "Story", "Stories"),
        plural(counts.tests, "test", "tests"),
    ];
    if counts.drawings > 0 {
        parts.push(plural(counts.drawings, "drawing", "drawings"));
    }
    format!(
        "{status}: {} ({}, {})",
        parts.join(", "),
        plural(error_count, "error", "errors"),
        plural(warning_count, "warning", "warnings")
    )
}

fn write_lint_failure(
    json: bool,
    metrics: bool,
    msg: &str,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    if json {
        let payload = LocalLintPayload {
            schema_version: "pdd.local-lint.v1",
            ok: false,
            exit_code: 2,
            local_only: true,
            summary_line: msg.to_string(),
            counts: ProjectLintCounts::default(),
            metrics: metrics.then_some(LintMetrics { prompts: &[] }),
            problems: vec![msg.to_string()],
            unmatched: None,
            infos: Vec::new(),
            warnings: Vec::new(),
            findings: Vec::new(),
            notes: Vec::new(),
            diff: None,
            fixes_applied: None,
        };
        stdout_buf.push_str(&format!(
            "{}\n",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        ));
    } else {
        stderr_buf.push_str(&format!("{msg}\n"));
    }
    2
}

pub fn run_local_lint(req: &LocalLintRequest<'_>) -> i32 {
    run_local_lint_with_no_git(req, false)
}

pub fn run_local_lint_with_no_git(req: &LocalLintRequest<'_>, no_git: bool) -> i32 {
    run_local_lint_with_options(req, no_git, false)
}

pub fn run_local_lint_with_options(req: &LocalLintRequest<'_>, no_git: bool, metrics: bool) -> i32 {
    run_local_lint_with_warning_limit(req, no_git, metrics, None)
}

pub fn run_local_lint_with_warning_limit(
    req: &LocalLintRequest<'_>,
    no_git: bool,
    metrics: bool,
    max_warnings: Option<usize>,
) -> i32 {
    run_local_lint_with_opts(
        req,
        LocalLintOptions {
            no_git,
            metrics,
            max_warnings,
            ..LocalLintOptions::default()
        },
    )
}

pub fn run_local_lint_with_opts(req: &LocalLintRequest<'_>, opts: LocalLintOptions) -> i32 {
    let mut out = String::new();
    let mut err = String::new();
    let code = run_lint(req, opts, &mut out, &mut err);
    if !err.is_empty() {
        write_stderr_safe(&err);
    }
    if !out.is_empty() {
        let _ = write_stdout_epipe_safe(&out);
    }
    code
}

pub fn run_local_lint_buffered(
    req: &LocalLintRequest<'_>,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_local_lint_buffered_with_warning_limit(req, None, stdout_buf, stderr_buf)
}

pub fn run_local_lint_buffered_with_warning_limit(
    req: &LocalLintRequest<'_>,
    max_warnings: Option<usize>,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_lint(
        req,
        LocalLintOptions {
            max_warnings,
            ..LocalLintOptions::default()
        },
        stdout_buf,
        stderr_buf,
    )
}

pub fn run_local_lint_buffered_with_no_git(
    req: &LocalLintRequest<'_>,
    no_git: bool,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_lint(
        req,
        LocalLintOptions {
            no_git,
            ..LocalLintOptions::default()
        },
        stdout_buf,
        stderr_buf,
    )
}

pub fn run_local_lint_buffered_with_opts(
    req: &LocalLintRequest<'_>,
    opts: LocalLintOptions,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_lint(req, opts, stdout_buf, stderr_buf)
}

fn list_repo_files(root: &Path, is_git_repo: bool) -> Result<GitWorkspaceFiles, String> {
    if is_git_repo {
        match git_workspace_files(root) {
            result @ Ok(_) => return result,
            Err(err) if git_root(root).is_some() => return Err(err),
            Err(_) => {}
        }
    }
    walk_workspace_files(root).map(|files| GitWorkspaceFiles {
        files,
        ..Default::default()
    })
}

fn run_lint(
    req: &LocalLintRequest<'_>,
    opts: LocalLintOptions,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    let LocalLintOptions {
        no_git,
        metrics,
        max_warnings,
        fix,
        no_fix,
        auto_fix_default,
        contracts_only,
        ci,
    } = opts;
    let is_ci = ci.unwrap_or_else(is_ci_env);
    if fix && no_fix {
        let msg = "Use either --fix or --no-fix with pdd lint, not both.";
        return write_lint_failure(req.json, metrics, msg, stdout_buf, stderr_buf);
    }
    let is_diff_requested = req.diff.is_some();
    if no_git && is_diff_requested {
        let msg = "pdd lint --no-git cannot be used with --diff; --diff requires a Git repository.";
        if req.json {
            let payload = LocalLintPayload {
                schema_version: "pdd.local-lint.v1",
                ok: false,
                exit_code: 2,
                local_only: true,
                summary_line: msg.to_string(),
                counts: ProjectLintCounts::default(),
                metrics: metrics.then_some(LintMetrics { prompts: &[] }),
                problems: vec![msg.to_string()],
                unmatched: None,
                infos: Vec::new(),
                warnings: Vec::new(),
                findings: Vec::new(),
                notes: Vec::new(),
                diff: None,
                fixes_applied: None,
            };
            stdout_buf.push_str(&format!(
                "{}\n",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            ));
        } else {
            stderr_buf.push_str(&format!("{msg}\n"));
        }
        return 2;
    }

    let (root, is_git_repo) = if no_git {
        (
            fs::canonicalize(req.cwd).unwrap_or_else(|_| req.cwd.to_path_buf()),
            false,
        )
    } else if let Some(gr) = git_root(req.cwd) {
        (fs::canonicalize(&gr).unwrap_or(gr), true)
    } else {
        (
            fs::canonicalize(req.cwd).unwrap_or_else(|_| req.cwd.to_path_buf()),
            false,
        )
    };
    let listed_files = list_repo_files(&root, is_git_repo);
    let Ok(listing) = listed_files else {
        let msg = "Local lint failed to list repository files: git ls-files failed. Run inside a Git repository.";
        return write_lint_failure(req.json, metrics, msg, stdout_buf, stderr_buf);
    };
    let resolved_diff_base: Option<&str> = req
        .diff
        .and_then(|inner| inner)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .or_else(|| req.base_ref.map(str::trim).filter(|s| !s.is_empty()));

    let mut diff_result: Option<DiffSpotlightResult> = None;
    if is_diff_requested {
        let dr = run_diff_spotlight_with_options(&root, resolved_diff_base, None, false);
        if !dr.base_available() {
            if dr.invalid_explicit_base() || dr.not_git() {
                let msg = dr.base_error().map(String::from).unwrap_or_else(|| {
                    format!(
                        "Invalid --diff base ref \"{}\".",
                        resolved_diff_base.unwrap_or("")
                    )
                });
                if req.json {
                    let payload = LocalLintPayload {
                        schema_version: "pdd.local-lint.v1",
                        ok: false,
                        exit_code: 2,
                        local_only: true,
                        summary_line: msg.clone(),
                        counts: ProjectLintCounts::default(),
                        metrics: metrics.then_some(LintMetrics { prompts: &[] }),
                        problems: vec![msg],
                        unmatched: None,
                        infos: Vec::new(),
                        warnings: Vec::new(),
                        findings: Vec::new(),
                        notes: Vec::new(),
                        diff: None,
                        fixes_applied: None,
                    };
                    stdout_buf.push_str(&format!(
                        "{}\n",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    ));
                } else {
                    stderr_buf.push_str(&format!("{msg}\n"));
                }
                return 2;
            }
            let problems: Vec<String> = dr
                .errors()
                .iter()
                .map(|e| e.formatted().to_string())
                .collect();
            let counts = ProjectLintCounts::default();
            let summary_line = format_offline_summary(false, counts, problems.len(), 0);
            if req.json {
                let payload = LocalLintPayload {
                    schema_version: "pdd.local-lint.v1",
                    ok: false,
                    exit_code: 1,
                    local_only: true,
                    summary_line,
                    counts,
                    metrics: metrics.then_some(LintMetrics { prompts: &[] }),
                    problems,
                    unmatched: None,
                    infos: Vec::new(),
                    warnings: Vec::new(),
                    findings: Vec::new(),
                    notes: Vec::new(),
                    diff: Some(&dr),
                    fixes_applied: None,
                };
                stdout_buf.push_str(&format!(
                    "{}\n",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                ));
                return 1;
            }
            for e in &problems {
                stderr_buf.push_str(&format!("{e}\n"));
            }
            stdout_buf.push_str(&format!("{summary_line}\n"));
            return 1;
        }
        diff_result = Some(dr);
    }

    let mut scope = resolve_lint_scope(&LintScopeRequest {
        root: &root,
        cwd: req.cwd,
        files: &listing.files,
        words: req.words,
        diff_base_sha: diff_result.as_ref().and_then(|d| d.base_sha()),
        touched_files: diff_result.as_ref().map(|d| d.touched_files()),
        diff_entries: diff_result.as_ref().map(|d| d.changed_entries()),
        extra_deleted_paths: diff_result.as_ref().map(|d| d.deleted_paths()),
        workspace_policy: None,
    });
    scope.set_sparse_exclusions(listing.sparse_exclusions);

    if !scope.unmatched().is_empty() {
        let cwd = fs::canonicalize(req.cwd).unwrap_or_else(|_| req.cwd.to_path_buf());
        let sparse_targets = scope.sparse_targets(&root, &cwd);
        let problems: Vec<String> = scope
            .unmatched()
            .iter()
            .map(|w| {
                if sparse_targets.contains(w) {
                    return format!("Target \"{w}\" is absent from the sparse checkout. {SPARSE_PATH_GUIDANCE}");
                }
                format!(
                    "No prompt, Story, or test matched \"{w}\". Run `pdd status --files` to list available Stories and prompts."
                )
            })
            .collect();
        let summary_line = format!(
            "Lint FAILED: {} unmatched target{} (0 AI calls, 0 network calls)",
            problems.len(),
            if problems.len() == 1 { "" } else { "s" }
        );
        if req.json {
            let payload = LocalLintPayload {
                schema_version: "pdd.local-lint.v1",
                ok: false,
                exit_code: 2,
                local_only: true,
                summary_line,
                counts: ProjectLintCounts::default(),
                metrics: metrics.then_some(LintMetrics { prompts: &[] }),
                problems,
                unmatched: Some(scope.unmatched().to_vec()),
                infos: Vec::new(),
                warnings: Vec::new(),
                findings: Vec::new(),
                notes: Vec::new(),
                diff: None,
                fixes_applied: None,
            };
            stdout_buf.push_str(&format!(
                "{}\n",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            ));
        } else {
            for p in &problems {
                stderr_buf.push_str(&format!("{p}\n"));
            }
        }
        return 2;
    }

    let mut applied_fixes: Vec<LintFixApplied> = Vec::new();
    let mut autofix_notes: Vec<String> = Vec::new();
    let wants_fix_pass = !no_fix && !is_ci && !contracts_only && (fix || auto_fix_default);
    if fix && !wants_fix_pass {
        if is_ci {
            autofix_notes.push("Note: --fix is ignored in CI (read-only mode).".to_string());
        } else if contracts_only {
            autofix_notes
                .push("Note: --fix is ignored with --contracts (read-only mode).".to_string());
        }
    }
    if wants_fix_pass {
        let lint_config = load_project_lint_config(&root);
        if lint_config.config_errors().is_empty() && lint_config.json_errors().is_empty() {
            if let Ok(workspace_policy) = load_workspace_policy(&root) {
                let sparse_card_filter =
                    SparseCardFilter::from_repo(&root, scope.sparse_exclusions());
                let is_sparse_checkout =
                    !scope.sparse_exclusions().is_empty() || !sparse_card_filter.is_empty();
                let scope_targets_pdd_dir = scope
                    .direct_files()
                    .iter()
                    .any(|p| p == ".pdd" || p.starts_with(".pdd/"));
                let scoped_set: HashSet<String> = scope.allowed_files().iter().cloned().collect();
                let scoped_slice_worker = is_scoped_slice_worker(
                    &root,
                    !scope.is_full_repo(),
                    sparse_card_filter.exclude_all,
                    scope_targets_pdd_dir,
                    &scoped_set,
                    is_ci,
                );
                // Plain local `pdd lint` stays strictly read-only in sparse checkouts and scoped slice workers;
                // explicit `--fix` still runs prompt-local fixes and non-excluded card sync (single-writer guarded).
                let should_apply = fix || (!is_sparse_checkout && !scoped_slice_worker);
                if should_apply {
                    let lint_policy = lint_config.effective_policy(None);
                    let include_fixtures = !scope.is_full_repo()
                        && scope.direct_files().iter().any(|path| is_fixture_dir(path));
                    let mut target_fix_paths: Vec<String> = if scope.is_full_repo() {
                        scope
                            .allowed_files()
                            .iter()
                            .filter(|p| p.ends_with(".prompt.md") && !is_fixture_dir(p))
                            .cloned()
                            .collect()
                    } else {
                        scope
                            .prompts()
                            .iter()
                            .filter(|p| include_fixtures || !is_fixture_dir(p))
                            .cloned()
                            .collect()
                    };
                    if fix {
                        let scenario_targets: BTreeSet<String> = if scope.is_full_repo() {
                            scope
                                .allowed_files()
                                .iter()
                                .filter(|p| is_candidate_scenario_json(p) && !is_fixture_dir(p))
                                .cloned()
                                .collect()
                        } else {
                            scope
                                .scenarios()
                                .iter()
                                .chain(
                                    scope
                                        .direct_files()
                                        .iter()
                                        .filter(|p| is_candidate_scenario_json(p)),
                                )
                                .filter(|p| include_fixtures || !is_fixture_dir(p))
                                .cloned()
                                .collect()
                        };
                        target_fix_paths.extend(scenario_targets);
                    }
                    let sync_prompt_cards = !scoped_slice_worker;
                    match apply_safe_lint_fixes(
                        &root,
                        &target_fix_paths,
                        scope.allowed_files(),
                        &lint_policy,
                        &workspace_policy,
                        sync_prompt_cards,
                        &sparse_card_filter,
                        fix,
                    ) {
                        Ok(fixes) => {
                            applied_fixes = fixes;
                            if !applied_fixes.is_empty() {
                                if let Ok(refreshed_files) = list_repo_files(&root, is_git_repo) {
                                    if is_diff_requested {
                                        let refreshed_dr = run_diff_spotlight_with_options(
                                            &root,
                                            resolved_diff_base,
                                            None,
                                            false,
                                        );
                                        if refreshed_dr.base_available() {
                                            diff_result = Some(refreshed_dr);
                                        }
                                    }
                                    scope = resolve_lint_scope(&LintScopeRequest {
                                        root: &root,
                                        cwd: req.cwd,
                                        files: &refreshed_files.files,
                                        words: req.words,
                                        diff_base_sha: diff_result
                                            .as_ref()
                                            .and_then(|d| d.base_sha()),
                                        touched_files: diff_result
                                            .as_ref()
                                            .map(|d| d.touched_files()),
                                        diff_entries: diff_result
                                            .as_ref()
                                            .map(|d| d.changed_entries()),
                                        extra_deleted_paths: diff_result
                                            .as_ref()
                                            .map(|d| d.deleted_paths()),
                                        workspace_policy: None,
                                    });
                                    scope.set_sparse_exclusions(refreshed_files.sparse_exclusions);
                                }
                            }
                        }
                        Err(msg) if fix => {
                            return write_lint_failure(
                                req.json,
                                metrics,
                                &format!("Local lint --fix failed. Reason: {msg}"),
                                stdout_buf,
                                stderr_buf,
                            );
                        }
                        Err(msg) => {
                            autofix_notes
                                .push(format!("Note: automatic lint fixes skipped ({msg})."));
                        }
                    }
                }
            }
        }
    }

    if is_diff_requested && !req.words.is_empty() {
        let scope_paths = scope.all_scoped_paths();
        diff_result = Some(run_diff_spotlight_with_options(
            &root,
            resolved_diff_base,
            Some(&scope_paths),
            false,
        ));
    }

    let effective_files: Vec<String> = if contracts_only {
        scope
            .effective_files()
            .iter()
            .filter(|p| {
                (p.starts_with("contracts/") && p.ends_with(".md"))
                    || matches!(
                        p.as_str(),
                        "product/map.md"
                            | "product/plan.md"
                            | "product/design.md"
                            | "product/architecture.md"
                    )
            })
            .cloned()
            .collect()
    } else {
        scope.effective_files().to_vec()
    };
    let all_repo_stories: Vec<String> = scope
        .allowed_files()
        .iter()
        .filter(|p| is_lintable_story_path(p) && !is_fixture_dir(p))
        .cloned()
        .collect();
    let project = lint_repo_project_with_options(
        ProjectLintRequest {
            root: &root,
            files: Some(&effective_files),
            prompt_paths: None,
            test_paths: None,
            scope: if contracts_only {
                None
            } else {
                Some(&mut scope)
            },
            config: None,
            workspace_policy: None,
            trust_base_ref: resolved_diff_base,
            enforce_base_trust: false,
        },
        req.include_svg && !contracts_only,
        is_ci,
        Some(&all_repo_stories),
    );

    let disabled = project.effective_disabled();
    let severities = project.effective_severities();
    let conflict_locs: HashSet<(String, usize)> = project
        .findings()
        .iter()
        .filter(|f| f.code() == "conflict-marker")
        .map(|f| (f.path().to_string(), f.line()))
        .collect();

    let mut diff_problems = Vec::new();
    let mut diff_warnings = Vec::new();
    let mut diff_infos = Vec::new();
    let mut diff_findings = Vec::new();
    if let Some(ref dr) = diff_result {
        for err in dr.errors() {
            let is_conflict = err.code() == "conflict-marker";
            if is_conflict && conflict_locs.contains(&(err.path().to_string(), err.line())) {
                continue;
            }
            if project.ignores_path(err.path()) || disabled.contains(err.code()) {
                continue;
            }
            let sev = severities
                .get(err.code())
                .map(String::as_str)
                .unwrap_or("error");
            if sev == "off" {
                continue;
            }
            let formatted = match sev {
                "warn" => err
                    .formatted()
                    .strip_prefix("Error:")
                    .map(|rest| format!("Warning:{rest}"))
                    .unwrap_or_else(|| err.formatted().to_string()),
                "info" => err
                    .formatted()
                    .strip_prefix("Error:")
                    .map(|rest| format!("Info:{rest}"))
                    .unwrap_or_else(|| err.formatted().to_string()),
                _ => err.formatted().to_string(),
            };
            diff_findings.push(LintFinding::new(
                err.path(),
                err.line(),
                err.code(),
                "diff gate",
                sev,
                &formatted,
                &formatted,
            ));
            if sev == "error" {
                diff_problems.push(formatted);
            } else if sev == "info" {
                diff_infos.push(formatted);
            } else {
                diff_warnings.push(formatted);
            }
        }
        for warn in dr.warnings() {
            if project.ignores_path(warn.path()) || disabled.contains(warn.code()) {
                continue;
            }
            let sev = severities
                .get(warn.code())
                .map(String::as_str)
                .unwrap_or("warn");
            if sev == "off" {
                continue;
            }
            let formatted = match sev {
                "error" => warn
                    .formatted()
                    .strip_prefix("Warning:")
                    .map(|rest| format!("Error:{rest}"))
                    .unwrap_or_else(|| warn.formatted().to_string()),
                "info" => warn
                    .formatted()
                    .strip_prefix("Warning:")
                    .map(|rest| format!("Info:{rest}"))
                    .unwrap_or_else(|| warn.formatted().to_string()),
                _ => warn.formatted().to_string(),
            };
            diff_findings.push(LintFinding::new(
                warn.path(),
                warn.line(),
                warn.code(),
                "diff gate",
                sev,
                &formatted,
                &formatted,
            ));
            if sev == "error" {
                diff_problems.push(formatted);
            } else if sev == "info" {
                diff_infos.push(formatted);
            } else {
                diff_warnings.push(formatted);
            }
        }
    }

    let mut problems: Vec<String> = project
        .errors()
        .iter()
        .filter(|e| !(contracts_only && e.contains("[requirement-link-broken]")))
        .cloned()
        .collect();
    problems.extend(diff_problems);

    let mut warnings = Vec::new();
    let mut seen_warn = HashSet::new();
    for w in project.warnings().iter().cloned().chain(diff_warnings) {
        if contracts_only
            && (w.contains("[product-prompt-inventory-drift]")
                || w.contains("[product-map-missing-core-stories]")
                || w.contains("[requirement-link-broken]"))
        {
            continue;
        }
        if seen_warn.insert(w.clone()) {
            warnings.push(w);
        }
    }

    let mut infos = Vec::new();
    let mut seen_info = HashSet::new();
    for (code, info) in project.info_entries() {
        if is_prompt_card_drift_code(code) {
            continue;
        }
        if seen_info.insert(info.clone()) {
            infos.push(info.clone());
        }
    }
    for info in diff_infos {
        if seen_info.insert(info.clone()) {
            infos.push(info);
        }
    }

    let mut findings: Vec<LintFinding> = project
        .findings()
        .iter()
        .cloned()
        .chain(diff_findings)
        .filter(|f| {
            !(contracts_only
                && matches!(
                    f.code(),
                    "product-prompt-inventory-drift"
                        | "product-map-missing-core-stories"
                        | "requirement-link-broken"
                ))
        })
        .collect();

    let mut notes = project.notes().to_vec();
    notes.extend(autofix_notes);
    let selected_scope = match scope.mode() {
        "diff" => "checked the selected diff and its dependencies",
        "targets" => "checked the requested targets and their dependencies",
        _ => "checked the selected worktree and its dependencies",
    };
    notes.extend(sparse_scope_note(
        scope.sparse_exclusions().len(),
        selected_scope,
    ));
    if let Some(note) = diff_result.as_ref().and_then(|d| d.note()) {
        notes.push(note.to_string());
    }

    if !is_git_repo {
        notes.push("Note: no Git file list; linted the files found on disk.".to_string());
    }
    let single_scenario_target = !is_diff_requested
        && matches!(req.words, [word] if word.ends_with(".json"))
        && scope.direct_files().len() == 1;
    if !contracts_only {
        if let Err(error) = apply_runtime_findings(
            &root,
            &effective_files,
            &scope,
            &project,
            single_scenario_target,
            &mut problems,
            &mut warnings,
            &mut infos,
            &mut findings,
        ) {
            return write_lint_failure(
                req.json,
                metrics,
                &format!("Local lint failed. Reason: {}", error.message()),
                stdout_buf,
                stderr_buf,
            );
        }
    }

    let distinct_card_info: BTreeSet<String> = findings
        .iter()
        .filter(|f| f.severity() == "info" && is_prompt_card_drift_code(f.code()))
        .map(|f| {
            extract_prompt_card_path(f.message())
                .map(|p| p.replace('\\', "/"))
                .unwrap_or_else(|| format!("{}::{}", f.path(), f.code()))
        })
        .collect();
    let card_info_count = distinct_card_info.len();
    if card_info_count > 0 {
        let card_line = format_prompt_card_info_summary(card_info_count);
        if seen_info.insert(card_line.clone()) {
            infos.push(card_line);
        }
    }

    let counted_warnings = findings
        .iter()
        .filter(|f| f.severity() == "warn" && f.code() != "legacy-criteria")
        .count();
    let exit_code = lint_exit_status(problems.len(), counted_warnings, max_warnings);
    if let Some(limit) = max_warnings.filter(|&limit| counted_warnings > limit) {
        notes.push(format!("Offline warning limit exceeded ({limit} allowed)."));
    }
    let counts = project.counts();
    let summary_line = format_offline_summary_with_info(
        exit_code == 0,
        counts,
        problems.len(),
        warnings.len(),
        infos.len(),
    );

    if req.json {
        let payload = LocalLintPayload {
            schema_version: "pdd.local-lint.v1",
            ok: exit_code == 0,
            exit_code,
            local_only: true,
            summary_line,
            counts,
            metrics: metrics.then_some(LintMetrics {
                prompts: &project.prompt_metrics,
            }),
            problems,
            unmatched: None,
            infos,
            warnings,
            findings,
            notes,
            diff: diff_result.as_ref(),
            fixes_applied: ((fix && wants_fix_pass) || !applied_fixes.is_empty())
                .then_some(applied_fixes),
        };
        stdout_buf.push_str(&format!(
            "{}\n",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        ));
        return exit_code;
    }

    for item in &applied_fixes {
        stdout_buf.push_str(&format!(
            "Fixed: {} [{}] {}\n",
            item.path, item.code, item.description
        ));
    }
    for n in &notes {
        stdout_buf.push_str(&format!("{n}\n"));
    }
    for info in &infos {
        stdout_buf.push_str(&format!("{info}\n"));
    }
    for w in &warnings {
        stdout_buf.push_str(&format!("{w}\n"));
    }
    for e in &problems {
        stderr_buf.push_str(&format!("{e}\n"));
    }
    stdout_buf.push_str(&format!("{summary_line}\n"));
    exit_code
}

struct RuntimeCause<'a> {
    path: String,
    line: usize,
    severity: String,
    message: String,
    hint: Option<String>,
    tests: BTreeSet<&'a str>,
}

fn edit_distance(a: &str, b: &str) -> usize {
    let ac: Vec<char> = a.chars().collect();
    let bc: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=bc.len()).collect();
    let mut curr = vec![0usize; bc.len() + 1];
    for (i, ca) in ac.iter().enumerate() {
        curr[0] = i + 1;
        for (j, cb) in bc.iter().enumerate() {
            let cost = usize::from(ca != cb);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[bc.len()]
}

fn prompt_stem_lower(path: &str) -> String {
    let lower = path.to_ascii_lowercase();
    let base = lower.rsplit('/').next().unwrap_or(&lower);
    base.strip_suffix(".prompt.md")
        .or_else(|| base.strip_suffix(".md"))
        .unwrap_or(base)
        .to_string()
}

fn nearest_visible_prompt(missing: &str, visible: &HashSet<String>) -> Option<String> {
    let missing_lower = missing.to_ascii_lowercase();
    let missing_stem = prompt_stem_lower(missing);
    if missing_stem.is_empty() {
        return None;
    }
    let mut best: Option<(usize, String)> = None;
    for cand in visible {
        if !cand.ends_with(".prompt.md") {
            continue;
        }
        let cand_lower = cand.to_ascii_lowercase();
        let cand_stem = prompt_stem_lower(cand);
        let d_stem = edit_distance(&missing_stem, &cand_stem);
        let d_full = edit_distance(
            missing_lower
                .strip_suffix(".prompt.md")
                .or_else(|| missing_lower.strip_suffix(".md"))
                .unwrap_or(&missing_lower),
            cand_lower.strip_suffix(".prompt.md").unwrap_or(&cand_lower),
        );
        let score = d_stem.min(d_full);
        let max_allowed = (missing_stem.len().max(cand_stem.len()) / 2).clamp(1, 4);
        if score <= max_allowed {
            match &best {
                Some((best_score, best_path))
                    if *best_score < score || (*best_score == score && best_path <= cand) => {}
                _ => best = Some((score, cand.clone())),
            }
        }
    }
    best.map(|(_, p)| p)
}

fn runtime_findings(
    root: &Path,
    files: &[String],
    scope: &LintScope,
    project: &ProjectLintResult,
    single_scenario_target: bool,
) -> Result<Vec<LintFinding>, WorkspaceError> {
    let include_fixtures = scope.direct_files().iter().any(|path| is_fixture_dir(path));
    let found = discover_project_for_lint(root, files, !include_fixtures)?;
    let offline_errors: HashSet<_> = project
        .findings()
        .iter()
        .filter(|finding| finding.severity() == "error")
        .map(LintFinding::path)
        .collect();
    let invalid_utf8: HashSet<_> = project
        .findings()
        .iter()
        .filter(|finding| finding.code() == "file-not-utf8")
        .map(LintFinding::path)
        .collect();
    let mut cache = PreflightCache::default();
    let mut causes = BTreeMap::new();
    let orphans = found.lint_orphan_tests();
    let selected: Vec<_> = found
        .tests()
        .iter()
        .chain(&orphans)
        .filter(|test| {
            (!is_fixture_dir(test.path()) || scope.direct_files().contains(test.path()))
                && if single_scenario_target {
                    scope.direct_files().contains(test.path())
                } else {
                    scope.is_full_repo()
                        || scope.scenarios().contains(test.path())
                        || test
                            .story_path()
                            .is_some_and(|path| scope.stories().contains(path))
                }
        })
        .collect();
    let story_plan = plan_for_lint(
        &found,
        &selected,
        PlanOptions {
            explicit_file: single_scenario_target,
            include_documents: true,
        },
    );
    let mut scenario_findings = Vec::new();
    for (source, target) in sparse_story_dependencies(&found, scope.sparse_exclusions(), |path| {
        (!is_fixture_dir(path) || scope.direct_files().contains(path))
            && !project.ignores_path(path)
            && (scope.is_full_repo()
                || scope.stories().contains(path)
                || scope.scenarios().contains(path))
    }) {
        let code = "sparse-checkout-dependency";
        let Some(severity) = finding_severity(project, code, "error") else {
            continue;
        };
        let message = format!("Required path \"{target}\" is absent from the sparse checkout.");
        let spec = DiagnosticSpec {
            category: "dependency",
            file_path: &source,
            line: 1,
            code,
            detail: &message,
            fix: Some(SPARSE_PATH_GUIDANCE),
            rerun: None,
        };
        scenario_findings.push(LintFinding::new(
            &source,
            1,
            code,
            spec.category,
            severity,
            &message,
            format_diagnostic_line(&spec, severity),
        ));
    }
    for file in story_plan.files.values().filter(|file| file.selected) {
        let test = file.test;
        let checked = &file.inspection;
        let raw = collect_planned_scenario_findings(file, found.visible_set(), |path| {
            found
                .workspace()
                .allows(path)
                .then(|| read_safe_utf8(root, path, DEFAULT_MAX_FILE_BYTES))
                .flatten()
        });
        for finding in &raw {
            if !project.ignores_path(finding.file_path()) {
                if let Some(severity) =
                    finding_severity(project, finding.code(), finding.default_severity())
                {
                    let spec = DiagnosticSpec {
                        category: finding.category(),
                        file_path: finding.file_path(),
                        line: finding.line(),
                        code: finding.code(),
                        detail: finding.detail(),
                        fix: finding.fix(),
                        rerun: finding.rerun(),
                    };
                    scenario_findings.push(LintFinding::new(
                        spec.file_path,
                        spec.line,
                        spec.code,
                        spec.category,
                        severity,
                        spec.detail,
                        format_diagnostic_line(&spec, severity),
                    ));
                }
            }
        }
        let scenario_line_map = file
            .authored
            .as_deref()
            .or(file.compiled.as_deref())
            .map(crate::rules::scenario_compile_lint::JsonLineMap::from_source);
        if !checked
            .refusals()
            .iter()
            .any(|r| r.code() == "invalid-simulation-binding")
            && !project.ignores_path(test.path())
        {
            if let Some(doc) = file
                .compiled
                .as_deref()
                .and_then(|raw| serde_json::from_str::<serde_json::Value>(raw).ok())
            {
                for warn_prob in
                    pdd_core::discovery::preflight::ports::unbound_multi_port_calls_problems(
                        root,
                        found.visible_set(),
                        found.workspace(),
                        &mut cache,
                        test.path(),
                        &doc,
                    )
                {
                    if let Some(severity) = finding_severity(project, warn_prob.code(), "warn") {
                        let line = scenario_line_map
                            .as_ref()
                            .map_or(1, |m| m.line_for_section(warn_prob.section(), None));
                        let spec = DiagnosticSpec {
                            category: "simulation",
                            file_path: test.path(),
                            line,
                            code: warn_prob.code(),
                            detail: warn_prob.message(),
                            fix: warn_prob.hint(),
                            rerun: None,
                        };
                        scenario_findings.push(LintFinding::new(
                            spec.file_path,
                            spec.line,
                            spec.code,
                            spec.category,
                            severity,
                            spec.detail,
                            format_diagnostic_line(&spec, severity),
                        ));
                    }
                }
            }
        }
        for refusal in checked.refusals() {
            let code = refusal.code();
            if raw.iter().any(|finding| finding.code() == code) {
                continue;
            }
            let message = refusal.message();
            let Some(severity) = runtime_severity(project, code) else {
                continue;
            };
            // Preflight can attach the scenario to a refusal about a prompt.
            let path = message
                .split(|c: char| c.is_whitespace() || "(),;:".contains(c))
                .find(|path| found.visible_set().contains(*path))
                .unwrap_or(test.path());
            if project.ignores_path(path) || (path == test.path() && offline_errors.contains(path))
            {
                continue;
            }
            let missing_prompt = if code == "entry-missing" {
                let first_tok = message
                    .split_whitespace()
                    .next()
                    .map(|t| t.trim_matches(|c: char| matches!(c, '"' | '\'' | '`' | ',' | ';')))
                    .filter(|t| !t.is_empty());
                Some(first_tok.unwrap_or_else(|| refusal.path()))
            } else {
                None
            };
            let line = if path == test.path() {
                scenario_line_map.as_ref().map_or(1, |m| {
                    if let Some(mp) = missing_prompt {
                        use crate::rules::scenario_compile_lint::JsonPathSeg;
                        // For step-level entry-missing, check step[i].entry_path first; if the step
                        // inherited the top-level entry_path, point to top-level entry_path/entry_paths.
                        if let Some(sidx) = m.step_index_for_section(refusal.section()) {
                            let step_ep = [
                                JsonPathSeg::Key("steps".to_string()),
                                JsonPathSeg::Index(sidx),
                                JsonPathSeg::Key("entry_path".to_string()),
                            ];
                            if let Some(l) = m.line_for_path(&step_ep) {
                                return l;
                            }
                            let top_ep = [JsonPathSeg::Key("entry_path".to_string())];
                            if m.has_path(&top_ep) {
                                return m.line_for_section("entry_path", Some(mp));
                            }
                            let top_eps = [JsonPathSeg::Key("entry_paths".to_string())];
                            if m.has_path(&top_eps) {
                                return m.line_for_section("entry_paths", Some(mp));
                            }
                        }
                        let l = m.line_for_section(refusal.section(), Some(mp));
                        if l > 1 {
                            l
                        } else {
                            m.line_for_section("entry_path", Some(mp))
                        }
                    } else {
                        m.line_for_section(refusal.section(), None)
                    }
                })
            } else {
                1
            };
            let mut hint = refusal.hint().map(str::to_owned);
            if let Some(mp) = missing_prompt {
                let nearest = nearest_visible_prompt(mp, found.visible_set());
                if !mp.ends_with(".prompt.md") {
                    let prompt_candidate = mp
                        .strip_suffix(".md")
                        .map(|stem| format!("{stem}.prompt.md"));
                    let exact_candidate = prompt_candidate
                        .as_deref()
                        .filter(|cand| found.visible_set().contains(*cand));
                    if let Some(exact) = exact_candidate {
                        hint = Some(format!(
                            "Update `entry_path` from \"{mp}\" to \"{exact}\" (entry paths must be Git-visible *.prompt.md files)."
                        ));
                    } else if let Some(ref near) = nearest {
                        hint = Some(format!(
                            "Update `entry_path` from \"{mp}\" to an existing Git-visible *.prompt.md file (nearest match: \"{near}\")."
                        ));
                    } else {
                        hint = Some(format!(
                            "Update `entry_path` from \"{mp}\" to an existing Git-visible *.prompt.md file."
                        ));
                    }
                } else if let Some(near) = nearest {
                    hint = Some(format!(
                        "Create \"{mp}\" or update `entry_path` to an existing Git-visible *.prompt.md file (nearest match: \"{near}\")."
                    ));
                } else if hint.is_none() {
                    hint = Some(format!(
                        "Create \"{mp}\" or update `entry_path` to an existing Git-visible *.prompt.md file."
                    ));
                }
            }
            let key = (code.to_owned(), path.to_owned(), message.to_owned());
            let finding = causes.entry(key).or_insert_with(|| RuntimeCause {
                path: path.to_owned(),
                line,
                severity: severity.to_owned(),
                message: message.to_owned(),
                hint,
                tests: BTreeSet::new(),
            });
            finding.tests.insert(test.path());
        }
    }
    for path in files.iter().filter(|path| {
        path.ends_with(".prompt.md")
            && found.visible_set().contains(*path)
            && !invalid_utf8.contains(path.as_str())
            && !project.ignores_path(path)
            && if scope.is_full_repo() {
                !is_fixture_dir(path)
            } else {
                scope.prompts().contains(*path)
            }
    }) {
        for refusal in standalone_prompt_problems(
            root,
            found.visible_set(),
            found.workspace(),
            path,
            &mut cache,
        ) {
            let code = refusal.code();
            let message = refusal.message();
            let Some(severity) = runtime_severity(project, code) else {
                continue;
            };
            let key = (code.to_owned(), path.clone(), message.to_owned());
            causes.entry(key).or_insert_with(|| RuntimeCause {
                path: path.clone(),
                line: 1,
                severity: severity.to_owned(),
                message: message.to_owned(),
                hint: refusal.hint().map(str::to_owned),
                tests: BTreeSet::new(),
            });
        }
    }
    let mut findings: Vec<_> = causes
        .into_iter()
        .map(|((code, _, _), cause)| {
            let mut message = cause.message;
            if cause.tests.len() > 1 {
                message.push_str(&format!(
                    " This finding applies to {} tests.",
                    cause.tests.len()
                ));
            } else if let Some(test) = cause.tests.first().filter(|test| !message.contains(**test))
            {
                message.push_str(&format!(" This finding applies to {test}."));
            }
            let spec = DiagnosticSpec {
                category: "runtime preflight",
                file_path: &cause.path,
                line: cause.line,
                code: &code,
                detail: &message,
                fix: cause.hint.as_deref(),
                rerun: None,
            };
            LintFinding::new(
                &cause.path,
                cause.line,
                &code,
                spec.category,
                &cause.severity,
                &message,
                format_diagnostic_line(&spec, &cause.severity),
            )
        })
        .collect();
    findings.extend(scenario_findings);
    if let Some(severity) = finding_severity(project, "legacy-criteria", "warn") {
        if let Some(file) = story_plan.files.values().find(|file| {
            file.selected
                && file.legacy()
                && file.inspection.refusals().is_empty()
                && !project.ignores_path(file.test.path())
                && !findings.iter().any(|finding| {
                    finding.path() == file.test.path() && finding.severity() == "error"
                })
        }) {
            let label = match severity {
                "error" => "Error",
                "info" => "Info",
                _ => "Warning",
            };
            findings.push(LintFinding::new(
                file.test.path(),
                1,
                "legacy-criteria",
                "Story coverage",
                severity,
                NAMED_CRITERIA_WARNING,
                format!("{label}: {NAMED_CRITERIA_WARNING}"),
            ));
        }
    }
    for (story, planned) in &story_plan.stories {
        if project.ignores_path(story) {
            continue;
        }
        let supplemental = planned
            .coverage
            .as_ref()
            .and_then(|coverage| coverage.supplemental_problem(story));
        for problem in supplemental
            .into_iter()
            .chain(story_plan.coverage_problem(story))
        {
            let code = problem.code();
            let Some(severity) = runtime_severity(project, code) else {
                continue;
            };
            let spec = DiagnosticSpec {
                category: "Story coverage",
                file_path: story,
                line: 1,
                code,
                detail: problem.message(),
                fix: problem.hint(),
                rerun: None,
            };
            findings.push(LintFinding::new(
                story,
                1,
                code,
                spec.category,
                severity,
                problem.message(),
                format_diagnostic_line(&spec, severity),
            ));
        }
    }
    if let Some(base_sha) = scope
        .diff_base_sha()
        .filter(|sha| !sha.is_empty() && *sha != GIT_EMPTY_TREE_SHA)
    {
        findings.extend(collect_diff_negative_probe_findings(
            root, base_sha, scope, &found, project,
        ));
    }
    Ok(findings)
}

fn collect_diff_negative_probe_findings(
    root: &Path,
    base_sha: &str,
    scope: &LintScope,
    found: &DiscoveredProject,
    project: &ProjectLintResult,
) -> Vec<LintFinding> {
    let Some(severity) = finding_severity(project, DROPPED_NEGATIVE_PROBES_CODE, "error") else {
        return Vec::new();
    };
    let tree_res = git_exec(
        root,
        &["ls-tree", "-r", "--name-only", "-z", base_sha, "--"],
    );
    if !tree_res.ok() {
        return Vec::new();
    }
    let base_files: Vec<String> = split_null_tokens(&tree_res.stdout_utf8())
        .into_iter()
        .filter(|p| !p.is_empty())
        .collect();
    let base_stories: Vec<String> = base_files
        .iter()
        .filter(|p| is_lintable_story_path(p) && !is_fixture_dir(p))
        .cloned()
        .collect();
    let base_story_set: HashSet<&str> = base_stories.iter().map(String::as_str).collect();
    let base_matched = match_tests_for_lint(&base_stories, &base_files);

    let mut base_by_story: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for test in base_matched.tests() {
        if let Some(sp) = test.story_path() {
            base_by_story
                .entry(sp.to_string())
                .or_default()
                .push(test.path().to_string());
        }
    }

    let mut head_by_story: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for test in found.tests() {
        if let Some(sp) = test.story_path() {
            head_by_story
                .entry(sp.to_string())
                .or_default()
                .push(test.path().to_string());
        }
    }

    let head_stories: HashSet<&str> = found.stories().iter().map(|s| s.path()).collect();
    let mut candidate_stories: BTreeSet<String> = BTreeSet::new();
    for &story_path in &head_stories {
        if !base_story_set.contains(story_path) || project.ignores_path(story_path) {
            continue;
        }
        let base_scens = base_by_story.get(story_path);
        if base_scens.is_none_or(Vec::is_empty) {
            continue;
        }
        let in_scope = scope.is_full_repo()
            || scope.stories().contains(story_path)
            || scope.direct_files().contains(story_path)
            || head_by_story.get(story_path).is_some_and(|paths| {
                paths
                    .iter()
                    .any(|p| scope.scenarios().contains(p) || scope.direct_files().contains(p))
            })
            || base_scens.is_some_and(|paths| {
                paths.iter().any(|p| {
                    scope.scenarios().contains(p)
                        || scope.direct_files().contains(p)
                        || scope.deleted_or_renamed_old_paths().contains(p)
                })
            });
        if in_scope {
            candidate_stories.insert(story_path.to_string());
        }
    }

    let mut out = Vec::new();
    for story_path in candidate_stories {
        let Ok(base_story_text) = git_show(root, &format!("{base_sha}:{story_path}")) else {
            continue;
        };
        let Some(head_story_text) = read_safe_utf8(root, &story_path, DEFAULT_MAX_FILE_BYTES)
        else {
            continue;
        };
        let base_index = StoryCriteriaIndex::from_story(&story_path, &base_story_text);
        let head_index = StoryCriteriaIndex::from_story(&story_path, &head_story_text);
        let surviving = head_index.surviving_from(&base_index);
        if surviving.is_empty() {
            continue;
        }

        let mut base_docs = Vec::new();
        for scen_path in base_by_story.get(&story_path).into_iter().flatten() {
            if let Ok(raw) = git_show(root, &format!("{base_sha}:{scen_path}")) {
                if let Ok(val) = serde_json::from_str::<serde_json::Value>(&raw) {
                    base_docs.push(val);
                }
            }
        }
        if base_docs.is_empty() {
            continue;
        }

        let mut head_docs = Vec::new();
        for scen_path in head_by_story.get(&story_path).into_iter().flatten() {
            if let Some(raw) = read_safe_utf8(root, scen_path, DEFAULT_MAX_FILE_BYTES) {
                if let Ok(val) = serde_json::from_str::<serde_json::Value>(&raw) {
                    head_docs.push(val);
                }
            }
        }

        for finding in check_negative_probe_retention_indexed(
            &story_path,
            &base_docs,
            &head_docs,
            &surviving,
            Some(&base_index),
            Some(&head_index),
        ) {
            if severity == "error" {
                out.push(finding);
            } else {
                let label = if severity == "info" {
                    "Info"
                } else {
                    "Warning"
                };
                let formatted = if let Some(rest) = finding.formatted().strip_prefix("Error:") {
                    format!("{label}:{rest}")
                } else {
                    finding.formatted().to_string()
                };
                out.push(LintFinding::new(
                    finding.path(),
                    finding.line(),
                    finding.code(),
                    finding.category(),
                    severity,
                    finding.message(),
                    formatted,
                ));
            }
        }
    }
    out
}

fn runtime_severity<'a>(project: &'a ProjectLintResult, code: &str) -> Option<&'a str> {
    finding_severity(project, code, "error")
}

fn finding_severity<'a>(
    project: &'a ProjectLintResult,
    code: &str,
    default: &'a str,
) -> Option<&'a str> {
    let severity = project
        .effective_severities()
        .get(code)
        .map_or(default, String::as_str);
    (severity != "off" && !project.effective_disabled().contains(code)).then_some(severity)
}

/// Result of running the unified offline lint gate (structural rules + Story coverage +
/// runtime preflight), shared identically by `pdd lint`, `pdd lint --ai` Tier 0, and `pdd prove`.
#[derive(Debug, Clone)]
pub struct OfflineLintGateResult {
    pub ok: bool,
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
    pub infos: Vec<String>,
    pub findings: Vec<LintFinding>,
    pub untrusted_config_overrides: Vec<String>,
    pub ignore_paths: Vec<pdd_infra::glob_regex::GlobMatcher>,
}

/// Execute the full offline lint gate (`lint_repo_project_with_svg` + `runtime_findings`
/// including Story coverage `unchecked-criteria` and runtime preflight refusals).
pub fn run_offline_lint_gate(
    root: &Path,
    scope: &mut LintScope,
    trust_base_ref: Option<&str>,
    enforce_base_trust: bool,
    include_svg: bool,
    single_scenario_target: bool,
) -> Result<OfflineLintGateResult, WorkspaceError> {
    let effective_files = scope.effective_files().to_vec();
    let project = lint_repo_project_with_svg(
        ProjectLintRequest {
            root,
            files: Some(&effective_files),
            prompt_paths: None,
            test_paths: None,
            scope: Some(scope),
            config: None,
            workspace_policy: None,
            trust_base_ref,
            enforce_base_trust,
        },
        include_svg,
    );

    let mut errors = project.errors().to_vec();
    let mut warnings = project.warnings().to_vec();
    let mut infos: Vec<String> = project
        .info_entries()
        .iter()
        .filter(|(code, _)| !is_prompt_card_drift_code(code))
        .map(|(_, formatted)| formatted.clone())
        .collect();
    let mut findings = project.findings().to_vec();
    let untrusted_config_overrides = project.untrusted_config_overrides().to_vec();
    let ignore_paths = project.effective_ignore_matchers();

    apply_runtime_findings(
        root,
        &effective_files,
        scope,
        &project,
        single_scenario_target,
        &mut errors,
        &mut warnings,
        &mut infos,
        &mut findings,
    )?;

    // Preserve CLI pin diagnostics in the prove receipt.
    let pin = pdd_infra::cli_version::check_repo_cli_version(
        root,
        pdd_infra::cli_version::current_cli_version(),
    );
    let pin_code = if pin.is_drift() {
        Some("cli-version-drift")
    } else if pin.is_invalid() {
        Some("invalid-cli-version-constraint")
    } else {
        None
    };
    if let Some((code, message)) = pin_code.zip(pin.message.as_deref()) {
        let severity = project
            .effective_severities()
            .get(code)
            .map_or("warn", String::as_str);
        if severity != "off" && !project.effective_disabled().contains(code) {
            let spec = DiagnosticSpec {
                category: "cli version",
                file_path: "pdd.json",
                line: 1,
                code,
                detail: message,
                fix: pin.remediation.as_deref(),
                rerun: None,
            };
            let formatted = format_diagnostic_line(&spec, severity);
            findings.push(LintFinding::new(
                "pdd.json",
                1,
                code,
                spec.category,
                severity,
                message,
                &formatted,
            ));
            if severity == "error" {
                errors.push(formatted);
            } else if severity == "info" {
                infos.push(formatted);
            } else {
                warnings.push(formatted);
            }
        }
    }

    let distinct_card_info: BTreeSet<String> = findings
        .iter()
        .filter(|f| f.severity() == "info" && is_prompt_card_drift_code(f.code()))
        .map(|f| {
            extract_prompt_card_path(f.message())
                .map(|p| p.replace('\\', "/"))
                .unwrap_or_else(|| format!("{}::{}", f.path(), f.code()))
        })
        .collect();
    if !distinct_card_info.is_empty() {
        let summary = format_prompt_card_info_summary(distinct_card_info.len());
        if !infos.contains(&summary) {
            infos.push(summary);
        }
    }

    Ok(OfflineLintGateResult {
        ok: errors.is_empty(),
        errors,
        warnings,
        infos,
        findings,
        untrusted_config_overrides,
        ignore_paths,
    })
}

#[allow(clippy::too_many_arguments)]
fn apply_runtime_findings(
    root: &Path,
    effective_files: &[String],
    scope: &LintScope,
    project: &ProjectLintResult,
    single_scenario_target: bool,
    errors: &mut Vec<String>,
    warnings: &mut Vec<String>,
    infos: &mut Vec<String>,
    findings: &mut Vec<LintFinding>,
) -> Result<(), WorkspaceError> {
    let runtime = runtime_findings(
        root,
        effective_files,
        scope,
        project,
        single_scenario_target,
    )?;
    for finding in runtime {
        if finding.severity() == "error" {
            errors.push(finding.formatted().to_string());
        } else if finding.severity() == "info" {
            infos.push(finding.formatted().to_string());
        } else {
            warnings.push(finding.formatted().to_string());
        }
        findings.push(finding);
    }
    Ok(())
}

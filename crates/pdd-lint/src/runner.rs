use crate::rules::diff_spotlight::{run_diff_spotlight_with_options, DiffSpotlightResult};
use crate::rules::scope::{resolve_lint_scope, LintScopeRequest};
use crate::rules::{
    lint_repo_project_with_svg, LintFinding, ProjectLintCounts, ProjectLintRequest,
};
use pdd_infra::git::{git_files, git_root, walk_workspace_files};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use std::collections::HashSet;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct LocalLintRequest<'a> {
    pub cwd: &'a Path,
    pub words: &'a [String],
    pub json: bool,
    pub diff: Option<Option<&'a str>>,
    pub base_ref: Option<&'a str>,
    pub run_commands: bool,
    pub trust_working_tree: bool,
    pub include_svg: bool,
    pub include_upstream: bool,
}

impl<'a> LocalLintRequest<'a> {
    pub fn new(cwd: &'a Path, words: &'a [String]) -> Self {
        Self {
            cwd,
            words,
            json: false,
            diff: None,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            include_upstream: false,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
struct LocalLintPayload<'a> {
    schema_version: &'static str,
    ok: bool,
    exit_code: i32,
    local_only: bool,
    summary_line: String,
    counts: ProjectLintCounts,
    problems: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unmatched: Option<Vec<String>>,
    warnings: Vec<String>,
    findings: Vec<LintFinding>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    notes: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    diff: Option<&'a DiffSpotlightResult>,
}

fn plural(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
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

pub fn run_local_lint(req: &LocalLintRequest<'_>) -> i32 {
    run_local_lint_with_no_git(req, false)
}

pub fn run_local_lint_with_no_git(req: &LocalLintRequest<'_>, no_git: bool) -> i32 {
    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered_with_no_git(req, false, false, no_git, &mut out, &mut err);
    if !err.is_empty() {
        write_stderr_safe(&err);
    }
    if !out.is_empty() {
        let _ = write_stdout_epipe_safe(&out);
    }
    code
}

pub fn run_local_lint_with_mode(req: &LocalLintRequest<'_>, _explicit_local: bool) -> i32 {
    run_local_lint_with_no_git(req, false)
}

pub fn run_local_lint_buffered(
    req: &LocalLintRequest<'_>,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_local_lint_buffered_with_no_git(req, false, false, false, stdout_buf, stderr_buf)
}

pub fn run_local_lint_buffered_with_mode(
    req: &LocalLintRequest<'_>,
    include_upstream: bool,
    explicit_local: bool,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_local_lint_buffered_with_no_git(
        req,
        include_upstream,
        explicit_local,
        false,
        stdout_buf,
        stderr_buf,
    )
}

pub fn run_local_lint_buffered_with_no_git(
    req: &LocalLintRequest<'_>,
    _include_upstream: bool,
    _explicit_local: bool,
    no_git: bool,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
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
                problems: vec![msg.to_string()],
                unmatched: None,
                warnings: Vec::new(),
                findings: Vec::new(),
                notes: Vec::new(),
                diff: None,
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
    let listed_files = if no_git || !is_git_repo {
        walk_workspace_files(&root)
    } else {
        git_files(&root).or_else(|err| {
            if git_root(&root).is_none() {
                walk_workspace_files(&root)
            } else {
                Err(err)
            }
        })
    };
    let Ok(repo_files) = listed_files else {
        let msg = "Local lint failed to list repository files: git ls-files failed. Run inside a Git repository.";
        if req.json {
            let payload = LocalLintPayload {
                schema_version: "pdd.local-lint.v1",
                ok: false,
                exit_code: 2,
                local_only: true,
                summary_line: msg.to_string(),
                counts: ProjectLintCounts::default(),
                problems: vec![msg.to_string()],
                unmatched: None,
                warnings: Vec::new(),
                findings: Vec::new(),
                notes: Vec::new(),
                diff: None,
            };
            stdout_buf.push_str(&format!(
                "{}\n",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            ));
        } else {
            stderr_buf.push_str(&format!("{msg}\n"));
        }
        return 2;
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
                        problems: vec![msg],
                        unmatched: None,
                        warnings: Vec::new(),
                        findings: Vec::new(),
                        notes: Vec::new(),
                        diff: None,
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
                    problems,
                    unmatched: None,
                    warnings: Vec::new(),
                    findings: Vec::new(),
                    notes: Vec::new(),
                    diff: Some(&dr),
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
        files: &repo_files,
        words: req.words,
        touched_files: diff_result.as_ref().map(|d| d.touched_files()),
        diff_entries: diff_result.as_ref().map(|d| d.changed_entries()),
        extra_deleted_paths: diff_result.as_ref().map(|d| d.deleted_paths()),
        workspace_policy: None,
    });

    if !scope.unmatched().is_empty() {
        let problems: Vec<String> = scope
            .unmatched()
            .iter()
            .map(|w| {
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
                problems,
                unmatched: Some(scope.unmatched().to_vec()),
                warnings: Vec::new(),
                findings: Vec::new(),
                notes: Vec::new(),
                diff: None,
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

    if is_diff_requested && !req.words.is_empty() {
        let scope_paths = scope.all_scoped_paths();
        diff_result = Some(run_diff_spotlight_with_options(
            &root,
            resolved_diff_base,
            Some(&scope_paths),
            false,
        ));
    }

    let effective_files = scope.effective_files().to_vec();
    let project = lint_repo_project_with_svg(
        ProjectLintRequest {
            root: &root,
            files: Some(&effective_files),
            prompt_paths: None,
            test_paths: None,
            scope: Some(&mut scope),
            config: None,
            workspace_policy: None,
            trust_base_ref: resolved_diff_base,
            enforce_base_trust: false,
            require_full_story_criteria: false,
        },
        req.include_svg,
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
    let mut diff_findings = Vec::new();
    if let Some(ref dr) = diff_result {
        for err in dr.errors() {
            let is_conflict = err.code() == "diff-conflict-marker";
            if is_conflict && conflict_locs.contains(&(err.path().to_string(), err.line())) {
                continue;
            }
            if disabled.contains(err.code())
                || (is_conflict && disabled.contains("conflict-marker"))
            {
                continue;
            }
            let sev = severities
                .get(err.code())
                .or_else(|| {
                    if is_conflict {
                        severities.get("conflict-marker")
                    } else {
                        None
                    }
                })
                .map(String::as_str)
                .unwrap_or("error");
            if sev == "off" {
                continue;
            }
            let formatted = if sev == "warn" {
                if let Some(rest) = err.formatted().strip_prefix("Error:") {
                    format!("Warning:{rest}")
                } else {
                    err.formatted().to_string()
                }
            } else {
                err.formatted().to_string()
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
            } else {
                diff_warnings.push(formatted);
            }
        }
    }

    let mut problems = project.errors().to_vec();
    problems.extend(diff_problems);

    let mut warnings = Vec::new();
    let mut seen_warn = HashSet::new();
    for w in project.warnings().iter().cloned().chain(diff_warnings) {
        if seen_warn.insert(w.clone()) {
            warnings.push(w);
        }
    }

    let mut findings = project.findings().to_vec();
    findings.extend(diff_findings);

    let mut notes = project.notes().to_vec();
    if let Some(note) = diff_result.as_ref().and_then(|d| d.note()) {
        notes.push(note.to_string());
    }

    let exit_code = if problems.is_empty() { 0 } else { 1 };
    let counts = project.counts();
    let summary_line =
        format_offline_summary(exit_code == 0, counts, problems.len(), warnings.len());

    if req.json {
        let payload = LocalLintPayload {
            schema_version: "pdd.local-lint.v1",
            ok: exit_code == 0,
            exit_code,
            local_only: true,
            summary_line,
            counts,
            problems,
            unmatched: None,
            warnings,
            findings,
            notes,
            diff: diff_result.as_ref(),
        };
        stdout_buf.push_str(&format!(
            "{}\n",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        ));
        return exit_code;
    }

    for n in &notes {
        stdout_buf.push_str(&format!("{n}\n"));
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

use crate::rules::diff_spotlight::{run_diff_spotlight_with_options, DiffSpotlightResult};
use crate::rules::scope::{is_fixture_dir, resolve_lint_scope, LintScope, LintScopeRequest};
use crate::rules::{
    lint_repo_project_with_svg, LintFinding, ProjectLintCounts, ProjectLintRequest,
    ProjectLintResult, PromptMetrics,
};
use pdd_core::discovery::discover_project_with_files;
use pdd_core::discovery::preflight::StoryCoverage;
use pdd_core::workspace::WorkspaceError;
use pdd_infra::git::{git_files, git_root, walk_workspace_files};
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
    #[serde(skip_serializing_if = "Option::is_none")]
    metrics: Option<LintMetrics<'a>>,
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

#[derive(Debug, Clone, Serialize)]
struct LintMetrics<'a> {
    prompts: &'a [PromptMetrics],
}

fn is_legacy_prompt_path(path: &str) -> bool {
    path.len() > 7 && path[path.len() - 7..].eq_ignore_ascii_case(".prompt")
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
    2
}

pub fn run_local_lint(req: &LocalLintRequest<'_>) -> i32 {
    run_local_lint_with_no_git(req, false)
}

pub fn run_local_lint_with_no_git(req: &LocalLintRequest<'_>, no_git: bool) -> i32 {
    run_local_lint_with_options(req, no_git, false)
}

pub fn run_local_lint_with_options(req: &LocalLintRequest<'_>, no_git: bool, metrics: bool) -> i32 {
    let mut out = String::new();
    let mut err = String::new();
    let code = run_lint(req, no_git, true, metrics, &mut out, &mut err);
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

pub fn run_local_lint_full_buffered(
    req: &LocalLintRequest<'_>,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_lint(req, false, true, false, stdout_buf, stderr_buf)
}

pub fn run_local_lint_buffered_with_no_git(
    req: &LocalLintRequest<'_>,
    _include_upstream: bool,
    _explicit_local: bool,
    no_git: bool,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_lint(req, no_git, false, false, stdout_buf, stderr_buf)
}

fn run_lint(
    req: &LocalLintRequest<'_>,
    no_git: bool,
    preflight: bool,
    metrics: bool,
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
                metrics: metrics.then_some(LintMetrics { prompts: &[] }),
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
                    metrics: metrics.then_some(LintMetrics { prompts: &[] }),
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
        diff_base_sha: diff_result.as_ref().and_then(|d| d.base_sha()),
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
                metrics: metrics.then_some(LintMetrics { prompts: &[] }),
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
            if project.ignores_path(err.path())
                || disabled.contains(err.code())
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

        if !disabled.contains("diff-legacy-prompt") {
            let sev = severities
                .get("diff-legacy-prompt")
                .map(String::as_str)
                .unwrap_or("warn");
            if sev != "off" {
                let scoped_filter = (!req.words.is_empty()).then(|| scope.all_scoped_paths());
                let legacy_paths: BTreeSet<&str> = dr
                    .changed_entries()
                    .iter()
                    .map(|entry| entry.new_path())
                    .filter(|path| {
                        !path.is_empty()
                            && is_legacy_prompt_path(path)
                            && !is_fixture_dir(path)
                            && !project.ignores_path(path)
                            && scoped_filter
                                .as_ref()
                                .is_none_or(|allowed| allowed.contains(*path))
                    })
                    .collect();
                for path in legacy_paths {
                    let detail = format!(
                        "Legacy prompt file \"{path}\" uses the .prompt extension and is not parsed by pdd lint --diff (0 prompts parsed from it)"
                    );
                    let fix = format!(
                        "Migrate \"{path}\" to a .prompt.md file so pdd lint and pdd test can validate it"
                    );
                    let spec = DiagnosticSpec {
                        category: "diff gate",
                        file_path: path,
                        line: 1,
                        code: "diff-legacy-prompt",
                        detail: &detail,
                        fix: Some(&fix),
                        rerun: Some("pdd lint --diff"),
                    };
                    let formatted = format_diagnostic_line(&spec, sev);
                    diff_findings.push(LintFinding::new(
                        path,
                        1,
                        "diff-legacy-prompt",
                        spec.category,
                        sev,
                        &detail,
                        &formatted,
                    ));
                    if sev == "error" {
                        diff_problems.push(formatted);
                    } else {
                        diff_warnings.push(formatted);
                    }
                }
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

    if !is_git_repo {
        notes.push("Note: no Git file list; linted the files found on disk.".to_string());
    }
    if preflight {
        let single_scenario_target = !is_diff_requested
            && matches!(req.words, [word] if word.ends_with(".json"))
            && scope.direct_files().len() == 1;
        if let Err(error) = apply_runtime_findings(
            &root,
            &effective_files,
            &scope,
            &project,
            single_scenario_target,
            &mut problems,
            &mut warnings,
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
            metrics: metrics.then_some(LintMetrics {
                prompts: &project.prompt_metrics,
            }),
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

struct RuntimeCause<'a> {
    path: String,
    severity: String,
    message: String,
    hint: Option<String>,
    tests: BTreeSet<&'a str>,
}

fn runtime_findings(
    root: &Path,
    files: &[String],
    scope: &LintScope,
    project: &ProjectLintResult,
    single_scenario_target: bool,
) -> Result<(Vec<LintFinding>, HashSet<String>), WorkspaceError> {
    let found = discover_project_with_files(root, Some(files), true)?;
    let offline_errors: HashSet<_> = project
        .findings()
        .iter()
        .filter(|finding| finding.severity() == "error")
        .map(LintFinding::path)
        .collect();
    let offline_messages: HashSet<(&str, &str)> = project
        .findings()
        .iter()
        .map(|finding| (finding.path(), finding.message()))
        .collect();
    let patch_null_suppressed = project
        .effective_disabled()
        .contains("patch-null-deletes-key")
        || project
            .effective_severities()
            .get("patch-null-deletes-key")
            .map(String::as_str)
            == Some("off");
    let mut causes = BTreeMap::new();
    let mut story_coverage: BTreeMap<&str, StoryCoverage> = BTreeMap::new();
    let mut authored_stories = HashSet::new();
    for test in found.tests().iter().filter(|test| {
        !is_fixture_dir(test.path())
            && if single_scenario_target {
                scope.direct_files().contains(test.path())
            } else {
                scope.is_full_repo()
                    || scope.scenarios().contains(test.path())
                    || test
                        .story_path()
                        .is_some_and(|path| scope.stories().contains(path))
            }
    }) {
        let checked = found.inspect_test_streaming(test);
        if let (Some(story), Some(coverage)) = (test.story_path(), checked.coverage()) {
            if coverage.authored {
                authored_stories.insert(story.to_string());
            }
            if !single_scenario_target || !coverage.authored {
                story_coverage
                    .entry(story)
                    .and_modify(|union| union.include(coverage))
                    .or_insert_with(|| coverage.clone());
            }
        }
        let mut add = |code: &str, default_severity: &str, message: &str, hint: Option<&str>| {
            if project.effective_disabled().contains(code) {
                return;
            }
            let severity = project
                .effective_severities()
                .get(code)
                .map(String::as_str)
                .unwrap_or(default_severity);
            if severity == "off" {
                return;
            }
            // The runtime often attaches the test path to a prompt refusal.
            // Use the source named in its message when one is available.
            let named = message
                .split(|c: char| c.is_whitespace() || "(),;:".contains(c))
                .find(|path| found.visible_set().contains(*path));
            let path = named.unwrap_or(test.path());
            if project.ignores_path(path)
                || (default_severity == "error"
                    && path == test.path()
                    && offline_errors.contains(path))
            {
                return;
            }
            let mut cause = message.replace(test.path(), "<subject>");
            if let Some(story) = test.story_path() {
                cause = cause.replace(story, "<subject>");
            }
            let source = named.filter(|p| *p != test.path() && Some(*p) != test.story_path());
            let key = (code.to_string(), source.map(str::to_string), cause);
            let finding = causes.entry(key).or_insert_with(|| RuntimeCause {
                path: path.to_string(),
                severity: severity.to_string(),
                message: message.to_string(),
                hint: hint.map(str::to_string),
                tests: BTreeSet::new(),
            });
            finding.tests.insert(test.path());
        };
        for refusal in checked.refusals() {
            add(refusal.code(), "error", refusal.message(), refusal.hint());
        }
        for warning in checked.warnings() {
            let detail = warning
                .strip_prefix("Warning:")
                .or_else(|| warning.strip_prefix("warning:"))
                .unwrap_or(warning)
                .trim();
            if detail.is_empty()
                || offline_messages.contains(&(test.path(), detail))
                || (patch_null_suppressed && detail.contains("RFC 7396"))
            {
                continue;
            }
            add("runtime-warning", "warn", detail, None);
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
                line: 1,
                code: &code,
                detail: &message,
                fix: cause.hint.as_deref(),
                rerun: None,
            };
            LintFinding::new(
                &cause.path,
                1,
                &code,
                spec.category,
                &cause.severity,
                &message,
                format_diagnostic_line(&spec, &cause.severity),
            )
        })
        .collect();
    let code = "unchecked-criteria";
    let severity = project
        .effective_severities()
        .get(code)
        .map_or("error", String::as_str);
    if severity != "off" && !project.effective_disabled().contains(code) {
        for (story, coverage) in story_coverage {
            let Some(problem) = coverage.unchecked(story) else {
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
    Ok((findings, authored_stories))
}

/// Result of running the unified offline lint gate (structural rules + Story coverage +
/// runtime preflight), shared identically by `pdd lint`, `pdd lint --ai` Tier 0, and `pdd prove`.
#[derive(Debug, Clone)]
pub struct OfflineLintGateResult {
    pub ok: bool,
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
    pub findings: Vec<LintFinding>,
    pub untrusted_config_overrides: Vec<String>,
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
            require_full_story_criteria: false,
        },
        include_svg,
    );

    let mut errors = project.errors().to_vec();
    let mut warnings = project.warnings().to_vec();
    let mut findings = project.findings().to_vec();
    let untrusted_config_overrides = project.untrusted_config_overrides().to_vec();

    apply_runtime_findings(
        root,
        &effective_files,
        scope,
        &project,
        single_scenario_target,
        &mut errors,
        &mut warnings,
        &mut findings,
    )?;

    Ok(OfflineLintGateResult {
        ok: errors.is_empty(),
        errors,
        warnings,
        findings,
        untrusted_config_overrides,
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
    findings: &mut Vec<LintFinding>,
) -> Result<(), WorkspaceError> {
    let (runtime, authored_stories) = runtime_findings(
        root,
        effective_files,
        scope,
        project,
        single_scenario_target,
    )?;
    let superseded: HashSet<_> = findings
        .iter()
        .filter(|finding| {
            finding.code() == "story-unbound-criteria" && authored_stories.contains(finding.path())
        })
        .map(|finding| finding.formatted().to_string())
        .collect();
    errors.retain(|problem| !superseded.contains(problem));
    warnings.retain(|warning| !superseded.contains(warning));
    findings.retain(|finding| !superseded.contains(finding.formatted()));
    for finding in runtime {
        if finding.severity() == "error" {
            errors.push(finding.formatted().to_string());
        } else {
            warnings.push(finding.formatted().to_string());
        }
        findings.push(finding);
    }
    Ok(())
}

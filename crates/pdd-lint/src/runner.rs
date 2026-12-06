use crate::rules::diff_spotlight::{run_diff_spotlight_with_options, DiffSpotlightResult};
use crate::rules::scope::{is_fixture_dir, resolve_lint_scope, LintScope, LintScopeRequest};
use crate::rules::{
    lint_repo_project_with_svg, LintFinding, ProjectLintCounts, ProjectLintRequest,
    ProjectLintResult, PromptMetrics,
};
use pdd_core::discovery::discover_project_with_files;
use pdd_core::workspace::WorkspaceError;
use pdd_infra::git::{git_files, git_root, walk_workspace_files};
use pdd_infra::redact::{format_diagnostic_line, DiagnosticSpec};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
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
    /// `--max-warnings N` (`--fail-on-warning` is `0`): fail with exit 1 when more than N
    /// warnings are found.
    pub max_warnings: Option<usize>,
    /// `--warning-baseline FILE`: fail with exit 1 when a warning appears that the baseline does
    /// not have.
    pub warning_baseline: Option<&'a WarningBaseline>,
}

/// Accepted warnings from a saved `pdd lint --json` run, counted by (path, rule code). Line
/// numbers are ignored, so moving code does not count as a new warning (#3944).
#[derive(Debug, Clone, Default)]
pub struct WarningBaseline {
    counts: HashMap<(String, String), usize>,
}

impl WarningBaseline {
    /// Reads a saved `pdd lint --json` output (`pdd.local-lint.v1`).
    pub fn parse(text: &str) -> Option<Self> {
        let doc: Value = serde_json::from_str(text).ok()?;
        if doc.get("schema_version").and_then(Value::as_str) != Some("pdd.local-lint.v1") {
            return None;
        }
        let mut counts = HashMap::new();
        for finding in doc.get("findings")?.as_array()? {
            if finding.get("severity").and_then(Value::as_str) != Some("warn") {
                continue;
            }
            let path = finding.get("path").and_then(Value::as_str)?;
            let code = finding.get("code").and_then(Value::as_str)?;
            *counts
                .entry((path.to_string(), code.to_string()))
                .or_insert(0) += 1;
        }
        Some(Self { counts })
    }

    /// The current warnings that are over the baseline count for their (path, code).
    fn new_warnings<'f>(&self, findings: &'f [LintFinding]) -> Vec<&'f LintFinding> {
        let mut seen: HashMap<(&str, &str), usize> = HashMap::new();
        let mut out = Vec::new();
        for f in findings.iter().filter(|f| f.severity() == "warn") {
            let n = seen.entry((f.path(), f.code())).or_insert(0);
            *n += 1;
            let allowed = self
                .counts
                .get(&(f.path().to_string(), f.code().to_string()))
                .copied()
                .unwrap_or(0);
            if *n > allowed {
                out.push(f);
            }
        }
        out
    }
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
            max_warnings: None,
            warning_baseline: None,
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
    /// Present only with `--max-warnings` / `--fail-on-warning`, so the default schema is unchanged.
    #[serde(skip_serializing_if = "Option::is_none")]
    warning_count: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_warnings: Option<usize>,
    /// Present only with `--warning-baseline`: warnings that the baseline does not have.
    #[serde(skip_serializing_if = "Option::is_none")]
    new_warnings: Option<Vec<String>>,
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
    req: &LocalLintRequest<'_>,
    metrics: bool,
    msg: &str,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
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
            warning_count: (req.max_warnings.is_some() || req.warning_baseline.is_some())
                .then_some(0),
            max_warnings: req.max_warnings,
            new_warnings: req.warning_baseline.map(|_| Vec::new()),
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
                warning_count: (req.max_warnings.is_some() || req.warning_baseline.is_some())
                    .then_some(0),
                max_warnings: req.max_warnings,
                new_warnings: req.warning_baseline.map(|_| Vec::new()),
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
        return write_lint_failure(req, metrics, msg, stdout_buf, stderr_buf);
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
                        warning_count: (req.max_warnings.is_some()
                            || req.warning_baseline.is_some())
                        .then_some(0),
                        max_warnings: req.max_warnings,
                        new_warnings: req.warning_baseline.map(|_| Vec::new()),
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
                    warning_count: (req.max_warnings.is_some() || req.warning_baseline.is_some())
                        .then_some(0),
                    max_warnings: req.max_warnings,
                    new_warnings: req.warning_baseline.map(|_| Vec::new()),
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
                metrics: metrics.then_some(LintMetrics { prompts: &[] }),
                problems,
                unmatched: Some(scope.unmatched().to_vec()),
                warning_count: (req.max_warnings.is_some() || req.warning_baseline.is_some())
                    .then_some(0),
                max_warnings: req.max_warnings,
                new_warnings: req.warning_baseline.map(|_| Vec::new()),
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

    if !is_git_repo {
        notes.push("Note: no Git file list; linted the files found on disk.".to_string());
    }
    if preflight {
        match runtime_findings(&root, &effective_files, &scope, &project) {
            Ok(runtime) => {
                for finding in runtime {
                    if finding.severity() == "error" {
                        problems.push(finding.formatted().to_string());
                    } else {
                        warnings.push(finding.formatted().to_string());
                    }
                    findings.push(finding);
                }
            }
            Err(error) => {
                return write_lint_failure(
                    req,
                    metrics,
                    &format!("Local lint failed. Reason: {}", error.message()),
                    stdout_buf,
                    stderr_buf,
                );
            }
        }
    }

    // #3944: --max-warnings N / --fail-on-warning turn too many warnings into a failure.
    let too_many_warnings = req.max_warnings.is_some_and(|max| warnings.len() > max);
    let new_warnings: Option<Vec<String>> = req.warning_baseline.map(|baseline| {
        baseline
            .new_warnings(&findings)
            .into_iter()
            .map(|f| f.formatted().to_string())
            .collect()
    });
    let has_new_warnings = new_warnings.as_ref().is_some_and(|w| !w.is_empty());
    let exit_code = if problems.is_empty() && !too_many_warnings && !has_new_warnings {
        0
    } else {
        1
    };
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
            warning_count: (req.max_warnings.is_some() || req.warning_baseline.is_some())
                .then_some(warnings.len()),
            max_warnings: req.max_warnings,
            new_warnings: new_warnings.clone(),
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
    if let Some(list) = new_warnings.as_ref().filter(|w| !w.is_empty()) {
        stderr_buf.push_str(&format!(
            "New warnings not in the warning baseline ({}):\n",
            list.len()
        ));
        for w in list {
            stderr_buf.push_str(&format!("  {w}\n"));
        }
    }
    if let (true, Some(max)) = (too_many_warnings, req.max_warnings) {
        stderr_buf.push_str(&format!(
            "Too many warnings: {}, and --max-warnings allows {max}.\n",
            warnings.len()
        ));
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
) -> Result<Vec<LintFinding>, WorkspaceError> {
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
    for test in found.tests().iter().filter(|test| {
        !is_fixture_dir(test.path())
            && (scope.is_full_repo()
                || scope.scenarios().contains(test.path())
                || test
                    .story_path()
                    .is_some_and(|path| scope.stories().contains(path)))
    }) {
        let checked = found.inspect_test_streaming(test);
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
            if default_severity == "error" && path == test.path() && offline_errors.contains(path) {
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
    Ok(causes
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
        .collect())
}

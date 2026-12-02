use crate::rules::config::load_base_trusted_lint_commands;
use crate::rules::diff_spotlight::{run_diff_spotlight, DiffSpotlightResult};
use crate::rules::scope::{resolve_lint_scope, LintScopeRequest};
use crate::rules::upstream_linters::{
    format_upstream_linter_report, run_upstream_linters, UpstreamLinterResult,
    DEFAULT_UPSTREAM_TIMEOUT_MS,
};
use crate::rules::{
    lint_repo_project, run_configured_lint_commands, LintCommandResult, LintFinding,
    ProjectLintRequest,
};
use crate::ui::{lint_svg_layouts, lint_svg_layouts_with_stats, SvgLayoutRequest, SvgLayoutStats};
use pdd_core::discovery::{
    discover_project, interface_findings, is_test_folder_json,
    preflight_test_problems_with_options, prompt_markdown_targets, prompt_prose_warning_line,
    read_prompt, select_tests, story_closure_warning_line, story_complexity_warning_line,
    DiscoveredProject, MatchedTest,
};
use pdd_core::prompt_meta::extract_dependency_link_targets;
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_files, git_root};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};

const LOCAL_LINT_REASON_MESSAGE: &str =
    "local structural, scenario, app-map, hygiene, and SVG checks ran; remote cross-prompt lint not run";

const LOCAL_INTERFACE_PROBLEM_CODES: &[&str] = &[
    "interface-missing",
    "interface-kind-invalid",
    "native-reason-missing",
    "interface-draft-incomplete",
    "duplicate-selector-word",
    "invalid-calls-syntax",
    "unknown-target",
    "unknown-target-operation",
];

#[derive(Debug, Clone)]
pub struct LocalLintRequest<'a> {
    pub cwd: &'a Path,
    pub words: &'a [String],
    pub json: bool,
    pub diff: bool,
    pub base_ref: Option<&'a str>,
    pub run_commands: bool,
    pub trust_working_tree: bool,
    pub include_svg: bool,
    pub config: Option<&'a Value>,
    pub workspace_policy: Option<&'a WorkspacePolicy>,
}

#[derive(Debug, Clone, Copy, Default, Serialize)]
struct LocalLintCounts {
    prompts: usize,
    stories: usize,
    scenarios: usize,
    app_maps: usize,
    drawings: usize,
}

#[derive(Debug, Serialize)]
struct LocalLintPayload<'a> {
    schema_version: &'static str,
    ok: bool,
    exit_code: i32,
    local_only: bool,
    summary_line: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    counts: Option<LocalLintCounts>,
    problems: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unmatched: Option<&'a [String]>,
    warnings: Vec<String>,
    findings: &'a [LintFinding],
    #[serde(skip_serializing_if = "Option::is_none")]
    diff: Option<&'a DiffSpotlightResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    commands: Option<&'a [LintCommandResult]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    upstream_linters: Option<&'a [UpstreamLinterResult]>,
}

#[derive(Debug, Serialize)]
struct PartialLocalLintReason {
    code: &'static str,
    message: &'static str,
}

#[derive(Debug, Serialize)]
struct PartialLocalLintScope {
    tests: Vec<String>,
    prompts: Vec<String>,
}

#[derive(Debug, Serialize)]
struct PartialLocalLintPayload {
    batch: String,
    repo: String,
    exit_code: i32,
    state: &'static str,
    lint_state: &'static str,
    reason: PartialLocalLintReason,
    local_only: bool,
    local_scope: PartialLocalLintScope,
    summary_line: String,
    warnings: Vec<String>,
    problems: Vec<Value>,
    rows: Vec<Value>,
    report_url: Option<String>,
    schema_version: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    ok: Option<bool>,
}

fn resolve_git_or_cwd(cwd: &Path) -> PathBuf {
    git_root(cwd)
        .and_then(|r| fs::canonicalize(&r).ok().or(Some(r)))
        .unwrap_or_else(|| fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf()))
}

fn format_offline_summary(
    ok: bool,
    counts: LocalLintCounts,
    error_count: usize,
    warning_count: usize,
) -> String {
    let err_label = format!(
        "{error_count} {}",
        if error_count == 1 { "error" } else { "errors" }
    );
    let warn_label = format!(
        "{warning_count} {}",
        if warning_count == 1 {
            "warning"
        } else {
            "warnings"
        }
    );
    let status = if ok { "Lint OK" } else { "Lint FAILED" };
    let story_scenario_count = counts.stories + counts.scenarios;
    format!(
        "{status}: {} prompt(s), {story_scenario_count} story/scenario(s), {} app-map(s), {} drawing(s) validated offline ({err_label}, {warn_label})",
        counts.prompts, counts.app_maps, counts.drawings
    )
}

#[allow(dead_code)]
fn format_summary_line(err_count: usize, warn_count: usize) -> String {
    let err_label = format!(
        "{err_count} {}",
        if err_count == 1 { "error" } else { "errors" }
    );
    let warn_label = format!(
        "{warn_count} {}",
        if warn_count == 1 {
            "warning"
        } else {
            "warnings"
        }
    );
    format!("Local lint: {err_label}, {warn_label}. (0 AI calls, 0 network calls)")
}

fn promote_compact_scenario_error(entry: &str) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r"(?s)^Warning:\s*([^\s:(]+)(?:\s*\(([^)]+)\))?:\s*(compact scenario compile failed \[[^\]]+\]:\s*.*)$").expect("re")
    });
    if let Some(cap) = re.captures(entry) {
        let file_path = &cap[1];
        let detail = &cap[3];
        let loc_detail = match cap.get(2) {
            Some(sec) => format!("({}) {detail}", sec.as_str()),
            None => detail.to_string(),
        };
        format!(
            "Error: scenario: {file_path}:1 [compact-scenario-compile] {loc_detail}\n  Fix: Fix the compact scenario structure or operator in {file_path} (see stories.md in the pdd skill or run `pdd help prompting`).\n  Rerun: pdd lint"
        )
    } else if let Some(rest) = entry.strip_prefix("Warning:") {
        format!("Error: scenario: {}", rest.trim_start())
    } else {
        entry.to_string()
    }
}

fn generate_local_batch_id() -> String {
    let dur = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let secs = dur.as_secs();
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let hh = rem / 3600;
    let mm = (rem % 3600) / 60;
    let ss = rem % 60;
    // Civil date from Unix days (Howard Hinnant algorithm).
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };
    let mix = (dur.subsec_nanos() as u64)
        ^ ((std::process::id() as u64).wrapping_mul(0x9e37_79b9))
        ^ secs.wrapping_mul(0x517c_c1b7);
    let suffix = (mix ^ (mix >> 16)) & 0xffff_ffff;
    format!("{year:04}{m:02}{d:02}-{hh:02}{mm:02}{ss:02}-{suffix:08x}")
}

fn is_local_interface_problem(code: &str) -> bool {
    LOCAL_INTERFACE_PROBLEM_CODES.contains(&code)
}

fn normalize_operands(
    root: &Path,
    cwd: &Path,
    visible_set: &HashSet<String>,
    words: &[String],
) -> Vec<String> {
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    words
        .iter()
        .map(|raw| {
            let word = raw.trim();
            let joined = real_cwd.join(word);
            let rel = joined
                .strip_prefix(&real_root)
                .ok()
                .map(|p| {
                    p.components()
                        .map(|c| c.as_os_str().to_string_lossy().into_owned())
                        .collect::<Vec<_>>()
                        .join("/")
                })
                .unwrap_or_else(|| word.strip_prefix("./").unwrap_or(word).to_string());
            if visible_set.contains(&rel) {
                rel
            } else {
                word.to_string()
            }
        })
        .collect()
}

fn should_use_runtime_local_lint(
    root: &Path,
    cwd: &Path,
    repo_files: &[String],
    words: &[String],
) -> bool {
    let has_scenario_json = repo_files.iter().any(|p| is_test_folder_json(p));
    if !has_scenario_json {
        return false;
    }
    if words.is_empty() {
        return true;
    }
    let has_empty_or_dir = words.iter().any(|raw| {
        let t = raw.trim();
        if t.is_empty() || t == "." || t == "./" || t.ends_with('/') {
            return true;
        }
        cwd.join(t).is_dir()
    });
    if has_empty_or_dir {
        return false;
    }
    let visible_set: HashSet<String> = repo_files.iter().cloned().collect();
    let normalized = normalize_operands(root, cwd, &visible_set, words);
    if normalized
        .iter()
        .all(|w| w.ends_with(".prompt.md") && visible_set.contains(w))
    {
        return true;
    }
    let Ok(found) = discover_project(root, false) else {
        return false;
    };
    let sel = select_tests(&found, &normalized);
    sel.unknown().is_empty() && sel.untested().is_empty() && !sel.selected().is_empty()
}

fn collect_oversized_hygiene_warnings(
    root: &Path,
    discovered: &DiscoveredProject,
    prompt_filter: Option<&[String]>,
    test_filter: Option<&[MatchedTest]>,
) -> Vec<String> {
    let mut warnings = Vec::new();
    let mut file_cache: HashMap<String, Option<String>> = HashMap::new();
    let read_cached = |rel: &str, cache: &mut HashMap<String, Option<String>>| -> Option<String> {
        if let Some(val) = cache.get(rel) {
            return val.clone();
        }
        let loaded = read_safe_utf8(root, rel, DEFAULT_MAX_FILE_BYTES);
        cache.insert(rel.to_string(), loaded.clone());
        loaded
    };

    let inspected_prompts: Vec<String> = match prompt_filter {
        Some(list) => {
            let mut v: Vec<String> = list
                .iter()
                .filter(|p| p.ends_with(".prompt.md") && discovered.visible_set().contains(*p))
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            v.sort();
            v
        }
        None => {
            let mut v: Vec<String> = discovered
                .discovery_visible()
                .iter()
                .filter(|p| p.ends_with(".prompt.md"))
                .cloned()
                .collect();
            v.sort();
            v
        }
    };

    for prompt in &inspected_prompts {
        if let Some(text) = read_cached(prompt, &mut file_cache) {
            if let Some(w) = prompt_prose_warning_line(prompt, &text) {
                warnings.push(w);
            }
        }
    }

    let mut inspected_tests: Vec<&MatchedTest> = match test_filter {
        Some(list) => list.iter().collect(),
        None => discovered.tests().iter().collect(),
    };
    inspected_tests.sort_by(|a, b| a.path().cmp(b.path()));

    for test in inspected_tests {
        let Some(raw_text) = read_cached(test.path(), &mut file_cache) else {
            continue;
        };
        let Ok(raw_doc) = serde_json::from_str::<Value>(&raw_text) else {
            continue;
        };
        let trimmed = raw_text
            .strip_suffix("\r\n")
            .or_else(|| raw_text.strip_suffix('\n'))
            .unwrap_or(&raw_text);
        let raw_line_count = if trimmed.is_empty() {
            0
        } else {
            trimmed.split('\n').count()
        };
        if let Some(w) =
            story_complexity_warning_line(test.path(), test.story_path(), &raw_doc, raw_line_count)
        {
            warnings.push(w);
        }
        if let Some(w) = story_closure_warning_line(
            test.path(),
            test.story_path(),
            &raw_doc,
            discovered.visible_set(),
            |rel| read_cached(rel, &mut file_cache),
        ) {
            warnings.push(w);
        }
    }

    warnings
}

fn collect_transitive_test_prompts(
    root: &Path,
    visible_set: &HashSet<String>,
    allowed_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    selected: &[MatchedTest],
) -> Vec<String> {
    let mut inspected = BTreeSet::new();
    let mut seen = HashSet::new();
    let mut queue = VecDeque::new();
    for test in selected {
        if let Some(steps) = test
            .doc()
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
        {
            for step in steps {
                if let Some(ep) = step.get("entry_path").and_then(Value::as_str) {
                    queue.push_back(ep.to_string());
                }
            }
        }
    }
    while let Some(path) = queue.pop_front() {
        if !seen.insert(path.clone())
            || !visible_set.contains(&path)
            || !allowed_set.contains(&path)
            || !path.ends_with(".prompt.md")
        {
            continue;
        }
        let Ok(prompt) = read_prompt(root, visible_set, &path, workspace) else {
            continue;
        };
        inspected.insert(path.clone());
        if let Some(calls) = prompt
            .interface_obj()
            .and_then(|o| o.get("calls"))
            .and_then(Value::as_array)
        {
            for call in calls {
                if let Some(target) = call.get("target").and_then(Value::as_str) {
                    queue.push_back(target.to_string());
                }
            }
        }
        for target in prompt_markdown_targets(prompt.text(), &path, visible_set) {
            queue.push_back(target);
        }
        for target in extract_dependency_link_targets(prompt.text(), &path) {
            if target.ends_with(".prompt.md") {
                queue.push_back(target);
            }
        }
    }
    inspected.into_iter().collect()
}

pub fn run_local_lint(req: &LocalLintRequest<'_>) -> i32 {
    run_local_lint_with_upstream(req, false)
}

pub fn run_local_lint_with_upstream(req: &LocalLintRequest<'_>, include_upstream: bool) -> i32 {
    let explicit_local = std::env::args_os().any(|a| a == "--local");
    let mut out = String::new();
    let mut err = String::new();
    let code = run_local_lint_buffered_with_mode(
        req,
        include_upstream,
        explicit_local,
        &mut out,
        &mut err,
    );
    if !out.is_empty() {
        let _ = write_stdout_epipe_safe(&out);
    }
    if !err.is_empty() {
        write_stderr_safe(&err);
    }
    code
}

pub fn run_local_lint_buffered(
    req: &LocalLintRequest<'_>,
    include_upstream: bool,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    run_local_lint_buffered_with_mode(req, include_upstream, false, stdout_buf, stderr_buf)
}

#[allow(clippy::too_many_arguments)]
fn run_runtime_partial_local_lint(
    req: &LocalLintRequest<'_>,
    root: &Path,
    repo_files: &[String],
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    let owned_ws = match req.workspace_policy {
        Some(ws) => ws.clone(),
        None => load_workspace_policy(root).unwrap_or_default(),
    };
    let workspace = &owned_ws;
    let allowed_files: Vec<String> = repo_files
        .iter()
        .filter(|p| workspace.allows(p))
        .cloned()
        .collect();
    let allowed_set: HashSet<String> = allowed_files.iter().cloned().collect();
    let visible_set: HashSet<String> = repo_files.iter().cloned().collect();

    let discovered_excl = match discover_project(root, true) {
        Ok(d) => d,
        Err(e) => {
            stderr_buf.push_str(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };

    let mut local_scope_tests: Vec<String> = Vec::new();
    let mut selected_tests_for_hygiene: Option<Vec<MatchedTest>> = None;
    let mut prompt_paths_opt: Option<Vec<String>> = None;
    let mut runtime_problems: Vec<Value> = Vec::new();
    let mut preflight_warnings: Vec<String> = Vec::new();

    if !req.words.is_empty() {
        let discovered_all = match discover_project(root, false) {
            Ok(d) => d,
            Err(e) => {
                stderr_buf.push_str(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        };
        let normalized = normalize_operands(root, req.cwd, discovered_all.visible_set(), req.words);
        if normalized
            .iter()
            .all(|w| w.ends_with(".prompt.md") && discovered_all.visible_set().contains(w))
        {
            let mut pts: Vec<String> = normalized
                .into_iter()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            pts.sort();
            for p in interface_findings(root, discovered_all.visible_set(), workspace, &pts) {
                if is_local_interface_problem(p.code()) && p.code() != "interface-missing" {
                    runtime_problems.push(json!({
                        "code": p.code(),
                        "path": p.path(),
                        "section": p.section(),
                        "message": p.message(),
                    }));
                }
            }
            prompt_paths_opt = Some(pts);
            selected_tests_for_hygiene = Some(Vec::new());
        } else {
            let sel = select_tests(&discovered_all, &normalized);
            let selected = sel.selected().to_vec();
            for test in &selected {
                let (refusals, warns) =
                    preflight_test_problems_with_options(&discovered_all, test, true, true);
                preflight_warnings.extend(warns);
                for prob in refusals {
                    let msg = match prob.hint() {
                        Some(h) => format!("{}: {} {h}", test.path(), prob.message()),
                        None => format!("{}: {}", test.path(), prob.message()),
                    };
                    runtime_problems.push(json!({
                        "code": prob.code(),
                        "path": prob.path(),
                        "section": prob.section(),
                        "message": msg,
                    }));
                }
                if test.error().is_none() {
                    local_scope_tests.push(test.path().to_string());
                }
            }
            local_scope_tests.sort();
            local_scope_tests.dedup();
            let transitive = collect_transitive_test_prompts(
                root,
                discovered_all.visible_set(),
                &allowed_set,
                workspace,
                &selected,
            );
            prompt_paths_opt = Some(transitive);
            selected_tests_for_hygiene = Some(selected);
        }
    } else {
        let mut discovery_prompts: Vec<String> = discovered_excl
            .discovery_visible()
            .iter()
            .filter(|p| p.ends_with(".prompt.md"))
            .cloned()
            .collect();
        discovery_prompts.sort();
        for p in interface_findings(root, &visible_set, workspace, &discovery_prompts) {
            if is_local_interface_problem(p.code()) && p.code() != "interface-missing" {
                runtime_problems.push(json!({
                    "code": p.code(),
                    "path": p.path(),
                    "section": p.section(),
                    "message": p.message(),
                }));
            }
        }
    }

    let local_scope_prompts: Vec<String> = match &prompt_paths_opt {
        Some(pts) => pts.clone(),
        None => {
            let mut all_p: Vec<String> = allowed_files
                .iter()
                .filter(|p| p.ends_with(".prompt.md"))
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            all_p.sort();
            all_p
        }
    };

    let mut scope = resolve_lint_scope(&LintScopeRequest {
        root,
        cwd: req.cwd,
        files: repo_files,
        words: req.words,
        diff_entries: None,
        touched_files: None,
        extra_deleted_paths: None,
        workspace_policy: Some(workspace),
    });
    let effective_files = scope.effective_files().to_vec();
    let is_full_repo = scope.is_full_repo();
    let mut scoped_app_maps: Vec<String> = scope.app_maps().iter().cloned().collect();
    scoped_app_maps.sort();
    let mut scoped_scenarios: Vec<String> = scope.scenarios().iter().cloned().collect();
    scoped_scenarios.sort();

    let project = lint_repo_project(ProjectLintRequest {
        root,
        files: Some(&effective_files),
        prompt_paths: None,
        test_paths: None,
        scope: Some(&mut scope),
        config: req.config,
        workspace_policy: Some(workspace),
        trust_base_ref: None,
        enforce_base_trust: false,
        require_full_story_criteria: false,
    });

    let mut svg_warnings = Vec::new();
    let mut scenario_errors = Vec::new();
    if req.include_svg && !effective_files.is_empty() {
        let svg_req = if is_full_repo {
            SvgLayoutRequest {
                root,
                files: &effective_files,
                prompt_paths: None,
                app_map_paths: None,
                scenario_paths: None,
                tests: None,
                include_short_diagnostics: false,
                workspace_policy: Some(workspace),
            }
        } else {
            SvgLayoutRequest {
                root,
                files: &effective_files,
                prompt_paths: Some(&local_scope_prompts),
                app_map_paths: Some(&scoped_app_maps),
                scenario_paths: Some(&scoped_scenarios),
                tests: None,
                include_short_diagnostics: false,
                workspace_policy: Some(workspace),
            }
        };
        if let Ok(raw_svg) = lint_svg_layouts(&svg_req) {
            for entry in raw_svg {
                if entry.contains("compact scenario compile failed [") {
                    scenario_errors.push(promote_compact_scenario_error(&entry));
                } else {
                    svg_warnings.push(entry);
                }
            }
        }
    }

    let short_scenario_warnings = pdd_core::discovery::scenario_cmds::lint_short_scenario_files(
        root,
        Some(req.cwd),
        req.words,
        true,
        true,
    );
    let oversized_warnings = collect_oversized_hygiene_warnings(
        root,
        &discovered_excl,
        prompt_paths_opt.as_deref(),
        selected_tests_for_hygiene.as_deref(),
    );

    let mut warnings = Vec::new();
    let mut seen_warn = HashSet::new();
    let all_warn_iter = preflight_warnings
        .into_iter()
        .chain(short_scenario_warnings)
        .chain(svg_warnings)
        .chain(project.warnings().iter().cloned())
        .chain(oversized_warnings);
    for w in all_warn_iter {
        if seen_warn.insert(w.clone()) {
            warnings.push(w);
        }
    }

    let mut project_errors: Vec<String> = project.errors().to_vec();
    project_errors.extend(scenario_errors);

    let local_outcome = if runtime_problems.is_empty() {
        "passed".to_string()
    } else {
        let plural = if runtime_problems.len() == 1 { "" } else { "s" };
        format!("found {} problem{plural}", runtime_problems.len())
    };
    let summary_line = format!(
        "partial: local structural, scenario, app-map, hygiene, and SVG checks {local_outcome}; remote cross-prompt lint not run (local-only). {} warnings. 0 AI calls. No checks were sent.",
        warnings.len()
    );

    let base_exit_code = if !runtime_problems.is_empty() { 4 } else { 0 };
    let (exit_code, ok_field) = if !project_errors.is_empty() && base_exit_code == 0 {
        (1, Some(false))
    } else {
        (base_exit_code, None)
    };

    if req.json {
        let mut problems = runtime_problems;
        for err in &project_errors {
            problems.push(Value::String(err.clone()));
        }
        let payload = PartialLocalLintPayload {
            batch: generate_local_batch_id(),
            repo: root.to_string_lossy().into_owned(),
            exit_code,
            state: "partial",
            lint_state: "partial",
            reason: PartialLocalLintReason {
                code: "local-only",
                message: LOCAL_LINT_REASON_MESSAGE,
            },
            local_only: true,
            local_scope: PartialLocalLintScope {
                tests: local_scope_tests,
                prompts: local_scope_prompts,
            },
            summary_line,
            warnings,
            problems,
            rows: Vec::new(),
            report_url: None,
            schema_version: "pdd.local-lint.v1",
            ok: ok_field,
        };
        stdout_buf.push_str(&format!(
            "{}\n",
            serde_json::to_string(&payload).unwrap_or_default()
        ));
        return exit_code;
    }

    for p in &runtime_problems {
        let code = p.get("code").and_then(Value::as_str).unwrap_or("problem");
        let msg = p.get("message").and_then(Value::as_str).unwrap_or("");
        stdout_buf.push_str(&format!("{code}: {msg}\n"));
    }
    for w in &warnings {
        stdout_buf.push_str(&format!("{w}\n"));
    }
    stdout_buf.push_str(&format!("{summary_line}\n"));
    for err in &project_errors {
        stderr_buf.push_str(&format!("{err}\n"));
    }
    exit_code
}

pub fn run_local_lint_buffered_with_mode(
    req: &LocalLintRequest<'_>,
    include_upstream: bool,
    explicit_local: bool,
    stdout_buf: &mut String,
    stderr_buf: &mut String,
) -> i32 {
    let root = resolve_git_or_cwd(req.cwd);
    let Ok(repo_files) = git_files(&root) else {
        let msg = "Local lint failed to list repository files: git ls-files failed. Run inside a Git repository.";
        if req.json {
            let payload = LocalLintPayload {
                schema_version: "pdd.local-lint.v1",
                ok: false,
                exit_code: 2,
                local_only: true,
                summary_line: msg.to_string(),
                counts: None,
                problems: vec![msg.to_string()],
                unmatched: None,
                warnings: Vec::new(),
                findings: &[],
                diff: None,
                commands: None,
                upstream_linters: None,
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

    if explicit_local
        && !req.diff
        && req.base_ref.is_none()
        && should_use_runtime_local_lint(&root, req.cwd, &repo_files, req.words)
    {
        return run_runtime_partial_local_lint(req, &root, &repo_files, stdout_buf, stderr_buf);
    }

    let resolved_diff_base = req.base_ref.map(str::trim).filter(|s| !s.is_empty());
    let enforce_base_trust = req.diff && !req.trust_working_tree;

    let mut diff_result: Option<DiffSpotlightResult> = None;
    if req.diff {
        let res = run_diff_spotlight(&root, resolved_diff_base, None);
        if !res.base_available() {
            let problems: Vec<String> = res
                .errors()
                .iter()
                .map(|e| e.formatted().to_string())
                .collect();
            let warnings: Vec<String> = res
                .advisories()
                .iter()
                .map(|a| format!("Warning: {a}"))
                .collect();
            let counts = LocalLintCounts::default();
            let summary_line =
                format_offline_summary(false, counts, problems.len(), warnings.len());
            if req.json {
                let payload = LocalLintPayload {
                    schema_version: "pdd.local-lint.v1",
                    ok: false,
                    exit_code: 1,
                    local_only: true,
                    summary_line,
                    counts: Some(counts),
                    problems,
                    unmatched: None,
                    warnings,
                    findings: &[],
                    diff: Some(&res),
                    commands: None,
                    upstream_linters: None,
                };
                stdout_buf.push_str(&format!(
                    "{}\n",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                ));
                return 1;
            }
            for w in &warnings {
                stdout_buf.push_str(&format!("{w}\n"));
            }
            for e in &problems {
                stderr_buf.push_str(&format!("{e}\n"));
            }
            stdout_buf.push_str(&format!("{summary_line}\n"));
            return 1;
        }
        diff_result = Some(res);
    }

    let diff_entries_ref = if req.words.is_empty() {
        diff_result.as_ref().map(|d| d.changed_entries())
    } else {
        None
    };
    let extra_deleted_ref = if !req.words.is_empty() {
        diff_result.as_ref().map(|d| d.deleted_paths())
    } else {
        None
    };
    let mut scope = resolve_lint_scope(&LintScopeRequest {
        root: &root,
        cwd: req.cwd,
        files: &repo_files,
        words: req.words,
        diff_entries: diff_entries_ref,
        touched_files: None,
        extra_deleted_paths: extra_deleted_ref,
        workspace_policy: req.workspace_policy,
    });

    if !scope.unmatched().is_empty() {
        let problems: Vec<String> = scope
            .unmatched()
            .iter()
            .map(|w| {
                format!(
                    "No prompt, Story, or test matched \"{w}\". Run `pdd files` to list available Stories and prompts."
                )
            })
            .collect();
        let plural = if problems.len() == 1 { "" } else { "s" };
        let summary_line = format!(
            "Lint FAILED: {} unmatched target{plural} validated offline (0 AI calls, 0 network calls)",
            problems.len()
        );
        if req.json {
            let payload = LocalLintPayload {
                schema_version: "pdd.local-lint.v1",
                ok: false,
                exit_code: 2,
                local_only: true,
                summary_line,
                counts: None,
                problems,
                unmatched: Some(scope.unmatched()),
                warnings: Vec::new(),
                findings: &[],
                diff: None,
                commands: None,
                upstream_linters: None,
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

    if req.diff && !req.words.is_empty() {
        let scope_paths = scope.all_scoped_paths();
        diff_result = Some(run_diff_spotlight(
            &root,
            resolved_diff_base,
            Some(&scope_paths),
        ));
    }

    let effective_files = scope.effective_files().to_vec();
    let is_full_repo = scope.is_full_repo();
    let mut scoped_prompts: Vec<String> = scope.prompts().iter().cloned().collect();
    scoped_prompts.sort();
    let mut scoped_app_maps: Vec<String> = scope.app_maps().iter().cloned().collect();
    scoped_app_maps.sort();
    let mut scoped_scenarios: Vec<String> = scope.scenarios().iter().cloned().collect();
    scoped_scenarios.sort();

    let project = lint_repo_project(ProjectLintRequest {
        root: &root,
        files: Some(&effective_files),
        prompt_paths: None,
        test_paths: None,
        scope: Some(&mut scope),
        config: req.config,
        workspace_policy: req.workspace_policy,
        trust_base_ref: resolved_diff_base,
        enforce_base_trust,
        require_full_story_criteria: false,
    });

    let mut svg_warnings = Vec::new();
    let mut scenario_errors = Vec::new();
    let mut svg_stats = SvgLayoutStats::default();
    if req.include_svg && !effective_files.is_empty() {
        let svg_req = if is_full_repo {
            SvgLayoutRequest {
                root: &root,
                files: &effective_files,
                prompt_paths: None,
                app_map_paths: None,
                scenario_paths: None,
                tests: None,
                include_short_diagnostics: true,
                workspace_policy: req.workspace_policy,
            }
        } else {
            SvgLayoutRequest {
                root: &root,
                files: &effective_files,
                prompt_paths: Some(&scoped_prompts),
                app_map_paths: Some(&scoped_app_maps),
                scenario_paths: Some(&scoped_scenarios),
                tests: None,
                include_short_diagnostics: true,
                workspace_policy: req.workspace_policy,
            }
        };
        if let Ok((raw_svg, stats)) = lint_svg_layouts_with_stats(&svg_req) {
            svg_stats = stats;
            for entry in raw_svg {
                if entry.contains("compact scenario compile failed [") {
                    scenario_errors.push(promote_compact_scenario_error(&entry));
                } else {
                    svg_warnings.push(entry);
                }
            }
        }
    }

    let mut command_result = None;
    let mut command_warnings = Vec::new();
    if req.run_commands {
        let cmds_to_run = if req.trust_working_tree {
            project.commands().to_vec()
        } else {
            let trusted = load_base_trusted_lint_commands(&root, resolved_diff_base);
            if trusted.skipped_untrusted() {
                let mut changed_keys = Vec::new();
                if trusted.skipped_commands() {
                    changed_keys.push("\"lint.commands\"");
                }
                if trusted.skipped_mutation_command() {
                    changed_keys.push("\"lint.mutation_command\"");
                }
                let joined = if changed_keys.is_empty() {
                    "\"lint.commands\"".to_string()
                } else {
                    changed_keys.join(" and ")
                };
                command_warnings.push(format!(
                    "Warning: lint config: pdd.json:1 [lint-commands-untrusted] Working-tree changes to {joined} were skipped because only merge-base pdd.json commands are trusted by default."
                ));
            }
            trusted.commands().to_vec()
        };
        if !cmds_to_run.is_empty() {
            let env_map: BTreeMap<String, String> = std::env::vars().collect();
            command_result = Some(run_configured_lint_commands(
                &root,
                &cmds_to_run,
                120_000,
                &env_map,
            ));
        }
    }

    let upstream_result = if include_upstream && is_full_repo {
        let env_map: BTreeMap<String, String> = std::env::vars().collect();
        Some(run_upstream_linters(
            &root,
            &env_map,
            DEFAULT_UPSTREAM_TIMEOUT_MS,
        ))
    } else {
        None
    };

    let mut problems = Vec::new();
    problems.extend(project.errors().iter().cloned());
    problems.extend(scenario_errors);
    if let Some(ref dr) = diff_result {
        problems.extend(dr.errors().iter().map(|e| e.formatted().to_string()));
    }
    if let Some(ref cr) = command_result {
        problems.extend(cr.errors().iter().cloned());
    }
    if let Some(ref ur) = upstream_result {
        problems.extend(ur.errors().iter().cloned());
    }

    let mut warnings = Vec::new();
    let mut seen_warn = HashSet::new();
    let all_warn_iter = svg_warnings
        .into_iter()
        .chain(project.warnings().iter().cloned())
        .chain(command_warnings)
        .chain(
            diff_result
                .iter()
                .flat_map(|dr| dr.advisories().iter().map(|a| format!("Warning: {a}"))),
        );
    for w in all_warn_iter {
        if seen_warn.insert(w.clone()) {
            warnings.push(w);
        }
    }

    let exit_code = if problems.is_empty() { 0 } else { 1 };
    let counts = LocalLintCounts {
        prompts: project.counts().prompts,
        stories: project.counts().stories,
        scenarios: project.counts().scenarios,
        app_maps: svg_stats.app_maps,
        drawings: svg_stats.drawings,
    };
    let summary_line =
        format_offline_summary(exit_code == 0, counts, problems.len(), warnings.len());
    let upstream_results_slice = upstream_result
        .as_ref()
        .map(|u| u.results())
        .filter(|r| !r.is_empty());

    if req.json {
        let payload = LocalLintPayload {
            schema_version: "pdd.local-lint.v1",
            ok: exit_code == 0,
            exit_code,
            local_only: true,
            summary_line,
            counts: Some(counts),
            problems,
            unmatched: None,
            warnings,
            findings: project.findings(),
            diff: diff_result.as_ref(),
            commands: command_result.as_ref().map(|c| c.results()),
            upstream_linters: upstream_results_slice,
        };
        stdout_buf.push_str(&format!(
            "{}\n",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        ));
        return exit_code;
    }

    if let Some(results) = upstream_results_slice {
        stdout_buf.push_str(&format_upstream_linter_report(results));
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

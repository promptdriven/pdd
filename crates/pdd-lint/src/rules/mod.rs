// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

pub mod boundary_rules;
pub mod config;
pub mod contract_ownership;
pub mod diff_spotlight;
mod native_artifact;
pub mod negative_probes;
pub mod prompt_rules;
pub mod scenario_compile_lint;
pub mod scenario_parity;
mod scenario_takes_parity;
pub mod scope;
mod ui_fresh_open;
mod ui_screen_connectivity;

use crate::rules::boundary_rules::{
    collect_plan_missing_prompt_findings, collect_product_boundary_findings,
    is_boundary_graph_input,
};
use crate::rules::config::{
    load_base_trusted_lint_overrides, load_project_lint_config,
    load_project_lint_config_from_value, LintPolicy,
};
use crate::rules::contract_ownership::collect_contract_and_slice_findings_with_stories;
use crate::rules::native_artifact::{
    collect_native_only_stale_path_findings, NATIVE_ONLY_STALE_PATH,
};
use crate::rules::prompt_rules::{
    collect_conflict_marker_findings, collect_markdown_integrity_findings,
    collect_prompt_dependency_findings_with_options,
};
use crate::rules::scope::{
    is_eligible_production_code_file, is_fixture_dir, scenario_prompt_refs, LintScope, ScopeCaches,
};
use crate::story::{is_candidate_scenario_json, is_lintable_story_path, lint_story};
use crate::ui::{collect_svg_layout_findings_with_drawings, SvgLayoutRequest, SvgLayoutStats};
use pdd_core::discovery::match_tests_for_lint;
use pdd_core::graph::product::PLAN_PATH;
use pdd_core::ownership::header_entries;
use pdd_core::project_entry::{resolve_project_entry, resolve_project_entry_in_dir};
use pdd_core::prompt_meta::count_file_lines;
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::fs_safe::{read_regular_bytes, read_safe_utf8, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, git_files, split_null_tokens, walk_workspace_files};
use pdd_infra::path::{is_canonical_repo_path, is_secret_path};
use pdd_infra::redact::{format_diagnostic_line, format_teaching_detail, DiagnosticSpec};
use pdd_infra::test_paths::looks_like_pdd_scenario_text;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

fn is_non_suppressible_config_code(code: &str) -> bool {
    code == "pdd-config-invalid"
}

#[derive(Debug, Clone)]
enum DetailedUtf8 {
    Ok(String),
    NotUtf8,
    Unreadable,
}

fn read_safe_utf8_detailed(root: &Path, rel_path: &str) -> DetailedUtf8 {
    match read_regular_bytes(root, rel_path, DEFAULT_MAX_FILE_BYTES, true) {
        ReadStatus::Ok(bytes) => {
            if bytes.contains(&0)
                || (bytes.len() >= 2
                    && ((bytes[0] == 0xff && bytes[1] == 0xfe)
                        || (bytes[0] == 0xfe && bytes[1] == 0xff)))
            {
                return DetailedUtf8::NotUtf8;
            }
            match String::from_utf8(bytes) {
                Ok(text) => DetailedUtf8::Ok(text),
                Err(_) => DetailedUtf8::NotUtf8,
            }
        }
        _ => DetailedUtf8::Unreadable,
    }
}

fn discover_header_candidates(
    real_root: &Path,
    scoped_files: &[String],
    scoped_set: &HashSet<String>,
    allow_git_grep: bool,
) -> Vec<String> {
    if allow_git_grep {
        let res = git_exec(
            real_root,
            &[
                "grep",
                "-I",
                "-l",
                "-z",
                "--untracked",
                "-e",
                "Prompt: ",
                "-e",
                "Generated from ",
            ],
        );
        if res.status_code() == Some(0) || res.status_code() == Some(1) {
            let mut out: BTreeSet<String> = BTreeSet::new();
            for p in split_null_tokens(&res.stdout_utf8()) {
                if scoped_set.contains(&p) && is_eligible_production_code_file(&p) {
                    out.insert(p);
                }
            }
            return out.into_iter().collect();
        }
    }
    scoped_files
        .iter()
        .filter(|p| is_eligible_production_code_file(p))
        .cloned()
        .collect()
}

#[derive(Debug, Clone)]
pub struct RawFinding {
    file_path: String,
    line: usize,
    order: usize,
    code: String,
    category: String,
    default_severity: String,
    detail: String,
    fix: Option<String>,
    rerun: Option<String>,
}

impl RawFinding {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        file_path: impl Into<String>,
        line: usize,
        order: usize,
        code: impl Into<String>,
        category: impl Into<String>,
        default_severity: impl Into<String>,
        detail: impl Into<String>,
        fix: Option<String>,
    ) -> Self {
        Self {
            file_path: file_path.into(),
            line,
            order,
            code: code.into(),
            category: category.into(),
            default_severity: default_severity.into(),
            detail: detail.into(),
            fix,
            rerun: None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn with_fix(
        file_path: impl Into<String>,
        line: usize,
        order: usize,
        code: impl Into<String>,
        category: impl Into<String>,
        default_severity: impl Into<String>,
        detail: impl Into<String>,
        fix: impl Into<String>,
    ) -> Self {
        Self::new(
            file_path,
            line,
            order,
            code,
            category,
            default_severity,
            detail,
            Some(fix.into()),
        )
    }

    pub fn with_rerun(mut self, rerun: impl Into<String>) -> Self {
        self.rerun = Some(rerun.into());
        self
    }

    pub fn file_path(&self) -> &str {
        &self.file_path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn order(&self) -> usize {
        self.order
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn category(&self) -> &str {
        &self.category
    }

    pub fn default_severity(&self) -> &str {
        &self.default_severity
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }

    pub fn fix(&self) -> Option<&str> {
        self.fix.as_deref()
    }

    pub fn rerun(&self) -> Option<&str> {
        self.rerun.as_deref()
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct LintFinding {
    path: String,
    line: usize,
    code: String,
    category: String,
    severity: String,
    message: String,
    formatted: String,
}

impl LintFinding {
    pub fn new(
        path: impl Into<String>,
        line: usize,
        code: impl Into<String>,
        category: impl Into<String>,
        severity: impl Into<String>,
        message: impl Into<String>,
        formatted: impl Into<String>,
    ) -> Self {
        Self {
            path: path.into(),
            line,
            code: code.into(),
            category: category.into(),
            severity: severity.into(),
            message: message.into(),
            formatted: formatted.into(),
        }
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn category(&self) -> &str {
        &self.category
    }

    pub fn severity(&self) -> &str {
        &self.severity
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn formatted(&self) -> &str {
        &self.formatted
    }
}

pub struct ProjectLintRequest<'a> {
    pub root: &'a Path,
    pub files: Option<&'a [String]>,
    pub prompt_paths: Option<&'a [String]>,
    pub test_paths: Option<&'a [String]>,
    pub scope: Option<&'a mut LintScope>,
    pub config: Option<&'a Value>,
    pub workspace_policy: Option<&'a WorkspacePolicy>,
    pub trust_base_ref: Option<&'a str>,
    pub enforce_base_trust: bool,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
pub struct ProjectLintCounts {
    pub prompts: usize,
    pub stories: usize,
    pub tests: usize,
    pub drawings: usize,
    pub scenarios: usize,
}

#[derive(Debug, Clone, Serialize)]
pub(crate) struct PromptMetrics {
    path: String,
    bytes: usize,
    lines: usize,
}

#[derive(Debug, Clone, Default)]
pub struct ProjectLintResult {
    ok: bool,
    configured: bool,
    infos: Vec<String>,
    warnings: Vec<String>,
    errors: Vec<String>,
    findings: Vec<LintFinding>,
    notes: Vec<String>,
    policy: LintPolicy,
    counts: ProjectLintCounts,
    pub(crate) prompt_metrics: Vec<PromptMetrics>,
}

impl ProjectLintResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn configured(&self) -> bool {
        self.configured
    }

    pub fn infos(&self) -> &[String] {
        &self.infos
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }

    pub fn errors(&self) -> &[String] {
        &self.errors
    }

    pub fn findings(&self) -> &[LintFinding] {
        &self.findings
    }

    pub fn notes(&self) -> &[String] {
        &self.notes
    }

    pub fn effective_disabled(&self) -> &HashSet<String> {
        &self.policy.disabled
    }

    pub fn effective_severities(&self) -> &HashMap<String, String> {
        &self.policy.severities
    }

    /// Working-tree override settings ignored by the effective base policy.
    pub fn untrusted_config_overrides(&self) -> &[String] {
        &self.policy.untrusted
    }

    pub(crate) fn ignores_path(&self, path: &str) -> bool {
        self.policy.ignores(path)
    }

    pub fn counts(&self) -> ProjectLintCounts {
        self.counts
    }
}

fn resolve_target_stories(
    real_root: &Path,
    scoped_files: &[String],
    scoped_set: &HashSet<String>,
    prompt_paths: Option<&[String]>,
    test_paths: Option<&[String]>,
    target_prompts: &[String],
) -> Vec<String> {
    if prompt_paths.is_none() && test_paths.is_none() {
        return scoped_files
            .iter()
            .filter(|p| is_lintable_story_path(p))
            .cloned()
            .collect();
    }
    let story_paths: Vec<_> = scoped_files
        .iter()
        .filter(|path| is_lintable_story_path(path))
        .cloned()
        .collect();
    let matching = match_tests_for_lint(&story_paths, scoped_files);
    let paired: HashMap<_, _> = matching
        .tests()
        .iter()
        .filter_map(|test| Some((test.path(), test.story_path()?)))
        .collect();
    let referenced_story = |doc: &Value, scenario_path: &str| {
        doc.get("story_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|path| !path.is_empty())
            .map(|path| path.strip_prefix("./").unwrap_or(path).to_owned())
            .or_else(|| paired.get(scenario_path).map(|path| (*path).to_owned()))
    };

    let mut candidates = BTreeSet::new();
    if let Some(tests) = test_paths {
        for raw in tests {
            let t_path = raw.strip_prefix("./").unwrap_or(raw);
            if t_path.is_empty() || !scoped_set.contains(t_path) {
                continue;
            }
            if is_lintable_story_path(t_path) {
                candidates.insert(t_path.to_string());
            } else if t_path.ends_with(".json") {
                if let Some(raw_text) = read_safe_utf8(real_root, t_path, DEFAULT_MAX_FILE_BYTES) {
                    if let Ok(doc) = serde_json::from_str::<Value>(&raw_text) {
                        if let Some(s) = referenced_story(&doc, t_path) {
                            candidates.insert(s);
                        }
                    }
                }
            }
        }
    } else if prompt_paths.is_some() && !target_prompts.is_empty() {
        let p_set: HashSet<&str> = target_prompts.iter().map(String::as_str).collect();
        for sc in scoped_files {
            if !pdd_infra::test_paths::is_root_test_scenario_json_path(sc) {
                continue;
            }
            if let Some(raw_text) = read_safe_utf8(real_root, sc, DEFAULT_MAX_FILE_BYTES) {
                if let Ok(doc) = serde_json::from_str::<Value>(&raw_text) {
                    if let Some(s) = referenced_story(&doc, sc) {
                        if scenario_prompt_refs(&doc)
                            .iter()
                            .any(|r| p_set.contains(r.as_str()))
                        {
                            candidates.insert(s);
                        }
                    }
                }
            }
        }
    }
    candidates
        .into_iter()
        .filter(|p| scoped_set.contains(p) && is_lintable_story_path(p))
        .collect()
}

pub fn lint_repo_project(req: ProjectLintRequest<'_>) -> ProjectLintResult {
    lint_repo_project_with_svg(req, true)
}

pub fn lint_repo_project_with_svg(
    req: ProjectLintRequest<'_>,
    include_svg: bool,
) -> ProjectLintResult {
    lint_repo_project_with_options(req, include_svg, None)
}

pub(crate) fn lint_repo_project_with_options(
    mut req: ProjectLintRequest<'_>,
    include_svg: bool,
    existing_stories_override: Option<&[String]>,
) -> ProjectLintResult {
    let Ok(real_root) = fs::canonicalize(req.root) else {
        return ProjectLintResult {
            ok: true,
            ..Default::default()
        };
    };
    let owned_policy;
    let policy = match req.workspace_policy {
        Some(p) => p,
        None => {
            owned_policy = match load_workspace_policy(&real_root) {
                Ok(p) => p,
                Err(_) => {
                    return ProjectLintResult {
                        ok: true,
                        ..Default::default()
                    }
                }
            };
            &owned_policy
        }
    };

    let raw_files: Vec<String> = if let Some(f) = req.files {
        f.to_vec()
    } else if let Some(ref sc) = req.scope {
        sc.effective_files().to_vec()
    } else {
        match git_files(&real_root).or_else(|_| walk_workspace_files(&real_root)) {
            Ok(f) => f,
            Err(_) => {
                return ProjectLintResult {
                    ok: true,
                    ..Default::default()
                }
            }
        }
    };

    let lint_config = match req.config {
        Some(val) => load_project_lint_config_from_value(val),
        None => load_project_lint_config(&real_root),
    };
    let base_trusted = (req.config.is_none() && req.enforce_base_trust)
        .then(|| load_base_trusted_lint_overrides(&real_root, req.trust_base_ref));
    let lint_policy = lint_config.effective_policy(base_trusted.as_ref());

    let has_custom_files = req.files.is_some() && req.scope.is_none();
    let has_explicit_scope = req.scope.as_ref().is_some_and(|s| !s.is_full_repo());
    let allowed_files: Vec<String> = raw_files
        .into_iter()
        .filter(|p| is_canonical_repo_path(p) && !is_secret_path(p) && policy.allows(p))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let allowed_set: HashSet<String> = allowed_files.iter().cloned().collect();
    // A caller may narrow `files` to the report scope. Use the full index for lookups.
    let artifact_index_files = req.scope.as_ref().map_or_else(
        || allowed_files.clone(),
        |scope| scope.allowed_files().to_vec(),
    );

    let mut include_fixtures = false;
    if let Some(pp) = req.prompt_paths {
        include_fixtures |= pp
            .iter()
            .any(|p| is_fixture_dir(p.strip_prefix("./").unwrap_or(p)));
    }
    if let Some(tp) = req.test_paths {
        include_fixtures |= tp
            .iter()
            .any(|p| is_fixture_dir(p.strip_prefix("./").unwrap_or(p)));
    }
    if has_explicit_scope {
        if let Some(ref sc) = req.scope {
            include_fixtures |= sc
                .direct_files()
                .iter()
                .chain(sc.deleted_or_renamed_old_paths().iter())
                .any(|p| is_fixture_dir(p));
        }
    }
    let scoped_files: Vec<String> = if include_fixtures {
        allowed_files.clone()
    } else {
        allowed_files
            .iter()
            .filter(|p| !is_fixture_dir(p))
            .cloned()
            .collect()
    };
    let scoped_set: HashSet<String> = scoped_files.iter().cloned().collect();

    let all_prompts: Vec<String> = scoped_files
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    let all_prompt_set: HashSet<&str> = all_prompts.iter().map(String::as_str).collect();
    let header_candidate_paths: Vec<String> =
        discover_header_candidates(&real_root, &scoped_files, &scoped_set, !has_custom_files);
    let scope_direct_files: HashSet<String> = req
        .scope
        .as_ref()
        .map(|s| s.direct_files().clone())
        .unwrap_or_default();

    let mut fallback_caches = ScopeCaches::default();
    let scope_prompts_owned: Vec<String> = req
        .scope
        .as_ref()
        .map(|s| {
            s.prompts()
                .iter()
                .filter(|p| scoped_set.contains(p.as_str()) && p.ends_with(".prompt.md"))
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .unwrap_or_default();
    let scope_code_set: HashSet<String> = req
        .scope
        .as_ref()
        .map(|s| s.code_files().clone())
        .unwrap_or_default();
    let scope_stories: Vec<String> = req
        .scope
        .as_ref()
        .map(|s| {
            s.stories()
                .iter()
                .filter(|p| scoped_set.contains(p.as_str()) && is_lintable_story_path(p))
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .unwrap_or_default();
    let scope_deleted_prompts: Vec<String> = req
        .scope
        .as_ref()
        .map(|s| {
            s.deleted_or_renamed_old_paths()
                .iter()
                .filter(|p| p.ends_with(".prompt.md"))
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    let scope_scenarios: Vec<String> = req
        .scope
        .as_ref()
        .map(|s| {
            s.scenarios()
                .iter()
                .filter(|p| scoped_set.contains(p.as_str()))
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .unwrap_or_default();
    let scope_product_plan = req.scope.as_ref().is_some_and(|s| s.product_plan());
    let is_diff_scope = req.scope.as_ref().is_some_and(|s| s.mode() == "diff");
    let sparse_exclusions: Option<BTreeSet<String>> = req.scope.as_ref().map(|scope| {
        scope
            .sparse_exclusions()
            .iter()
            .filter(|path| policy.allows(path))
            .cloned()
            .collect()
    });
    let caches: &mut ScopeCaches = match req.scope.as_deref_mut() {
        Some(sc) => sc.caches_mut(),
        None => &mut fallback_caches,
    };

    let mut raw_findings: Vec<RawFinding> = Vec::new();
    raw_findings.extend(lint_config.json_errors().iter().cloned());
    raw_findings.extend(lint_config.config_errors().iter().cloned());

    let mut broken_header_candidates: Vec<(String, usize, String)> = Vec::new();
    let mut owners_by_code: HashMap<String, Vec<String>> = HashMap::new();
    let excluded_owner = |path: &str| {
        path.ends_with(".prompt.md")
            && is_canonical_repo_path(path)
            && !is_secret_path(path)
            && sparse_exclusions
                .as_ref()
                .is_some_and(|paths| paths.contains(path))
    };
    for code_path in &header_candidate_paths {
        let Some(head) = caches.get_head(&real_root, code_path) else {
            continue;
        };
        let entries = header_entries(&head);
        if !entries.is_empty() {
            let mut prompts_for_code = Vec::with_capacity(entries.len());
            for entry in entries {
                let p = entry.prompt();
                if !allowed_set.contains(p) && !excluded_owner(p) {
                    broken_header_candidates.push((code_path.clone(), entry.line(), p.to_string()));
                }
                prompts_for_code.push(p.to_string());
            }
            prompts_for_code.sort();
            prompts_for_code.dedup();
            owners_by_code.insert(code_path.clone(), prompts_for_code);
        }
    }
    let is_legacy_scoped =
        !has_explicit_scope && (req.prompt_paths.is_some() || req.test_paths.is_some());
    let is_reporting_scoped = has_explicit_scope || is_legacy_scoped;

    let target_prompts: Vec<String> = if has_explicit_scope {
        scope_prompts_owned
    } else if let Some(pp) = req.prompt_paths {
        pp.iter()
            .map(|p| p.strip_prefix("./").unwrap_or(p))
            .filter(|p| scoped_set.contains(*p) && p.ends_with(".prompt.md"))
            .map(String::from)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    } else {
        all_prompts.clone()
    };
    let target_prompt_set: HashSet<String> = target_prompts.iter().cloned().collect();

    let report_code_set: Option<HashSet<String>> = if has_explicit_scope {
        let mut combined = scope_code_set;
        for df in &scope_direct_files {
            if is_eligible_production_code_file(df) {
                combined.insert(df.clone());
            }
        }
        Some(combined)
    } else if is_legacy_scoped {
        Some(
            header_candidate_paths
                .iter()
                .filter(|p| {
                    owners_by_code
                        .get(*p)
                        .is_some_and(|os| os.iter().any(|o| target_prompt_set.contains(o)))
                })
                .cloned()
                .collect(),
        )
    } else {
        None
    };

    for (code_path, line, prompt) in broken_header_candidates {
        if let Some(ref set) = report_code_set {
            if !set.contains(&code_path) {
                continue;
            }
        }
        raw_findings.push(RawFinding::new(
            &code_path,
            line,
            1,
            "broken-prompt-header",
            "prompt ownership",
            "error",
            format_teaching_detail(
                &format!(
                    "Prompt header in {code_path} references \"{prompt}\", which does not exist as a Git-visible file"
                ),
                &format!(
                    "Update the `Prompt:` / `Generated from` header in {code_path}:{line} to an existing .prompt.md path or remove it"
                ),
                "pdd lint",
            ),
            None,
        ));
    }

    for (dup_path, owners) in &owners_by_code {
        let owners: Vec<&str> = owners
            .iter()
            .map(String::as_str)
            .filter(|owner| all_prompt_set.contains(owner) || excluded_owner(owner))
            .collect();
        if owners.len() < 2 {
            continue;
        }
        if let Some(ref set) = report_code_set {
            if !set.contains(dup_path) {
                continue;
            }
        }
        raw_findings.push(RawFinding::new(
            dup_path,
            1,
            2,
            "duplicate-owner",
            "prompt ownership",
            "warn",
            format_teaching_detail(
                &format!(
                    "{dup_path} is explicitly owned by {} prompts ({}); one prompt should own each file",
                    owners.len(),
                    owners.join(", ")
                ),
                &format!(
                    "Keep a single owning prompt for {dup_path} by removing duplicate Prompt headers"
                ),
                "pdd lint",
            ),
            None,
        ));
    }

    if !target_prompts.is_empty() {
        raw_findings.extend(collect_prompt_dependency_findings_with_options(
            &target_prompts,
            &allowed_files,
            |p| caches.get_prompt(&real_root, p),
            Some(&real_root),
            lint_policy.allowed_external_link_prefixes(),
            sparse_exclusions.as_ref(),
        ));
    }

    let mut prompt_metrics = Vec::new();
    for prompt_path in &target_prompts {
        match read_safe_utf8_detailed(&real_root, prompt_path) {
            DetailedUtf8::NotUtf8 => {
                raw_findings.push(RawFinding::new(
                    prompt_path,
                    1,
                    0,
                    "file-not-utf8",
                    "encoding",
                    "error",
                    format_teaching_detail(
                        &format!("{prompt_path} is not valid UTF-8 text (contains NUL bytes or UTF-16 encoding)"),
                        &format!("Re-save {prompt_path} as UTF-8 without NUL bytes"),
                        "pdd lint",
                    ),
                    None,
                ));
                continue;
            }
            DetailedUtf8::Unreadable => continue,
            DetailedUtf8::Ok(content) => {
                let lines = count_file_lines(&content);
                prompt_metrics.push(PromptMetrics {
                    path: prompt_path.clone(),
                    bytes: content.len(),
                    lines,
                });
                raw_findings.extend(collect_conflict_marker_findings(&content, prompt_path));
                raw_findings.extend(collect_markdown_integrity_findings(&content, prompt_path));
            }
        }
    }
    let native_artifact_enabled = !lint_policy.disabled.contains(NATIVE_ONLY_STALE_PATH)
        && lint_policy
            .severities
            .get(NATIVE_ONLY_STALE_PATH)
            .is_none_or(|severity| severity != "off");
    if native_artifact_enabled {
        raw_findings.extend(collect_native_only_stale_path_findings(
            &target_prompts,
            &artifact_index_files,
            &real_root,
            lint_policy.allowed_external_link_prefixes(),
            |path| !policy.allows(path) || is_secret_path(path) || lint_policy.ignores(path),
            |path| caches.get_prompt(&real_root, path),
        ));
    }

    let target_stories: Vec<String> = if has_explicit_scope {
        scope_stories
    } else {
        resolve_target_stories(
            &real_root,
            &scoped_files,
            &scoped_set,
            req.prompt_paths,
            req.test_paths,
            &target_prompts,
        )
    };
    let all_stories: Vec<_> = scoped_files
        .iter()
        .filter(|path| is_lintable_story_path(path))
        .cloned()
        .collect();
    let matching = match_tests_for_lint(&all_stories, &scoped_files);
    let paired_stories: HashSet<_> = matching
        .tests()
        .iter()
        .filter_map(|test| {
            let story = test.story_path()?;
            let native_case = caches
                .get_full(&real_root, test.path())
                .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
                .is_some_and(|doc| {
                    doc.get("cases").is_some_and(Value::is_array)
                        || doc["schema_version"]
                            .as_str()
                            .is_some_and(|schema| schema.starts_with("pdd.native-cases."))
                });
            (!native_case).then_some(story)
        })
        .collect();
    for story_path in &target_stories {
        match read_safe_utf8_detailed(&real_root, story_path) {
            DetailedUtf8::NotUtf8 => {
                raw_findings.push(RawFinding::new(
                    story_path,
                    1,
                    0,
                    "file-not-utf8",
                    "encoding",
                    "error",
                    format_teaching_detail(
                        &format!("{story_path} is not valid UTF-8 text (contains NUL bytes or UTF-16 encoding)"),
                        &format!("Re-save {story_path} as UTF-8 without NUL bytes"),
                        "pdd lint",
                    ),
                    None,
                ));
                continue;
            }
            DetailedUtf8::Unreadable => {
                if fs::symlink_metadata(real_root.join(story_path))
                    .is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound)
                {
                    raw_findings.push(RawFinding::with_fix(
                        story_path,
                        1,
                        0,
                        "source-missing",
                        "Story source",
                        "error",
                        "Story file is missing from the working tree.",
                        "Restore the Story or update its references",
                    ));
                }
            }
            DetailedUtf8::Ok(content) => {
                raw_findings.extend(collect_conflict_marker_findings(&content, story_path));
                raw_findings.extend(collect_markdown_integrity_findings(&content, story_path));
                if paired_stories.contains(story_path.as_str()) {
                    let linted = lint_story(&content, story_path, true);
                    raw_findings.extend(linted.problems().iter().map(|problem| {
                        RawFinding::with_fix(
                            story_path,
                            problem.line(),
                            10,
                            problem.code(),
                            "Story hygiene",
                            problem.severity(),
                            problem.message(),
                            problem.fix(),
                        )
                    }));
                }
            }
        }
    }

    let target_scenarios: Vec<String> = if has_explicit_scope {
        scope_scenarios
    } else if let Some(tp) = req.test_paths {
        tp.iter()
            .map(|p| p.strip_prefix("./").unwrap_or(p))
            .filter(|p| scoped_set.contains(*p) && is_candidate_scenario_json(p))
            .map(String::from)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    } else if is_legacy_scoped {
        scoped_files
            .iter()
            .filter(|p| is_candidate_scenario_json(p))
            .filter(|sc| {
                let Some(raw) = caches.get_full(&real_root, sc) else {
                    return false;
                };
                serde_json::from_str::<Value>(&raw).ok().is_some_and(|doc| {
                    scenario_prompt_refs(&doc)
                        .iter()
                        .any(|r| target_prompt_set.contains(r))
                })
            })
            .cloned()
            .collect()
    } else {
        scoped_files
            .iter()
            .filter(|p| is_candidate_scenario_json(p))
            .cloned()
            .collect()
    };

    for sc in &target_scenarios {
        if !is_candidate_scenario_json(sc) {
            continue;
        }
        let Some(raw) = caches.get_full(&real_root, sc) else {
            continue;
        };
        if serde_json::from_str::<Value>(&raw).is_err() {
            raw_findings.push(RawFinding::new(
                sc,
                1,
                0,
                "invalid-json",
                "json syntax",
                "error",
                format_teaching_detail(
                    &format!("{sc} contains invalid JSON"),
                    &format!("Repair the JSON syntax in {sc}"),
                    "pdd lint",
                ),
                None,
            ));
        }
    }

    let mut svg_stats = SvgLayoutStats::default();
    if include_svg {
        let target_drawings: Vec<String> = scoped_files
            .iter()
            .filter(|path| {
                path.to_ascii_lowercase().ends_with(".ui.svg")
                    && ((!has_explicit_scope && !is_legacy_scoped)
                        || scope_direct_files.contains(*path))
            })
            .cloned()
            .collect();
        for f in collect_svg_layout_findings_with_drawings(
            &SvgLayoutRequest {
                root: &real_root,
                files: &allowed_files,
                prompt_paths: Some(&target_prompts),
                skip_missing_drawing: true,
            },
            &target_drawings,
            None,
            Some(&mut svg_stats),
        ) {
            let (file_path, line, order, code, category, default_severity, detail, fix) =
                f.into_parts();
            raw_findings.push(RawFinding::with_fix(
                file_path,
                line,
                order,
                code,
                category,
                default_severity,
                detail,
                fix,
            ));
        }
    }

    if !target_prompt_set.is_empty() || (req.test_paths.is_some() && req.prompt_paths.is_none()) {
        let mut ui_report_prompts = target_prompt_set.clone();
        if req.test_paths.is_some() && req.prompt_paths.is_none() && !has_explicit_scope {
            for scenario in &target_scenarios {
                if let Some(doc) = caches
                    .get_full(&real_root, scenario)
                    .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
                {
                    ui_report_prompts.extend(scenario_prompt_refs(&doc));
                }
            }
        }
        let ui_prompt_texts: std::collections::BTreeMap<_, _> = artifact_index_files
            .iter()
            .filter(|path| {
                path.ends_with(".prompt.md") && !ui_screen_connectivity::is_excluded_ui_path(path)
            })
            .filter_map(|path| Some((path.clone(), caches.get_prompt(&real_root, path)?)))
            .collect();
        let project_entry = match req.config {
            Some(config) => resolve_project_entry(Some(&config.to_string()), None),
            None => resolve_project_entry_in_dir(&real_root),
        };
        let mut entry_set: BTreeSet<String> = project_entry.entry.into_iter().collect();
        entry_set.extend(lint_config.ui_entry_paths().iter().cloned());
        let entry_paths: Vec<String> = entry_set.into_iter().collect();
        let surface_roots: Vec<String> = lint_config.ui_surface_roots().iter().cloned().collect();
        let connectivity = ui_screen_connectivity::check_ui_screen_connectivity(
            &ui_prompt_texts,
            &entry_paths,
            &surface_roots,
            &ui_report_prompts,
        );
        raw_findings.extend(connectivity.findings);
        raw_findings.extend(ui_fresh_open::collect_ui_fresh_open_findings(
            &artifact_index_files,
            &ui_report_prompts,
            &ui_prompt_texts,
            &connectivity.surfaces,
            &entry_paths,
            |path| caches.get_full(&real_root, path),
        ));
    }

    let mut product_prompt_match_set = target_prompt_set.clone();
    product_prompt_match_set.extend(scope_deleted_prompts.iter().cloned());
    let run_product_audit = if has_explicit_scope {
        scope_product_plan || !target_prompts.is_empty() || !scope_deleted_prompts.is_empty()
    } else {
        req.test_paths.is_none()
    };
    if run_product_audit && scoped_set.contains("product/plan.md") {
        if let Some(plan_text) =
            read_safe_utf8(&real_root, "product/plan.md", DEFAULT_MAX_FILE_BYTES)
        {
            if !plan_text.trim().is_empty() {
                let filter_plan_by_prompt = if has_explicit_scope {
                    !scope_product_plan
                } else {
                    is_reporting_scoped
                };
                let filter_prompt_boundary_by_prompt = if has_explicit_scope {
                    is_diff_scope || !scope_product_plan
                } else {
                    is_reporting_scoped
                };
                let texts: HashMap<String, String> = scoped_files
                    .iter()
                    .filter(|p| is_boundary_graph_input(p))
                    .filter_map(|p| Some((p.clone(), caches.get_prompt(&real_root, p)?)))
                    .collect();
                let read_input = |p: &str| texts.get(p).cloned();
                let existing_stories: Vec<String> = match existing_stories_override {
                    Some(stories) => stories.to_vec(),
                    None => artifact_index_files
                        .iter()
                        .filter(|p| is_lintable_story_path(p))
                        .cloned()
                        .collect(),
                };
                raw_findings.extend(collect_contract_and_slice_findings_with_stories(
                    &scoped_files,
                    &existing_stories,
                    |p| caches.get_full(&real_root, p),
                ));
                for item in collect_product_boundary_findings(&scoped_files, &read_input) {
                    let filter_this = if item.raw.file_path() == PLAN_PATH {
                        filter_plan_by_prompt
                    } else {
                        filter_prompt_boundary_by_prompt
                    };
                    if !filter_this
                        || item
                            .related_prompts
                            .iter()
                            .any(|p| product_prompt_match_set.contains(p))
                    {
                        raw_findings.push(item.raw);
                    }
                }
                for item in collect_plan_missing_prompt_findings(&plan_text, &scoped_set) {
                    if !filter_plan_by_prompt
                        || item
                            .related_prompts
                            .iter()
                            .any(|p| product_prompt_match_set.contains(p))
                    {
                        raw_findings.push(item.raw);
                    }
                }
            }
        }
    }

    raw_findings.sort_by(|a, b| {
        js_locale_cmp(&a.file_path, &b.file_path)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.order.cmp(&b.order))
            .then_with(|| js_locale_cmp(&a.code, &b.code))
    });

    let mut infos = Vec::new();
    let mut warnings = Vec::new();
    let mut errors = Vec::new();
    let mut findings = Vec::new();
    let mut seen = HashSet::new();
    for item in raw_findings {
        let non_suppress = is_non_suppressible_config_code(&item.code)
            || (item.code == "invalid-json"
                && (item.file_path == "pdd.json" || item.file_path == "pdd-source.json"));
        if !non_suppress
            && (lint_policy.disabled.contains(&item.code) || lint_policy.ignores(&item.file_path))
        {
            continue;
        }
        let severity = if non_suppress {
            item.default_severity.clone()
        } else {
            lint_policy
                .severities
                .get(&item.code)
                .cloned()
                .unwrap_or_else(|| item.default_severity.clone())
        };
        if severity == "off" {
            continue;
        }
        let spec = DiagnosticSpec {
            category: &item.category,
            file_path: &item.file_path,
            line: item.line,
            code: &item.code,
            detail: &item.detail,
            fix: item.fix.as_deref(),
            rerun: item.rerun.as_deref(),
        };
        let formatted = format_diagnostic_line(&spec, &severity);
        if !seen.insert(formatted.clone()) {
            continue;
        }
        findings.push(LintFinding {
            path: item.file_path,
            line: item.line,
            code: item.code,
            category: item.category,
            severity: severity.clone(),
            message: item.detail,
            formatted: formatted.clone(),
        });
        if severity == "error" {
            errors.push(formatted);
        } else if severity == "info" {
            infos.push(formatted);
        } else {
            warnings.push(formatted);
        }
    }

    let scenario_count = target_scenarios
        .iter()
        .filter(|sc| {
            is_candidate_scenario_json(sc)
                && caches
                    .get_full(&real_root, sc)
                    .as_deref()
                    .is_some_and(looks_like_pdd_scenario_text)
        })
        .count();
    let counts = ProjectLintCounts {
        prompts: target_prompts.len(),
        stories: target_stories.len(),
        tests: scenario_count,
        drawings: svg_stats.drawings,
        scenarios: scenario_count,
    };

    ProjectLintResult {
        ok: errors.is_empty(),
        configured: lint_config.is_configured(),
        infos,
        warnings,
        errors,
        findings,
        notes: lint_config.notes().to_vec(),
        policy: lint_policy,
        counts,
        prompt_metrics,
    }
}

fn js_locale_weight(ch: char) -> (u8, u32, u8) {
    match ch {
        '_' => (1, 1, 0),
        '-' => (1, 2, 0),
        '.' => (1, 3, 0),
        '/' => (1, 4, 0),
        '0'..='9' => (2, ch as u32, 0),
        'a'..='z' => (3, ch as u32, 0),
        'A'..='Z' => (3, ch.to_ascii_lowercase() as u32, 1),
        _ => (4, ch as u32, 0),
    }
}

pub fn js_locale_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    let mut tie = Ordering::Equal;
    let mut ia = a.chars();
    let mut ib = b.chars();
    loop {
        match (ia.next(), ib.next()) {
            (Some(ca), Some(cb)) => {
                let (ga, pa, sa) = js_locale_weight(ca);
                let (gb, pb, sb) = js_locale_weight(cb);
                let prim = (ga, pa).cmp(&(gb, pb));
                if prim != Ordering::Equal {
                    return prim;
                }
                if tie == Ordering::Equal && sa != sb {
                    tie = sa.cmp(&sb);
                }
            }
            (None, None) => return tie,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
        }
    }
}

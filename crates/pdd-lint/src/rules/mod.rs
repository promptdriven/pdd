pub mod boundary_rules;
pub mod config;
pub mod diff_spotlight;
pub mod native_artifact;
mod prompt_health;
pub mod prompt_rules;
pub mod scenario_compile_lint;
pub mod scope;

use crate::plan_audit::audit_product_plan;
use crate::rules::boundary_rules::{
    collect_product_boundary_findings, collect_world_key_findings, is_boundary_graph_input,
};
use crate::rules::config::{
    load_base_trusted_lint_overrides, load_project_lint_config,
    load_project_lint_config_from_value, LintPolicy,
};
use crate::rules::native_artifact::{
    collect_native_only_stale_path_findings, NATIVE_ONLY_STALE_PATH,
};
use crate::rules::prompt_health::PromptHealth;
use crate::rules::prompt_rules::{
    collect_conflict_marker_findings, collect_markdown_integrity_findings,
    collect_prompt_dependency_findings_with_root, collect_prompt_structure_findings,
};
use crate::rules::scenario_compile_lint::collect_scenario_compile_findings;
use crate::rules::scope::{
    extract_bound_modules, is_app_map_path, is_eligible_production_code_file, is_example_dir,
    is_fixture_dir, scenario_prompt_refs, LintScope, ScopeCaches,
};
use crate::story::{
    collect_story_unbound_criteria_findings, is_candidate_scenario_json, is_lintable_story_path,
    lint_story_with_options,
};
use crate::ui::{collect_svg_layout_findings, SvgLayoutRequest, SvgLayoutStats};
use pdd_core::graph::product::WORLD_PATH;
use pdd_core::ownership::{
    find_test_prompt_violations_with_files, header_entries, is_test_owned_path,
};
use pdd_core::prompt_meta::count_file_lines;
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::fs_safe::{read_regular_bytes, read_safe_utf8, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, git_files, split_null_tokens, walk_workspace_files};
use pdd_infra::path::{is_canonical_repo_path, is_secret_path, posix_basename};
use pdd_infra::redact::{format_diagnostic_line, format_teaching_detail, DiagnosticSpec};
use pdd_infra::test_paths::looks_like_pdd_scenario_text;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

fn is_non_suppressible_config_code(code: &str) -> bool {
    matches!(code, "lint-config-invalid" | "lint-config-untrusted")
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

fn build_paired_story_set<F>(scoped_files: &[String], mut read_file: F) -> HashSet<String>
where
    F: FnMut(&str) -> Option<String>,
{
    let mut by_stem: HashMap<String, Vec<String>> = HashMap::new();
    for rel in scoped_files {
        if !is_lintable_story_path(rel) {
            continue;
        }
        let base = posix_basename(rel);
        let stem = if base.len() >= 3 && base[base.len() - 3..].eq_ignore_ascii_case(".md") {
            &base[..base.len() - 3]
        } else {
            base
        };
        by_stem
            .entry(stem.to_string())
            .or_default()
            .push(rel.clone());
    }
    let mut paired: HashSet<String> = HashSet::new();
    for sc in scoped_files
        .iter()
        .filter(|p| is_candidate_scenario_json(p))
    {
        let file_name = posix_basename(sc);
        if matches!(
            file_name.to_ascii_lowercase().as_str(),
            "package.json"
                | "package-lock.json"
                | "tsconfig.json"
                | "jsconfig.json"
                | "pdd.json"
                | "pdd-bindings.json"
                | "app-map.json"
                | "composer.json"
                | "manifest.json"
        ) {
            continue;
        }
        let base = if file_name.len() >= 5
            && file_name[file_name.len() - 5..].eq_ignore_ascii_case(".json")
        {
            &file_name[..file_name.len() - 5]
        } else {
            file_name
        };
        if base == "cases" || base.ends_with("-cases") {
            continue;
        }
        let doc: Option<Value> = read_file(sc).and_then(|raw| serde_json::from_str(&raw).ok());
        if let Some(ref d) = doc {
            if d.get("cases").is_some_and(Value::is_array)
                || d.get("schema_version")
                    .and_then(Value::as_str)
                    .is_some_and(|s| s.starts_with("pdd.native-cases."))
            {
                continue;
            }
            if let Some(sp) = d
                .get("story_path")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                paired.insert(sp.strip_prefix("./").unwrap_or(sp).to_string());
                continue;
            }
        }
        let mut owners: Vec<&str> = Vec::new();
        if by_stem.contains_key(base) {
            owners.push(base);
        }
        let mut end = base.len();
        while let Some(at) = base[..end].rfind('.') {
            if at == 0 {
                break;
            }
            let cand = &base[..at];
            if by_stem.contains_key(cand) {
                owners.push(cand);
            }
            end = at;
        }
        if owners.len() == 1 {
            if let Some(list) = by_stem.get(owners[0]) {
                if list.len() == 1 {
                    paired.insert(list[0].clone());
                }
            }
        }
    }
    paired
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
    pub require_full_story_criteria: bool,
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
    let mut by_stem: HashMap<String, Vec<String>> = HashMap::new();
    for f in scoped_files {
        if !is_lintable_story_path(f) {
            continue;
        }
        let base = posix_basename(f);
        let stem = if base.len() >= 3 && base[base.len() - 3..].eq_ignore_ascii_case(".md") {
            &base[..base.len() - 3]
        } else {
            base
        };
        by_stem.entry(stem.to_string()).or_default().push(f.clone());
    }
    let infer_story = |doc: &Value, scenario_path: &str| -> Option<String> {
        let obj = doc.as_object()?;
        if let Some(sp) = obj
            .get("story_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            return Some(sp.strip_prefix("./").unwrap_or(sp).to_string());
        }
        let base_name = posix_basename(scenario_path);
        let base = base_name.strip_suffix(".json").unwrap_or(base_name);
        let mut owners = Vec::new();
        if by_stem.contains_key(base) {
            owners.push(base);
        }
        let mut slice = base;
        while let Some(at) = slice.rfind('.') {
            if at == 0 {
                break;
            }
            slice = &slice[..at];
            if by_stem.contains_key(slice) {
                owners.push(slice);
            }
        }
        if owners.len() == 1 && by_stem[owners[0]].len() == 1 {
            Some(by_stem[owners[0]][0].clone())
        } else {
            None
        }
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
                        if let Some(s) = infer_story(&doc, t_path) {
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
                    if let Some(s) = infer_story(&doc, sc) {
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
    mut req: ProjectLintRequest<'_>,
    include_svg: bool,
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
    let prompt_health_limits = base_trusted
        .as_ref()
        .map_or_else(|| lint_config.prompt_health(), |base| base.prompt_health());

    let has_custom_files = req.files.is_some() && req.scope.is_none();
    let has_explicit_scope = req.scope.as_ref().is_some_and(|s| !s.is_full_repo());
    let allowed_files: Vec<String> = raw_files
        .into_iter()
        .filter(|p| is_canonical_repo_path(p) && !is_secret_path(p) && policy.allows(p))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let allowed_set: HashSet<String> = allowed_files.iter().cloned().collect();
    // Existence checks use the full repository index the scope already resolved, even
    // when a caller narrows `files` to the diff/report subset.
    let artifact_index_files: Vec<String> = match req.scope.as_ref() {
        Some(scope) => scope.allowed_files().to_vec(),
        None => allowed_files.clone(),
    };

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
    let scope_app_maps: Vec<String> = req
        .scope
        .as_ref()
        .map(|s| {
            s.app_maps()
                .iter()
                .filter(|p| scoped_set.contains(p.as_str()))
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
    let caches: &mut ScopeCaches = match req.scope.as_deref_mut() {
        Some(sc) => sc.caches_mut(),
        None => &mut fallback_caches,
    };

    let mut raw_findings: Vec<RawFinding> = Vec::new();
    raw_findings.extend(lint_config.json_errors().iter().cloned());
    raw_findings.extend(lint_config.config_errors().iter().cloned());
    raw_findings.extend(lint_config.version_findings().iter().cloned());
    if !lint_policy.untrusted.is_empty() {
        raw_findings.push(RawFinding::new(
            "pdd.json",
            1,
            0,
            "lint-config-untrusted",
            "lint config",
            "warn",
            format_teaching_detail(
                &format!(
                    "Working-tree/branch lint overrides ({}) are not yet trusted on merge base and were ignored",
                    lint_policy.untrusted.join(", ")
                ),
                "Fix the underlying lint errors instead of disabling or weakening lint rules in pdd.json",
                "pdd prove",
            ),
            None,
        ));
    }

    let raw_bindings = if scoped_set.contains("pdd-bindings.json") {
        caches.get_full(&real_root, "pdd-bindings.json")
    } else {
        None
    };
    if let Some(ref rb) = raw_bindings {
        if (!has_explicit_scope || scope_direct_files.contains("pdd-bindings.json"))
            && serde_json::from_str::<Value>(rb).is_err()
        {
            raw_findings.push(RawFinding::new(
                "pdd-bindings.json",
                1,
                0,
                "invalid-json",
                "json syntax",
                "error",
                format_teaching_detail(
                    "pdd-bindings.json contains invalid JSON",
                    "Repair the JSON syntax in pdd-bindings.json",
                    "pdd lint",
                ),
                None,
            ));
        }
    }
    let header_cand_set: HashSet<&str> =
        header_candidate_paths.iter().map(String::as_str).collect();
    let bound_entries = extract_bound_modules(raw_bindings.as_deref());
    let mut bound_by_module: HashMap<String, Vec<String>> = HashMap::new();
    let mut extra_bound_set: BTreeSet<String> = BTreeSet::new();
    for entry in bound_entries {
        let mod_path = entry.module().to_string();
        if !entry.prompt().is_empty() {
            bound_by_module
                .entry(mod_path.clone())
                .or_default()
                .push(entry.prompt().to_string());
        }
        if scoped_set.contains(&mod_path)
            && !is_test_owned_path(&mod_path)
            && !mod_path.ends_with(".prompt.md")
            && !header_cand_set.contains(mod_path.as_str())
        {
            extra_bound_set.insert(mod_path);
        }
    }
    let extra_bound_paths: Vec<String> = extra_bound_set.into_iter().collect();

    let mut broken_header_candidates: Vec<(String, usize, String)> = Vec::new();
    let mut header_prompts_by_code: HashMap<String, Vec<String>> = HashMap::new();
    for code_path in &header_candidate_paths {
        let Some(head) = caches.get_head(&real_root, code_path) else {
            continue;
        };
        let entries = header_entries(&head);
        if !entries.is_empty() {
            let mut prompts_for_code = Vec::with_capacity(entries.len());
            for entry in entries {
                let p = entry.prompt();
                if !allowed_set.contains(p) {
                    let line = head
                        .lines()
                        .position(|l| l.contains(p))
                        .map_or(1, |idx| idx + 1);
                    broken_header_candidates.push((code_path.clone(), line, p.to_string()));
                }
                prompts_for_code.push(p.to_string());
            }
            header_prompts_by_code.insert(code_path.clone(), prompts_for_code);
        }
    }
    for code_path in &extra_bound_paths {
        if let Some(head) = caches.get_head(&real_root, code_path) {
            let entries = header_entries(&head);
            if !entries.is_empty() {
                header_prompts_by_code.insert(
                    code_path.clone(),
                    entries
                        .into_iter()
                        .map(|e| e.prompt().to_string())
                        .collect(),
                );
            }
        }
    }

    let ownership_paths: Vec<String> = if extra_bound_paths.is_empty() {
        header_candidate_paths.clone()
    } else {
        let mut all = header_candidate_paths.clone();
        all.extend(extra_bound_paths);
        all.sort();
        all
    };

    let mut owned_by_prompt: HashMap<String, Vec<String>> = HashMap::new();
    let mut owners_by_code: HashMap<String, Vec<String>> = HashMap::new();
    let mut duplicate_owner_rows: Vec<(String, Vec<String>)> = Vec::new();
    if !all_prompts.is_empty() && !ownership_paths.is_empty() {
        let mut seen_code = HashSet::new();
        for code_path in &ownership_paths {
            if !seen_code.insert(code_path.as_str()) {
                continue;
            }
            let mut owners = Vec::new();
            let mut seen_owners = HashSet::new();
            if let Some(b_owners) = bound_by_module.get(code_path) {
                for o in b_owners {
                    if seen_owners.insert(o.as_str()) {
                        owners.push(o.clone());
                    }
                }
            }
            if let Some(h_owners) = header_prompts_by_code.get(code_path) {
                for o in h_owners {
                    if seen_owners.insert(o.as_str()) {
                        owners.push(o.clone());
                    }
                }
            }
            if owners.is_empty() {
                continue;
            }
            for o in &owners {
                owned_by_prompt
                    .entry(o.clone())
                    .or_default()
                    .push(code_path.clone());
            }
            let valid_owners: Vec<String> = owners
                .iter()
                .filter(|o| all_prompt_set.contains(o.as_str()))
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            if valid_owners.len() >= 2 {
                duplicate_owner_rows.push((code_path.clone(), valid_owners));
            }
            owners_by_code.insert(code_path.clone(), owners);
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
            ownership_paths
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

    for (dup_path, owners) in duplicate_owner_rows {
        if let Some(ref set) = report_code_set {
            if !set.contains(&dup_path) && !owners.iter().any(|o| target_prompt_set.contains(o)) {
                continue;
            }
        }
        raw_findings.push(RawFinding::new(
            &dup_path,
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
                    "Keep a single owning prompt for {dup_path} by removing duplicate Prompt headers or pdd-bindings.json entries"
                ),
                "pdd lint",
            ),
            None,
        ));
    }

    let bindings_selected = scope_direct_files.contains("pdd-bindings.json");
    let claim_prompts = if bindings_selected
        || scope_direct_files
            .iter()
            .any(|path| is_test_owned_path(path))
    {
        &all_prompts
    } else {
        &target_prompts
    };
    if !claim_prompts.is_empty() {
        let check = find_test_prompt_violations_with_files(
            &real_root,
            claim_prompts,
            &[],
            true,
            Some(allowed_files.clone()),
        );
        for v in check.violations() {
            let prompt = v.prompt();
            let prompt_selected = target_prompt_set.contains(prompt);
            let finding = |path: &str, line, message, fix| {
                RawFinding::with_fix(
                    path,
                    line,
                    1,
                    "misplaced-test-prompt",
                    "prompt ownership",
                    "warn",
                    message,
                    fix,
                )
            };
            if v.kind() == "test-prompt-path" && prompt_selected {
                raw_findings.push(finding(
                    prompt,
                    1,
                    v.message().trim_start_matches("Error: ").to_owned(),
                    format!("Delete {prompt} and keep test assertions in native test files"),
                ));
            }
            let mut prose_targets = Vec::new();
            for claim in v.claims() {
                let test = claim.test_path();
                if let Some((path, line)) = claim.declaration() {
                    if lint_policy.ignores(test) {
                        continue;
                    }
                    if !prompt_selected
                        && !scope_direct_files.contains(test)
                        && !(bindings_selected && path == "pdd-bindings.json")
                    {
                        continue;
                    }
                    let fix = if path == test {
                        format!("Remove the prompt ownership header from {test}")
                    } else {
                        format!("Remove the binding for {test} and {prompt} from {path}")
                    };
                    raw_findings.push(finding(
                        path, line,
                        format!("{test} is claimed by {prompt}. Prompts own production modules, not test files."),
                        fix,
                    ));
                } else if prompt_selected {
                    prose_targets.push(test);
                }
            }
            if !prose_targets.is_empty() {
                let tests = prose_targets.join(", ");
                raw_findings.push(finding(
                    prompt,
                    1,
                    format!(
                        "{prompt} claims {tests}. Prompts own production modules, not test files."
                    ),
                    format!("Remove test-file ownership ({tests}) from {prompt}"),
                ));
            }
        }
    }
    if !target_prompts.is_empty() {
        raw_findings.extend(collect_prompt_dependency_findings_with_root(
            &target_prompts,
            &allowed_files,
            |p| caches.get_prompt(&real_root, p),
            Some(&real_root),
        ));
    }

    let mut prompt_health = PromptHealth::new(
        &target_prompts,
        &all_prompts,
        prompt_health_limits,
        |rule| {
            !lint_policy.disabled.contains(rule)
                && lint_policy
                    .severities
                    .get(rule)
                    .is_none_or(|sev| sev != "off")
        },
    );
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
                prompt_health.check_prompt(prompt_path, &content, lines, &mut raw_findings);
                raw_findings.extend(collect_conflict_marker_findings(&content, prompt_path));
                raw_findings.extend(collect_markdown_integrity_findings(&content, prompt_path));
                raw_findings.extend(collect_prompt_structure_findings(
                    &content,
                    prompt_path,
                    false,
                ));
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
            |path| !policy.allows(path) || is_secret_path(path) || lint_policy.ignores(path),
            |path| caches.get_prompt(&real_root, path),
        ));
    }
    raw_findings.extend(prompt_health.duplicate_findings(|path| {
        match read_safe_utf8_detailed(&real_root, path) {
            DetailedUtf8::Ok(content) => Some(content),
            _ => None,
        }
    }));

    let stories_with_scenarios =
        build_paired_story_set(&scoped_files, |p| caches.get_full(&real_root, p));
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
            DetailedUtf8::Unreadable => continue,
            DetailedUtf8::Ok(content) => {
                raw_findings.extend(collect_conflict_marker_findings(&content, story_path));
                raw_findings.extend(collect_markdown_integrity_findings(&content, story_path));
                let has_paired = stories_with_scenarios.contains(story_path);
                let linted = lint_story_with_options(&content, story_path, true, has_paired);
                for problem in linted.problems() {
                    let fix = if !problem.fix().is_empty() {
                        problem.fix().to_string()
                    } else {
                        format!(
                            "Update {story_path}:{} to satisfy Story hygiene rule \"{}\" (see `pdd help prompting`)",
                            problem.line(),
                            problem.code()
                        )
                    };
                    raw_findings.push(RawFinding::new(
                        story_path,
                        problem.line(),
                        10,
                        problem.code(),
                        "Story hygiene",
                        problem.severity(),
                        problem.message(),
                        Some(fix),
                    ));
                }
            }
        }
    }
    if !target_stories.is_empty() {
        let unbound = collect_story_unbound_criteria_findings(
            &target_stories,
            &scoped_files,
            |p| caches.get_full(&real_root, p),
            !req.require_full_story_criteria,
        );
        for item in unbound {
            raw_findings.push(RawFinding::new(
                item.file_path(),
                item.line(),
                item.order(),
                item.code(),
                item.category(),
                item.default_severity(),
                item.detail(),
                None,
            ));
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

    if !target_scenarios.is_empty() {
        raw_findings.extend(collect_scenario_compile_findings(
            &target_scenarios,
            &scoped_files,
            |p| caches.get_full(&real_root, p),
        ));
    }

    let mut app_map_candidates: BTreeSet<String> = if has_explicit_scope {
        scope_app_maps.into_iter().collect()
    } else if let Some(tp) = req.test_paths {
        tp.iter()
            .map(|p| p.strip_prefix("./").unwrap_or(p))
            .filter(|p| is_app_map_path(p) && scoped_set.contains(*p))
            .map(String::from)
            .collect()
    } else if is_legacy_scoped {
        BTreeSet::new()
    } else {
        scoped_files
            .iter()
            .filter(|p| is_app_map_path(p))
            .cloned()
            .collect()
    };
    for sc in &target_scenarios {
        if let Some(raw) = caches.get_full(&real_root, sc) {
            if let Ok(doc) = serde_json::from_str::<Value>(&raw) {
                if let Some(arr) = doc.get("app_maps").and_then(Value::as_array) {
                    for item in arr {
                        if let Some(m) = item.as_str() {
                            let norm = m.strip_prefix("./").unwrap_or(m);
                            if is_canonical_repo_path(norm) && scoped_set.contains(norm) {
                                app_map_candidates.insert(norm.to_string());
                            }
                        }
                    }
                }
            }
        }
    }
    for map_path in app_map_candidates
        .into_iter()
        .filter(|p| scoped_set.contains(p))
    {
        let Some(raw) = caches.get_full(&real_root, &map_path) else {
            continue;
        };
        if serde_json::from_str::<Value>(&raw).is_err() {
            raw_findings.push(RawFinding::new(
                &map_path,
                1,
                0,
                "invalid-json",
                "json syntax",
                "error",
                format_teaching_detail(
                    &format!("{map_path} contains invalid JSON"),
                    &format!("Repair the JSON syntax in {map_path}"),
                    "pdd lint",
                ),
                None,
            ));
        }
    }

    let mut svg_stats = SvgLayoutStats::default();
    if include_svg && !target_prompts.is_empty() {
        for f in collect_svg_layout_findings(
            &SvgLayoutRequest {
                root: &real_root,
                files: &allowed_files,
                prompt_paths: Some(&target_prompts),
                skip_missing_drawing: true,
            },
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
                let map_text = if scoped_set.contains("product/map.md") {
                    read_safe_utf8(&real_root, "product/map.md", DEFAULT_MAX_FILE_BYTES)
                        .unwrap_or_default()
                } else {
                    String::new()
                };
                let mentions_examples = map_text.to_ascii_lowercase().contains("examples")
                    || plan_text.to_ascii_lowercase().contains("examples");
                let prompt_files: Vec<(String, String)> = all_prompts
                    .iter()
                    .filter(|p| mentions_examples || !is_example_dir(p))
                    .filter_map(|p| Some((p.clone(), caches.get_prompt(&real_root, p)?)))
                    .collect();
                let filter_product_by_prompt = if has_explicit_scope {
                    !scope_product_plan
                } else {
                    is_reporting_scoped
                };
                let texts: HashMap<String, String> = scoped_files
                    .iter()
                    .filter(|p| is_boundary_graph_input(p))
                    .filter_map(|p| Some((p.clone(), caches.get_prompt(&real_root, p)?)))
                    .collect();
                let read_input = |p: &str| texts.get(p).cloned();
                for item in collect_product_boundary_findings(&scoped_files, &read_input) {
                    if !filter_product_by_prompt
                        || item
                            .related_prompts
                            .iter()
                            .any(|p| product_prompt_match_set.contains(p))
                    {
                        raw_findings.push(item.raw);
                    }
                }
                for item in audit_product_plan(&map_text, &plan_text, &prompt_files).findings() {
                    if !filter_product_by_prompt
                        || item
                            .related_prompts()
                            .iter()
                            .any(|p| product_prompt_match_set.contains(p))
                    {
                        raw_findings.push(RawFinding::new(
                            item.file_path(),
                            item.line(),
                            item.order(),
                            item.code(),
                            item.category(),
                            "warn",
                            item.detail(),
                            None,
                        ));
                    }
                }
            }
        }
    }

    if !target_scenarios.is_empty() && scoped_set.contains(WORLD_PATH) {
        if let Some(world_text) = caches.get_full(&real_root, WORLD_PATH) {
            let scenarios: Vec<(String, String)> = target_scenarios
                .iter()
                .filter_map(|sc| Some((sc.clone(), caches.get_full(&real_root, sc)?)))
                .collect();
            raw_findings.extend(collect_world_key_findings(
                &world_text,
                &scenarios,
                &mut |p| caches.get_full(&real_root, p),
            ));
        }
    }

    raw_findings.sort_by(|a, b| {
        js_locale_cmp(&a.file_path, &b.file_path)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.order.cmp(&b.order))
            .then_with(|| js_locale_cmp(&a.code, &b.code))
    });

    let mut warnings = Vec::new();
    let mut errors = Vec::new();
    let mut findings = Vec::new();
    let mut seen = HashSet::new();
    for item in raw_findings {
        let non_suppress = is_non_suppressible_config_code(&item.code)
            || (item.code == "invalid-json" && item.file_path == "pdd.json");
        let keep_despite_ignore_paths = item.file_path == "pdd.json"
            && matches!(
                item.code.as_str(),
                "cli-version-drift" | "invalid-cli-version-constraint"
            );
        if !non_suppress
            && (lint_policy.disabled.contains(&item.code)
                || (!keep_despite_ignore_paths && lint_policy.ignores(&item.file_path)))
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

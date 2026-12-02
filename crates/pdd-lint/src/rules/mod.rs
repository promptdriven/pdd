pub mod config;
pub mod diff_spotlight;
pub mod prompt_rules;
pub mod scenario_hygiene;
pub mod scope;
pub mod upstream_linters;

use crate::plan_audit::audit_product_plan;
use crate::rules::config::{
    load_base_trusted_lint_commands, load_base_trusted_lint_overrides, load_project_lint_config,
    load_project_lint_config_from_value, merge_base_trusted_policy, LintCommandSpec,
};
use crate::rules::prompt_rules::{
    collect_markdown_integrity_findings, collect_operations_table_integrity_findings,
    collect_prompt_dependency_findings_with_root, collect_prompt_structure_findings,
};
use crate::rules::scenario_hygiene::collect_scenario_hygiene_findings;
use crate::rules::scope::{
    extract_bound_modules, is_app_map_path, is_eligible_production_code_file, is_example_dir,
    is_fixture_dir, scenario_prompt_refs, LintScope, ScopeCaches,
};
use crate::story::{
    collect_story_unbound_criteria_findings, is_candidate_scenario_json, is_lintable_story_path,
    lint_story,
};
use crate::ui::app_map::collect_app_map_whole_event_ref_findings;
use pdd_core::ownership::{
    find_test_prompt_violations_with_files, header_entries, is_test_owned_path,
};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_files;
use pdd_infra::path::{is_canonical_repo_path, is_secret_path, posix_basename};
use pdd_infra::redact::{
    cause_text, format_diagnostic_line, format_teaching_detail, DiagnosticSpec,
};
use pdd_infra::subprocess::run_shell_command;
use pdd_infra::test_paths::looks_like_pdd_scenario_text;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

fn is_story_hard_error(code: &str) -> bool {
    code == "story-missing-criteria"
}

fn is_non_suppressible_config_code(code: &str) -> bool {
    matches!(code, "lint-config-invalid" | "lint-config-untrusted")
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

#[derive(Debug, Clone, Serialize)]
pub struct LintCommandResult {
    id: String,
    command: String,
    ok: bool,
    #[serde(rename = "exitCode")]
    exit_code: i32,
    signal: Option<String>,
    summary: String,
}

impl LintCommandResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn id(&self) -> &str {
        &self.id
    }
}

#[derive(Debug, Clone, Default)]
pub struct LintCommandsRun {
    ok: bool,
    results: Vec<LintCommandResult>,
    errors: Vec<String>,
}

impl LintCommandsRun {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn results(&self) -> &[LintCommandResult] {
        &self.results
    }

    pub fn errors(&self) -> &[String] {
        &self.errors
    }
}

pub fn run_configured_lint_commands(
    root: &Path,
    commands: &[LintCommandSpec],
    timeout_ms: u64,
    env: &BTreeMap<String, String>,
) -> LintCommandsRun {
    let mut results = Vec::new();
    let mut errors = Vec::new();
    if commands.is_empty() {
        return LintCommandsRun {
            ok: true,
            results,
            errors,
        };
    }
    for item in commands {
        let id = if item.id().is_empty() {
            "lint-command"
        } else {
            item.id()
        };
        let command = item.command().trim();
        if command.is_empty() {
            continue;
        }
        let proc = run_shell_command(command, root, env, timeout_ms, false);
        let exit_code = proc.exit_code().unwrap_or(1);
        let ok = proc.ok();
        let raw_summary = if !proc.stderr().is_empty() {
            proc.stderr()
        } else if !proc.stdout().is_empty() {
            proc.stdout()
        } else if let Some(err) = proc.spawn_error() {
            err
        } else {
            proc.signal().unwrap_or_default()
        };
        let summary =
            if proc.stderr().is_empty() && proc.stdout().is_empty() && proc.spawn_error().is_none()
            {
                proc.signal()
                    .map(|s| format!("signal {s}"))
                    .unwrap_or_default()
            } else {
                cause_text(raw_summary, &[])
            };
        results.push(LintCommandResult {
            id: id.to_string(),
            command: command.to_string(),
            ok,
            exit_code,
            signal: proc.signal().map(String::from),
            summary: summary.clone(),
        });
        if !ok {
            let exit_desc = match proc.signal() {
                Some(sig) => format!("signal {sig}"),
                None => format!("code {exit_code}"),
            };
            let suffix = if summary.is_empty() {
                String::new()
            } else {
                format!(": {summary}")
            };
            let detail = format_teaching_detail(
                &format!("Configured native linter \"{id}\" (`{command}`) exited with {exit_desc}{suffix}"),
                &format!("Fix the reported issues from `{command}`"),
                command,
            );
            errors.push(format!(
                "Error: native lint command: pdd.json:1 [lint-command-failed:{id}] {detail}"
            ));
        }
    }
    LintCommandsRun {
        ok: errors.is_empty(),
        results,
        errors,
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
    pub scenarios: usize,
}

#[derive(Debug, Clone, Default)]
pub struct ProjectLintResult {
    ok: bool,
    configured: bool,
    warnings: Vec<String>,
    errors: Vec<String>,
    findings: Vec<LintFinding>,
    commands: Vec<LintCommandSpec>,
    mutation_command: Option<String>,
    untrusted_config_overrides: Vec<String>,
    counts: ProjectLintCounts,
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

    pub fn commands(&self) -> &[LintCommandSpec] {
        &self.commands
    }

    pub fn mutation_command(&self) -> Option<&str> {
        self.mutation_command.as_deref()
    }

    pub fn untrusted_config_overrides(&self) -> &[String] {
        &self.untrusted_config_overrides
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

pub fn lint_repo_project(mut req: ProjectLintRequest<'_>) -> ProjectLintResult {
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
        match git_files(&real_root) {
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
    let mut effective_disabled = lint_config.disabled_rules().clone();
    let mut effective_severities = lint_config.rule_severities().clone();
    let mut effective_commands = lint_config.commands().to_vec();
    let mut effective_mutation = lint_config.mutation_command().map(String::from);
    let mut effective_scenario_config = lint_config.scenario_config();
    let mut untrusted_overrides = Vec::new();

    if req.config.is_none() && (req.enforce_base_trust || req.trust_base_ref.is_some()) {
        let base_trusted = load_base_trusted_lint_overrides(&real_root, req.trust_base_ref);
        let base_cmds = load_base_trusted_lint_commands(&real_root, req.trust_base_ref);
        let merged = merge_base_trusted_policy(&lint_config, &base_trusted, &base_cmds);
        effective_disabled = merged.disabled_rules;
        effective_severities = merged.rule_severities;
        effective_commands = merged.commands;
        effective_mutation = merged.mutation_command;
        effective_scenario_config = merged.scenario_config;
        untrusted_overrides = merged.untrusted_overrides;
    }

    let has_explicit_scope = req.scope.as_ref().is_some_and(|s| !s.is_full_repo());
    let allowed_files: Vec<String> = raw_files
        .into_iter()
        .filter(|p| is_canonical_repo_path(p) && !is_secret_path(p) && policy.allows(p))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let allowed_set: HashSet<String> = allowed_files.iter().cloned().collect();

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
    let prod_code_paths: Vec<String> = scoped_files
        .iter()
        .filter(|p| is_eligible_production_code_file(p))
        .cloned()
        .collect();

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

    let mut raw_findings: Vec<RawFinding> = lint_config.config_errors().to_vec();
    if !untrusted_overrides.is_empty() {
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
                    untrusted_overrides.join(", ")
                ),
                "Fix the underlying lint errors instead of disabling or weakening lint rules in pdd.json or rules/lint/*.json",
                "pdd lint --diff",
            ),
            None,
        ));
    }

    let raw_bindings = if scoped_set.contains("pdd-bindings.json") {
        caches.get_full(&real_root, "pdd-bindings.json")
    } else {
        None
    };
    let prod_code_set: HashSet<&str> = prod_code_paths.iter().map(String::as_str).collect();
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
            && !prod_code_set.contains(mod_path.as_str())
        {
            extra_bound_set.insert(mod_path);
        }
    }
    let extra_bound_paths: Vec<String> = extra_bound_set.into_iter().collect();

    let mut broken_header_candidates: Vec<(String, usize, String)> = Vec::new();
    let mut header_prompts_by_code: HashMap<String, Vec<String>> = HashMap::new();
    for code_path in &prod_code_paths {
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
        prod_code_paths.clone()
    } else {
        let mut all = prod_code_paths.clone();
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
        Some(scope_code_set)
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
                    "Update the `// Prompt:` / `// Generated from` header in {code_path}:{line} to an existing .prompt.md path or remove it"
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

    if !target_prompts.is_empty() {
        let check = find_test_prompt_violations_with_files(
            &real_root,
            &target_prompts,
            &[],
            true,
            Some(allowed_files.clone()),
        );
        for v in check.violations() {
            let trimmed_msg = v
                .message()
                .strip_prefix("Error:")
                .or_else(|| v.message().strip_prefix("error:"))
                .map(str::trim_start)
                .unwrap_or(v.message());
            let fix = if v.kind() == "test-prompt-path" {
                format!(
                    "Delete {} and keep test assertions in native test files",
                    v.prompt()
                )
            } else {
                format!(
                    "Remove test-file ownership ({}) from {}",
                    v.targets().join(", "),
                    v.prompt()
                )
            };
            raw_findings.push(RawFinding::new(
                v.prompt(),
                1,
                1,
                "misplaced-test-prompt",
                "prompt ownership",
                "warn",
                format!("{trimmed_msg} Prompts own production modules, not test files."),
                Some(fix),
            ));
        }
        raw_findings.extend(collect_prompt_dependency_findings_with_root(
            &target_prompts,
            &allowed_files,
            |p| caches.get_prompt(&real_root, p),
            Some(&real_root),
        ));
    }

    for prompt_path in &target_prompts {
        let Some(content) = caches.get_prompt(&real_root, prompt_path) else {
            continue;
        };
        let owned_paths = owned_by_prompt
            .get(prompt_path)
            .cloned()
            .unwrap_or_default();

        raw_findings.extend(collect_markdown_integrity_findings(&content, prompt_path));
        raw_findings.extend(collect_operations_table_integrity_findings(
            &content,
            prompt_path,
        ));
        raw_findings.extend(collect_prompt_structure_findings(
            &content,
            prompt_path,
            !owned_paths.is_empty(),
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
    for story_path in &target_stories {
        let Some(content) = caches.get_full(&real_root, story_path) else {
            continue;
        };
        raw_findings.extend(collect_markdown_integrity_findings(&content, story_path));
        let linted = lint_story(&content, story_path, true);
        for problem in linted.problems() {
            let sev = if is_story_hard_error(problem.code()) {
                "error"
            } else {
                "warn"
            };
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
                sev,
                problem.message(),
                Some(fix),
            ));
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
            .filter(|p| p.ends_with(".json") && scoped_set.contains(*p))
            .map(String::from)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    } else if req.prompt_paths.is_some() {
        scoped_files
            .iter()
            .filter(|p| pdd_infra::test_paths::is_test_scenario_json_path(p))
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
    if !target_scenarios.is_empty() {
        raw_findings.extend(collect_scenario_hygiene_findings(
            &target_scenarios,
            |p| caches.get_full(&real_root, p),
            effective_scenario_config,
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
    } else if req.prompt_paths.is_some() {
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
                    for r in arr {
                        if let Some(s) = r.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                            let norm = s.strip_prefix("./").unwrap_or(s);
                            if scoped_set.contains(norm) {
                                app_map_candidates.insert(norm.to_string());
                            }
                        }
                    }
                }
            }
        }
    }
    let target_app_maps: Vec<String> = app_map_candidates
        .into_iter()
        .filter(|p| scoped_set.contains(p))
        .collect();
    if !target_app_maps.is_empty() {
        for item in collect_app_map_whole_event_ref_findings(&target_app_maps, |p| {
            caches.get_full(&real_root, p)
        }) {
            raw_findings.push(RawFinding::new(
                item.file_path(),
                item.line(),
                item.order(),
                item.code(),
                item.category(),
                item.default_severity(),
                item.detail(),
                Some(item.fix().to_string()),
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
        let non_suppress = is_non_suppressible_config_code(&item.code);
        if !non_suppress && effective_disabled.contains(&item.code) {
            continue;
        }
        let severity = if non_suppress {
            item.default_severity.clone()
        } else {
            effective_severities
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
        scenarios: scenario_count,
    };

    ProjectLintResult {
        ok: errors.is_empty(),
        configured: lint_config.is_configured(),
        warnings,
        errors,
        findings,
        commands: effective_commands,
        mutation_command: effective_mutation,
        untrusted_config_overrides: untrusted_overrides,
        counts,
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

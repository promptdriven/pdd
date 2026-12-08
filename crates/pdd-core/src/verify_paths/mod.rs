use crate::markdown::{clean, csv, parse_section_table_rows, SHARED_SURFACE_COLS};
use crate::ownership::is_test_owned_path;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_exec;
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::format_teaching_detail;
use pdd_infra::test_paths::{
    is_configured_test_path, is_non_production_pyproject_edit, read_pytest_testpaths,
};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
use std::io::IsTerminal;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

const MAX_VERIFY_PATHS: usize = 100;
const MAX_VERIFY_HOOKS: usize = 25;
const PROOF_TIERS: &[&str] = &["simulated", "real-host", "adversarial"];
const EXTERNAL_KINDS: &[&str] = &["cli", "web", "playwright", "command"];
const FORBIDDEN_METRIC_SEGS: &[&str] = &["__proto__", "constructor", "prototype"];

#[derive(Debug, Clone)]
pub struct VerifyPathRecipe {
    id: String,
    name: String,
    scope: Option<String>,
    cross_part: Option<bool>,
    tier: Option<String>,
    when: Vec<String>,
    matchers: Vec<GlobMatcher>,
    run: String,
    needs: Vec<String>,
}

impl VerifyPathRecipe {
    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn scope(&self) -> Option<&str> {
        self.scope.as_deref()
    }

    pub fn cross_part(&self) -> Option<bool> {
        self.cross_part
    }

    pub fn tier(&self) -> Option<&str> {
        self.tier.as_deref()
    }

    pub fn when(&self) -> &[String] {
        &self.when
    }

    pub fn run(&self) -> &str {
        &self.run
    }

    pub fn needs(&self) -> &[String] {
        &self.needs
    }

    pub fn matches_file(&self, file_path: &str) -> bool {
        self.matchers.iter().any(|m| m.matches(file_path))
    }
}

#[derive(Debug, Clone)]
pub struct MatchedVerifyPath {
    recipe: VerifyPathRecipe,
    matched_files: Vec<String>,
}

impl MatchedVerifyPath {
    pub fn recipe(&self) -> &VerifyPathRecipe {
        &self.recipe
    }

    pub fn matched_files(&self) -> &[String] {
        &self.matched_files
    }
}

mod hooks;
pub use hooks::{
    evaluate_perf_budget, extract_perf_metric, match_external_checks, match_perf_checks,
    PerfBudgetResult, PerfMetricResult, VerifyExternalCheck, VerifyPerfCheck,
};
use hooks::{parse_optional_hook_needs, parse_optional_hook_timeout, parse_optional_hook_when};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyLoadStatus {
    Ok,
    Absent,
    Invalid,
    Unreadable,
}

#[derive(Debug, Clone)]
pub struct VerifyConfig {
    configured: bool,
    source: Option<String>,
    test: Option<String>,
    report: Option<String>,
    formal_command: Option<String>,
    mutation_command: Option<String>,
    integration_exclude_parts: Vec<String>,
    paths: Vec<VerifyPathRecipe>,
    external: Vec<VerifyExternalCheck>,
    perf: Vec<VerifyPerfCheck>,
    errors: Vec<String>,
    load_status: VerifyLoadStatus,
}

impl VerifyConfig {
    pub fn empty(source: Option<String>, load_status: VerifyLoadStatus) -> Self {
        Self {
            configured: false,
            source,
            test: None,
            report: None,
            formal_command: None,
            mutation_command: None,
            integration_exclude_parts: Vec::new(),
            paths: Vec::new(),
            external: Vec::new(),
            perf: Vec::new(),
            errors: Vec::new(),
            load_status,
        }
    }

    pub fn is_configured(&self) -> bool {
        self.configured
    }

    pub fn source(&self) -> Option<&str> {
        self.source.as_deref()
    }

    pub fn test_cmd(&self) -> Option<&str> {
        self.test.as_deref()
    }

    pub fn report_path(&self) -> Option<&str> {
        self.report.as_deref()
    }

    pub fn formal_command(&self) -> Option<&str> {
        self.formal_command.as_deref()
    }

    pub fn mutation_command(&self) -> Option<&str> {
        self.mutation_command.as_deref()
    }

    pub fn integration_exclude_parts(&self) -> &[String] {
        &self.integration_exclude_parts
    }

    pub fn paths(&self) -> &[VerifyPathRecipe] {
        &self.paths
    }

    pub fn external(&self) -> &[VerifyExternalCheck] {
        &self.external
    }

    pub fn perf(&self) -> &[VerifyPerfCheck] {
        &self.perf
    }

    pub fn errors(&self) -> &[String] {
        &self.errors
    }

    pub fn load_status(&self) -> &VerifyLoadStatus {
        &self.load_status
    }
}

#[derive(Debug, Clone)]
pub struct VerifyMatchResult {
    matched: Vec<MatchedVerifyPath>,
    changed_surfaces: Vec<String>,
    unmapped_surfaces: Vec<String>,
}

impl VerifyMatchResult {
    pub fn matched(&self) -> &[MatchedVerifyPath] {
        &self.matched
    }

    pub fn changed_surfaces(&self) -> &[String] {
        &self.changed_surfaces
    }

    pub fn unmapped_surfaces(&self) -> &[String] {
        &self.unmapped_surfaces
    }
}

#[derive(Debug, Clone)]
pub struct CapabilityState {
    available: BTreeSet<String>,
    checked: BTreeMap<String, bool>,
}

impl CapabilityState {
    pub fn available(&self) -> &BTreeSet<String> {
        &self.available
    }

    pub fn checked(&self) -> &BTreeMap<String, bool> {
        &self.checked
    }

    pub fn missing_for(&self, needs: &[String]) -> Vec<String> {
        needs
            .iter()
            .filter(|cap| !self.available.contains(cap.as_str()))
            .cloned()
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MultiPartGuardResult {
    applicable: bool,
    parts: Vec<String>,
    covered: bool,
    /// Not-proved findings, most important first. More than one when, for
    /// example, one integration recipe failed and another was withheld.
    reasons: Vec<String>,
}

impl MultiPartGuardResult {
    pub fn applicable(&self) -> bool {
        self.applicable
    }

    pub fn parts(&self) -> &[String] {
        &self.parts
    }

    pub fn covered(&self) -> bool {
        self.covered
    }

    pub fn reason(&self) -> Option<&str> {
        self.reasons.first().map(String::as_str)
    }

    pub fn reasons(&self) -> &[String] {
        &self.reasons
    }
}

pub fn is_production_surface_file(file_path: &str) -> bool {
    static NON_SURFACE_RE: OnceLock<Regex> = OnceLock::new();
    if !is_canonical_repo_path(file_path) || is_test_owned_path(file_path) {
        return false;
    }
    let re = NON_SURFACE_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:docs|prompts|user_stories|pdd/stories|contracts|verify)/|\.prompt\.md$|\.mdx?$|^(?:README|CHANGELOG|LICENSE|AGENTS|CLAUDE)(?:\.[^/]+)?$|^(?:\.github/)?CODEOWNERS$|^(?:pdd|pdd-workspace|pdd-bindings)\.json$|(?:^|/)(?:__pycache__|\.pytest_cache|node_modules|\.venv|venv)/|\.(?:pyc|pyo)$|(?:^|/)(?:\.DS_Store|\.gitignore)$")
            .expect("valid regex")
    });
    !re.is_match(file_path)
}

fn is_dedicated_verify_harness_script(tok: &str, paths: &[VerifyPathRecipe]) -> bool {
    static PROD_ENTRYPOINT_DIR_RE: OnceLock<Regex> = OnceLock::new();
    static DEDICATED_HARNESS_RE: OnceLock<Regex> = OnceLock::new();
    let prod_re = PROD_ENTRYPOINT_DIR_RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:src|bin|lib|app|cmd|pkg|internal|crates)/").expect("re")
    });
    let harness_re = DEDICATED_HARNESS_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:(?:.+/)?(?:verify|tests?|__tests__|e2e|harness)/|(?:.+/)?scripts/(?:verify|check|smoke|prove|e2e|integration|test)(?:[-_./]|$)|verify[-_.][^/]+$)")
            .expect("re")
    });
    if prod_re.is_match(tok) || !harness_re.is_match(tok) {
        return false;
    }
    !paths.iter().any(|recipe| recipe.matches_file(tok))
}

fn extract_verify_harness_scripts(paths: &[VerifyPathRecipe]) -> HashSet<String> {
    static SCRIPT_EXT_RE: OnceLock<Regex> = OnceLock::new();
    let ext_re = SCRIPT_EXT_RE
        .get_or_init(|| Regex::new(r"(?i)\.(?:sh|bash|zsh|py|mjs|js|cjs|rb|pl)$").expect("re"));
    let mut scripts = HashSet::new();
    for recipe in paths {
        for raw_tok in recipe
            .run()
            .split(|c: char| c.is_whitespace() || matches!(c, ';' | '&' | '|' | '(' | ')'))
        {
            let trimmed = raw_tok.trim_matches(|c| matches!(c, '\'' | '"' | '`'));
            let tok = trimmed.strip_prefix("./").unwrap_or(trimmed);
            if tok.is_empty() || tok.starts_with('-') || tok.contains("://") {
                continue;
            }
            if is_canonical_repo_path(tok)
                && ext_re.is_match(tok)
                && is_dedicated_verify_harness_script(tok, paths)
            {
                scripts.insert(tok.to_string());
            }
        }
    }
    scripts
}

/// `verify.formal_targets` and `formal.target_files` once marked a formal test as code-bound
/// without any import or subprocess call to production code. That let a spec-only model pass
/// as code verification (#3861), so the keys are rejected with an explicit error, not ignored.
fn retired_formal_target_errors(root: &Value, section: &Value, source_path: &str) -> Vec<String> {
    let message = |label: &str| {
        format!(
            "{source_path}: \"{label}\" is no longer supported. A formal test is code-bound only \
             when it imports or runs production code itself; remove \"{label}\"."
        )
    };
    let mut errors = Vec::new();
    if section.get("formal_targets").is_some() {
        errors.push(message("verify.formal_targets"));
    }
    if root
        .get("formal")
        .and_then(|formal| formal.get("target_files"))
        .is_some()
    {
        errors.push(message("formal.target_files"));
    }
    errors
}

pub fn parse_verify_config(raw: Option<&Value>, source_path: &str) -> VerifyConfig {
    static ID_RE: OnceLock<Regex> = OnceLock::new();
    let id_re =
        ID_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9_.:-]{0,63}$").expect("valid"));

    let Some(val) = raw else {
        return VerifyConfig::empty(Some(source_path.to_string()), VerifyLoadStatus::Absent);
    };
    if val.is_null() {
        return VerifyConfig::empty(Some(source_path.to_string()), VerifyLoadStatus::Absent);
    }
    let section = if let Some(obj) = val.as_object() {
        if let Some(v) = obj.get("verify") {
            v
        } else {
            val
        }
    } else {
        val
    };
    let retired_errors = retired_formal_target_errors(val, section, source_path);
    if section.is_null() {
        if retired_errors.is_empty() {
            return VerifyConfig::empty(Some(source_path.to_string()), VerifyLoadStatus::Absent);
        }
        let mut cfg = VerifyConfig::empty(Some(source_path.to_string()), VerifyLoadStatus::Invalid);
        cfg.configured = true;
        cfg.errors = retired_errors;
        return cfg;
    }
    let Some(sec_obj) = section.as_object() else {
        let mut cfg = VerifyConfig::empty(Some(source_path.to_string()), VerifyLoadStatus::Invalid);
        cfg.configured = true;
        cfg.errors = retired_errors;
        cfg.errors
            .push(format!("{source_path}: \"verify\" must be a JSON object."));
        return cfg;
    };

    let mut errors = retired_errors;
    let mut test = None;
    if let Some(v) = sec_obj.get("test") {
        match v.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            Some(s) => test = Some(s.to_string()),
            None => errors.push(format!(
                "{source_path}: \"verify.test\" must be a nonblank command string."
            )),
        }
    }
    let mut report = None;
    if let Some(v) = sec_obj.get("report") {
        match v
            .as_str()
            .map(str::trim)
            .filter(|s| is_canonical_repo_path(s))
        {
            Some(s) => report = Some(s.to_string()),
            None => errors.push(format!(
                "{source_path}: \"verify.report\" must be a repository-relative file path."
            )),
        }
    }
    let mut formal_command = None;
    if let Some(v) = sec_obj.get("formal_command") {
        match v.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            Some(s) => formal_command = Some(s.to_string()),
            None => errors.push(format!(
                "{source_path}: \"verify.formal_command\" must be a nonblank command string."
            )),
        }
    }
    let mut mutation_command = None;
    if let Some(v) = sec_obj.get("mutation_command") {
        match v.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            Some(s) => mutation_command = Some(s.to_string()),
            None => errors.push(format!(
                "{source_path}: \"verify.mutation_command\" must be a nonblank command string."
            )),
        }
    }

    let mut paths = Vec::new();
    let mut seen_ids = HashSet::new();
    if let Some(paths_val) = sec_obj.get("paths") {
        if let Some(arr) = paths_val.as_array() {
            if arr.len() > MAX_VERIFY_PATHS {
                errors.push(format!(
                    "{source_path}: \"verify.paths\" exceeds the maximum of {MAX_VERIFY_PATHS} entries."
                ));
            } else {
                for (i, item) in arr.iter().enumerate() {
                    let Some(obj) = item.as_object() else {
                        errors.push(format!(
                            "{source_path}: verify.paths[{i}] must be an object."
                        ));
                        continue;
                    };
                    let id = obj
                        .get("id")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .unwrap_or("");
                    if !id_re.is_match(id) {
                        errors.push(format!(
                            "{source_path}: verify.paths[{i}].id must be a valid identifier."
                        ));
                        continue;
                    }
                    if !seen_ids.insert(id.to_string()) {
                        errors.push(format!(
                            "{source_path}: duplicate verify.paths id \"{id}\"."
                        ));
                        continue;
                    }
                    let name = obj
                        .get("name")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .unwrap_or(id)
                        .to_string();

                    let raw_when: Option<Vec<String>> = match obj.get("when") {
                        Some(Value::String(s)) => Some(vec![s.clone()]),
                        Some(Value::Array(a))
                            if !a.is_empty() && a.iter().all(Value::is_string) =>
                        {
                            Some(
                                a.iter()
                                    .filter_map(Value::as_str)
                                    .map(String::from)
                                    .collect(),
                            )
                        }
                        _ => None,
                    };
                    let Some(when_list) = raw_when else {
                        errors.push(format!(
                            "{source_path}: verify.paths[\"{id}\"].when must be a non-empty glob or array of globs."
                        ));
                        continue;
                    };
                    let matchers: Option<Vec<GlobMatcher>> =
                        when_list.iter().map(|g| compile_glob_matcher(g)).collect();
                    let Some(compiled_matchers) = matchers else {
                        errors.push(format!(
                            "{source_path}: verify.paths[\"{id}\"].when contains an invalid or oversized glob."
                        ));
                        continue;
                    };

                    let run = obj
                        .get("run")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .unwrap_or("");
                    if run.is_empty() {
                        errors.push(format!(
                            "{source_path}: verify.paths[\"{id}\"].run must be a nonblank command string."
                        ));
                        continue;
                    }

                    let mut scope = None;
                    if let Some(sc_val) = obj.get("scope") {
                        match sc_val.as_str().map(str::trim).filter(|s| id_re.is_match(s)) {
                            Some(s) => scope = Some(s.to_ascii_lowercase()),
                            None => {
                                errors.push(format!(
                                    "{source_path}: verify.paths[\"{id}\"].scope must be a valid identifier."
                                ));
                                continue;
                            }
                        }
                    }

                    let mut cross_part = None;
                    if let Some(cp_val) = obj.get("cross_part") {
                        match cp_val.as_bool() {
                            Some(b) => cross_part = Some(b),
                            None => {
                                errors.push(format!(
                                    "{source_path}: verify.paths[\"{id}\"].cross_part must be a boolean."
                                ));
                                continue;
                            }
                        }
                    }

                    let mut tier = None;
                    if let Some(tier_val) = obj.get("tier") {
                        let norm_tier = tier_val
                            .as_str()
                            .map(|s| s.trim().to_ascii_lowercase())
                            .unwrap_or_default();
                        if !PROOF_TIERS.contains(&norm_tier.as_str()) {
                            errors.push(format!(
                                "{source_path}: verify.paths[\"{id}\"].tier must be one of \"simulated\", \"real-host\", or \"adversarial\"."
                            ));
                            continue;
                        }
                        tier = Some(norm_tier);
                    }

                    let mut needs = Vec::new();
                    if let Some(needs_val) = obj.get("needs") {
                        let raw_needs: Option<Vec<&str>> = match needs_val {
                            Value::String(s) => Some(vec![s.as_str()]),
                            Value::Array(a) => {
                                let mut v = Vec::with_capacity(a.len());
                                let mut ok = true;
                                for entry in a {
                                    if let Some(s) = entry.as_str() {
                                        v.push(s);
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                }
                                if ok {
                                    Some(v)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        let valid_needs =
                            raw_needs.filter(|list| list.iter().all(|c| id_re.is_match(c.trim())));
                        let Some(list) = valid_needs else {
                            errors.push(format!(
                                "{source_path}: verify.paths[\"{id}\"].needs must be an array of capability identifiers."
                            ));
                            continue;
                        };
                        let mut seen_caps = HashSet::new();
                        for c in list {
                            let t = c.trim().to_string();
                            if seen_caps.insert(t.clone()) {
                                needs.push(t);
                            }
                        }
                    }

                    paths.push(VerifyPathRecipe {
                        id: id.to_string(),
                        name,
                        scope,
                        cross_part,
                        tier,
                        when: when_list,
                        matchers: compiled_matchers,
                        run: run.to_string(),
                        needs,
                    });
                }
            }
        } else {
            errors.push(format!(
                "{source_path}: \"verify.paths\" must be an array of path recipe objects."
            ));
        }
    }

    let mut external = Vec::new();
    let mut perf = Vec::new();

    if let Some(raw_ext) = section.get("external") {
        if let Some(arr) = raw_ext.as_array() {
            if arr.len() > MAX_VERIFY_HOOKS {
                errors.push(format!("{source_path}: \"verify.external\" exceeds the maximum of {MAX_VERIFY_HOOKS} entries."));
            } else {
                let mut seen = HashSet::new();
                for (i, item) in arr.iter().enumerate() {
                    let Some(obj) = item.as_object() else {
                        errors.push(format!(
                            "{source_path}: verify.external[{i}] must be an object."
                        ));
                        continue;
                    };
                    let id = obj
                        .get("id")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .unwrap_or("");
                    if !id_re.is_match(id) {
                        errors.push(format!(
                            "{source_path}: verify.external[{i}].id must be a valid identifier."
                        ));
                        continue;
                    }
                    if !seen.insert(id.to_string()) {
                        errors.push(format!(
                            "{source_path}: duplicate verify.external id \"{id}\"."
                        ));
                        continue;
                    }
                    let name = obj
                        .get("name")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .filter(|v| !v.is_empty())
                        .unwrap_or(id)
                        .to_string();
                    let run = obj
                        .get("run")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .unwrap_or("");
                    if run.is_empty() {
                        errors.push(format!("{source_path}: verify.external[\"{id}\"].run must be a nonblank command string."));
                        continue;
                    }
                    let Some((when, matchers)) =
                        parse_optional_hook_when(obj, source_path, "external", id, &mut errors)
                    else {
                        continue;
                    };
                    let Some(needs) = parse_optional_hook_needs(
                        obj,
                        source_path,
                        "external",
                        id,
                        id_re,
                        &mut errors,
                    ) else {
                        continue;
                    };
                    let Some(timeout_ms) =
                        parse_optional_hook_timeout(obj, source_path, "external", id, &mut errors)
                    else {
                        continue;
                    };
                    let kind = if let Some(kv) = obj.get("kind") {
                        let k = kv
                            .as_str()
                            .map(|v| v.trim().to_ascii_lowercase())
                            .unwrap_or_default();
                        if !EXTERNAL_KINDS.contains(&k.as_str()) {
                            errors.push(format!("{source_path}: verify.external[\"{id}\"].kind must be one of \"cli\", \"web\", \"playwright\", or \"command\"."));
                            continue;
                        }
                        k
                    } else {
                        "command".to_string()
                    };
                    external.push(VerifyExternalCheck {
                        id: id.to_string(),
                        name,
                        kind,
                        when,
                        matchers,
                        run: run.to_string(),
                        needs,
                        timeout_ms,
                    });
                }
            }
        } else {
            errors.push(format!(
                "{source_path}: \"verify.external\" must be an array."
            ));
        }
    }

    if let Some(raw_perf) = section.get("perf") {
        static PERF_METRIC_RE: OnceLock<Regex> = OnceLock::new();
        let metric_re = PERF_METRIC_RE.get_or_init(|| {
            Regex::new(r"^(?:duration_ms|json:[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)$")
                .expect("metric re")
        });
        if let Some(arr) = raw_perf.as_array() {
            if arr.len() > MAX_VERIFY_HOOKS {
                errors.push(format!("{source_path}: \"verify.perf\" exceeds the maximum of {MAX_VERIFY_HOOKS} entries."));
            } else {
                let mut seen = HashSet::new();
                for (i, item) in arr.iter().enumerate() {
                    let Some(obj) = item.as_object() else {
                        errors.push(format!(
                            "{source_path}: verify.perf[{i}] must be an object."
                        ));
                        continue;
                    };
                    let id = obj
                        .get("id")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .unwrap_or("");
                    if !id_re.is_match(id) {
                        errors.push(format!(
                            "{source_path}: verify.perf[{i}].id must be a valid identifier."
                        ));
                        continue;
                    }
                    if !seen.insert(id.to_string()) {
                        errors.push(format!("{source_path}: duplicate verify.perf id \"{id}\"."));
                        continue;
                    }
                    let name = obj
                        .get("name")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .filter(|v| !v.is_empty())
                        .unwrap_or(id)
                        .to_string();
                    let run = obj
                        .get("run")
                        .and_then(Value::as_str)
                        .map(str::trim)
                        .unwrap_or("");
                    if run.is_empty() {
                        errors.push(format!("{source_path}: verify.perf[\"{id}\"].run must be a nonblank command string."));
                        continue;
                    }
                    let Some((when, matchers)) =
                        parse_optional_hook_when(obj, source_path, "perf", id, &mut errors)
                    else {
                        continue;
                    };
                    let Some(needs) =
                        parse_optional_hook_needs(obj, source_path, "perf", id, id_re, &mut errors)
                    else {
                        continue;
                    };
                    let Some(timeout_ms) =
                        parse_optional_hook_timeout(obj, source_path, "perf", id, &mut errors)
                    else {
                        continue;
                    };
                    let metric = match obj.get("metric") {
                        None => "duration_ms".to_string(),
                        Some(v) => {
                            let Some(ms) = v.as_str().map(str::trim) else {
                                errors.push(format!("{source_path}: verify.perf[\"{id}\"].metric must be \"duration_ms\" or \"json:<field>\"."));
                                continue;
                            };
                            if !metric_re.is_match(ms)
                                || ms
                                    .split([':', '.'])
                                    .any(|seg| FORBIDDEN_METRIC_SEGS.contains(&seg))
                            {
                                errors.push(format!("{source_path}: verify.perf[\"{id}\"].metric must be \"duration_ms\" or \"json:<field>\"."));
                                continue;
                            }
                            ms.to_string()
                        }
                    };
                    let max_regression_pct = match obj.get("max_regression_pct") {
                        None => 20.0,
                        Some(v) => match v.as_f64() {
                            Some(n) if n.is_finite() && (0.0..=500.0).contains(&n) => n,
                            _ => {
                                errors.push(format!("{source_path}: verify.perf[\"{id}\"].max_regression_pct must be a number in 0..500."));
                                continue;
                            }
                        },
                    };
                    let max_absolute_ms = match obj.get("max_absolute_ms") {
                        None => None,
                        Some(v) => match v.as_f64() {
                            Some(n) if n.is_finite() && n > 0.0 => Some(n),
                            _ => {
                                errors.push(format!("{source_path}: verify.perf[\"{id}\"].max_absolute_ms must be a positive number."));
                                continue;
                            }
                        },
                    };
                    let default_min_delta = if metric == "duration_ms" { 50.0 } else { 0.0 };
                    let min_delta_ms = match obj.get("min_delta_ms") {
                        None => default_min_delta,
                        Some(v) => match v.as_f64() {
                            Some(n) if n.is_finite() && n >= 0.0 => n,
                            _ => {
                                errors.push(format!("{source_path}: verify.perf[\"{id}\"].min_delta_ms must be a non-negative number."));
                                continue;
                            }
                        },
                    };
                    let samples = match obj.get("samples") {
                        None => 1usize,
                        Some(v) => match v.as_i64() {
                            Some(n) if (1..=10).contains(&n) && !v.is_f64() => n as usize,
                            _ => {
                                errors.push(format!("{source_path}: verify.perf[\"{id}\"].samples must be an integer in 1..10."));
                                continue;
                            }
                        },
                    };
                    perf.push(VerifyPerfCheck {
                        id: id.to_string(),
                        name,
                        when,
                        matchers,
                        run: run.to_string(),
                        needs,
                        timeout_ms,
                        metric,
                        max_regression_pct,
                        max_absolute_ms,
                        min_delta_ms,
                        samples,
                    });
                }
            }
        } else {
            errors.push(format!("{source_path}: \"verify.perf\" must be an array."));
        }
    }

    let mut integration_exclude_parts = Vec::new();
    if let Some(raw_excl) = sec_obj.get("integration_exclude_parts") {
        if let Some(arr) = raw_excl.as_array() {
            let mut seen_excl = HashSet::new();
            let mut bad = false;
            for item in arr {
                match item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                    Some(s) => {
                        let low = s.to_ascii_lowercase();
                        if seen_excl.insert(low.clone()) {
                            integration_exclude_parts.push(low);
                        }
                    }
                    None => {
                        bad = true;
                        break;
                    }
                }
            }
            if bad {
                integration_exclude_parts.clear();
                errors.push(format!(
                    "{source_path}: \"verify.integration_exclude_parts\" must be an array of nonblank part names."
                ));
            }
        } else {
            errors.push(format!(
                "{source_path}: \"verify.integration_exclude_parts\" must be an array of nonblank part names."
            ));
        }
    }

    let configured = test.is_some()
        || report.is_some()
        || formal_command.is_some()
        || mutation_command.is_some()
        || !integration_exclude_parts.is_empty()
        || !paths.is_empty()
        || !external.is_empty()
        || !perf.is_empty()
        || !errors.is_empty();
    let load_status = if !errors.is_empty() {
        VerifyLoadStatus::Invalid
    } else if configured {
        VerifyLoadStatus::Ok
    } else {
        VerifyLoadStatus::Absent
    };

    VerifyConfig {
        configured,
        source: Some(source_path.to_string()),
        test,
        report,
        formal_command,
        mutation_command,
        integration_exclude_parts,
        paths,
        external,
        perf,
        errors,
        load_status,
    }
}

pub fn load_verify_config(root: &Path, git_ref: Option<&str>) -> VerifyConfig {
    let Ok(real_root) = fs::canonicalize(root) else {
        return VerifyConfig::empty(None, VerifyLoadStatus::Unreadable);
    };
    let (raw_text, source_path) = if let Some(gref) = git_ref {
        let src = format!("{gref}:pdd.json");
        let commit_spec = format!("{gref}^{{commit}}");
        if !git_exec(&real_root, &["cat-file", "-e", &commit_spec]).ok() {
            return VerifyConfig::empty(Some(src), VerifyLoadStatus::Unreadable);
        }
        let ls = git_exec(&real_root, &["ls-tree", gref, "--", "pdd.json"]);
        if ls.ok() {
            let entry = ls.stdout_utf8();
            let trimmed = entry.trim();
            if !trimmed.is_empty()
                && !trimmed.starts_with("100644 ")
                && !trimmed.starts_with("100755 ")
            {
                return VerifyConfig::empty(Some(src), VerifyLoadStatus::Unreadable);
            }
        }
        let show = git_exec(&real_root, &["show", &src]);
        if show.ok() {
            (show.stdout_utf8(), src)
        } else {
            let err_msg = show.stderr_utf8().to_ascii_lowercase();
            let genuinely_absent = err_msg.contains("does not exist in")
                || err_msg.contains("exists on disk, but not in");
            return VerifyConfig::empty(
                Some(src),
                if genuinely_absent {
                    VerifyLoadStatus::Absent
                } else {
                    VerifyLoadStatus::Unreadable
                },
            );
        }
    } else {
        let pdd_path = real_root.join("pdd.json");
        if !pdd_path.exists() && fs::symlink_metadata(&pdd_path).is_err() {
            return VerifyConfig::empty(None, VerifyLoadStatus::Absent);
        }
        let Some(text) = read_safe_utf8(&real_root, "pdd.json", DEFAULT_MAX_FILE_BYTES) else {
            return VerifyConfig::empty(Some("pdd.json".to_string()), VerifyLoadStatus::Unreadable);
        };
        (text, "pdd.json".to_string())
    };

    match serde_json::from_str::<Value>(&raw_text) {
        Ok(val) => parse_verify_config(Some(&val), &source_path),
        Err(_) => {
            let mut cfg = VerifyConfig::empty(Some(source_path.clone()), VerifyLoadStatus::Invalid);
            cfg.configured = true;
            cfg.errors.push(format!("{source_path}: invalid JSON."));
            cfg
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct MatchVerifyPathsContext<'a> {
    pub root: Option<&'a Path>,
    pub base_sha: Option<&'a str>,
    pub base_root: Option<&'a Path>,
    pub testpaths: Option<&'a [String]>,
}

pub fn match_verify_paths_with_context(
    verify_config: &VerifyConfig,
    touched_files: &[String],
    ctx: &MatchVerifyPathsContext<'_>,
) -> VerifyMatchResult {
    let clean_files: Vec<String> = touched_files
        .iter()
        .map(|f| f.trim())
        .filter(|f| !f.is_empty())
        .map(|f| f.strip_prefix("./").unwrap_or(f).to_string())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let mut matched = Vec::new();
    let mut covered = HashSet::new();
    for recipe in verify_config.paths() {
        let matched_files: Vec<String> = clean_files
            .iter()
            .filter(|f| recipe.matches_file(f))
            .cloned()
            .collect();
        if !matched_files.is_empty() {
            for f in &matched_files {
                covered.insert(f.clone());
            }
            matched.push(MatchedVerifyPath {
                recipe: recipe.clone(),
                matched_files,
            });
        }
    }

    let extra_test_dirs: Vec<String> = if let Some(tp) = ctx.testpaths {
        tp.to_vec()
    } else if let (Some(root), Some(base_sha)) = (ctx.root, ctx.base_sha) {
        read_pytest_testpaths(root, Some(base_sha))
    } else if let Some(base_root) = ctx.base_root {
        read_pytest_testpaths(base_root, None)
    } else if let Some(root) = ctx.root {
        read_pytest_testpaths(root, None)
    } else {
        Vec::new()
    };

    let is_exempt_manifest = |f: &str| -> bool {
        if f != "pyproject.toml" {
            return false;
        }
        let Some(root) = ctx.root else {
            return false;
        };
        if ctx.base_sha.is_none() && ctx.base_root.is_none() {
            return false;
        }
        let base_raw = if let Some(base_sha) = ctx.base_sha {
            let show = git_exec(root, &["show", &format!("{base_sha}:pyproject.toml")]);
            if show.ok() {
                Some(show.stdout_utf8())
            } else {
                None
            }
        } else if let Some(base_root) = ctx.base_root {
            read_safe_utf8(base_root, "pyproject.toml", DEFAULT_MAX_FILE_BYTES)
        } else {
            None
        };
        let head_raw = read_safe_utf8(root, "pyproject.toml", DEFAULT_MAX_FILE_BYTES);
        is_non_production_pyproject_edit(base_raw.as_deref(), head_raw.as_deref())
    };

    let harness_scripts = extract_verify_harness_scripts(verify_config.paths());
    let changed_surfaces: Vec<String> = clean_files
        .into_iter()
        .filter(|f| {
            is_production_surface_file(f)
                && !is_configured_test_path(f, &extra_test_dirs)
                && !is_exempt_manifest(f)
                && !harness_scripts.contains(f)
        })
        .collect();
    let unmapped_surfaces: Vec<String> = changed_surfaces
        .iter()
        .filter(|f| !covered.contains(f.as_str()))
        .cloned()
        .collect();

    VerifyMatchResult {
        matched,
        changed_surfaces,
        unmapped_surfaces,
    }
}

pub fn match_verify_paths(
    verify_config: &VerifyConfig,
    touched_files: &[String],
) -> VerifyMatchResult {
    match_verify_paths_with_context(
        verify_config,
        touched_files,
        &MatchVerifyPathsContext::default(),
    )
}

fn default_probe_capability(cap: &str, env_map: &HashMap<String, String>) -> bool {
    if cap == "tty" {
        return std::io::stdout().is_terminal() || std::io::stdin().is_terminal();
    }
    if cap == "docker" {
        return Command::new("docker")
            .args(["info", "--format", "{{.ServerVersion}}"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success());
    }
    if cap == "browser" {
        if env_map
            .get("CHROME_PATH")
            .is_some_and(|p| !p.is_empty() && Path::new(p).exists())
        {
            return true;
        }
        if env_map
            .get("PLAYWRIGHT_BROWSERS_PATH")
            .is_some_and(|p| !p.is_empty() && Path::new(p).exists())
        {
            return true;
        }
        return [
            "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
            "/usr/bin/google-chrome",
            "/usr/bin/chromium",
            "/usr/bin/chromium-browser",
        ]
        .iter()
        .any(|p| Path::new(p).exists());
    }
    if cap == "ios-simulator" {
        return cfg!(target_os = "macos")
            && Command::new("xcrun")
                .args(["simctl", "list", "devices"])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .is_ok_and(|s| s.success());
    }
    if let Some(acct) = cap.strip_prefix("account:") {
        let home = env_map
            .get("HOME")
            .filter(|h| !h.is_empty())
            .map(std::path::PathBuf::from)
            .or_else(dirs::home_dir);
        let Some(h) = home else {
            return false;
        };
        let cfg_dir = h.join(".config").join("pdd");
        let Some(raw) = read_safe_utf8(&cfg_dir, "autopilot-test-env.json", DEFAULT_MAX_FILE_BYTES)
        else {
            return false;
        };
        if let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(&raw) {
            return obj.contains_key(acct) || obj.contains_key(cap);
        }
        return false;
    }
    false
}

pub fn detect_host_capabilities(
    required_needs: &[String],
    env_override: Option<&HashMap<String, String>>,
) -> CapabilityState {
    let owned_env: HashMap<String, String>;
    let env_map = match env_override {
        Some(m) => m,
        None => {
            owned_env = env::vars().collect();
            &owned_env
        }
    };

    let mut available: BTreeSet<String> = BTreeSet::new();
    let mut explicit_false: HashSet<String> = HashSet::new();
    if let Some(raw) = env_map.get("PDD_CAPABILITIES") {
        for part in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            if let Some(cap) = part.strip_prefix('!') {
                available.remove(cap);
                explicit_false.insert(cap.to_string());
            } else {
                explicit_false.remove(part);
                available.insert(part.to_string());
            }
        }
    }

    let mut checked = BTreeMap::new();
    let unique_needs: BTreeSet<&str> = required_needs.iter().map(String::as_str).collect();
    for cap in unique_needs {
        if explicit_false.contains(cap) {
            checked.insert(cap.to_string(), false);
            continue;
        }
        if available.contains(cap) {
            checked.insert(cap.to_string(), true);
            continue;
        }
        let found = default_probe_capability(cap, env_map);
        checked.insert(cap.to_string(), found);
        if found {
            available.insert(cap.to_string());
        }
    }
    CapabilityState { available, checked }
}

fn extract_product_parts_from_plan(
    plan_text: &str,
    map_text: &str,
) -> (Vec<String>, HashMap<String, String>) {
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static LEAD_RE: OnceLock<Regex> = OnceLock::new();
    static FOLDER_RE: OnceLock<Regex> = OnceLock::new();
    let bullet_re = BULLET_RE
        .get_or_init(|| Regex::new(r"^[ \t]*(?:[-*+]|\d+[.)])[ \t]+(.+)$").expect("valid"));
    let lead_re = LEAD_RE.get_or_init(|| {
        Regex::new(r"^(?:\*\*`?([a-zA-Z0-9][a-zA-Z0-9_-]*)`?\*\*|`([a-zA-Z0-9][a-zA-Z0-9_-]*)`)")
            .expect("valid")
    });
    let folder_re =
        FOLDER_RE.get_or_init(|| Regex::new(r"^\s*\(\s*`?([^)`\r\n]+?)`?\s*\)").expect("valid"));

    let mut part_set: BTreeSet<String> = BTreeSet::new();
    let mut folder_by_part: HashMap<String, String> = HashMap::new();
    let add_part = |raw: &str,
                    folder: &str,
                    part_set: &mut BTreeSet<String>,
                    folder_by_part: &mut HashMap<String, String>| {
        let name = clean(raw);
        let lower = name.to_ascii_lowercase();
        if name.is_empty() || matches!(lower.as_str(), "-" | "*" | "all") {
            return;
        }
        part_set.insert(name.clone());
        let clean_folder = clean(folder);
        let trimmed = clean_folder
            .strip_prefix("./")
            .unwrap_or(&clean_folder)
            .trim_end_matches('/');
        if !trimmed.is_empty() && !folder_by_part.contains_key(&name) {
            folder_by_part.insert(name, trimmed.to_string());
        }
    };

    let is_part_col = |c: &str| {
        matches!(
            c.to_ascii_lowercase().as_str(),
            "part" | "service" | "app" | "component" | "module"
        )
    };
    let is_folder_col = |c: &str| {
        matches!(
            c.to_ascii_lowercase().as_str(),
            "folder" | "path" | "dir" | "directory" | "root"
        )
    };

    for text in [map_text, plan_text] {
        if text.is_empty() {
            continue;
        }
        let (heading, rows, sec) = parse_section_table_rows(text, "Parts", true);
        if let Some(h) = heading {
            let p_idx = h.iter().position(|c| is_part_col(c));
            let f_idx = h.iter().position(|c| is_folder_col(c));
            if let Some(pi) = p_idx {
                for cells in &rows {
                    let p_val = cells.get(pi).map(String::as_str).unwrap_or("");
                    let f_val = f_idx
                        .and_then(|fi| cells.get(fi))
                        .map(String::as_str)
                        .unwrap_or("");
                    add_part(p_val, f_val, &mut part_set, &mut folder_by_part);
                }
            }
        }
        if let Some(section) = sec {
            for item in section.lines() {
                if let Some(bm) = bullet_re.captures(item.text()) {
                    let body = bm[1].trim();
                    if let Some(lead) = lead_re.captures(body) {
                        let part_name = lead
                            .get(1)
                            .or_else(|| lead.get(2))
                            .map(|m| m.as_str())
                            .unwrap_or("");
                        let rest = &body[lead[0].len()..];
                        let folder = folder_re
                            .captures(rest)
                            .and_then(|c| c.get(1))
                            .map(|m| m.as_str())
                            .unwrap_or("");
                        add_part(part_name, folder, &mut part_set, &mut folder_by_part);
                    }
                }
            }
        }
    }

    let (runs_h, runs_rows, _) = parse_section_table_rows(plan_text, "Runs", true);
    if let Some(h) = runs_h {
        let p_idx = h.iter().position(|c| is_part_col(c));
        let shared_idx = h
            .iter()
            .position(|c| SHARED_SURFACE_COLS.contains(&c.to_ascii_lowercase().as_str()));
        for cells in &runs_rows {
            if let Some(pi) = p_idx {
                if let Some(val) = cells.get(pi) {
                    for tok in csv(val) {
                        add_part(&tok, "", &mut part_set, &mut folder_by_part);
                    }
                }
            }
            if let Some(si) = shared_idx {
                if let Some(val) = cells.get(si) {
                    for tok in csv(val) {
                        add_part(&tok, "", &mut part_set, &mut folder_by_part);
                    }
                }
            }
        }
    }

    let (prompts_h, prompts_rows, _) = parse_section_table_rows(plan_text, "Prompts", true);
    if let Some(h) = prompts_h {
        if let Some(pi) = h.iter().position(|c| is_part_col(c)) {
            for cells in &prompts_rows {
                if let Some(val) = cells.get(pi) {
                    add_part(val, "", &mut part_set, &mut folder_by_part);
                }
            }
        }
    }

    if part_set.is_empty() {
        let (b_h, b_rows, _) = parse_section_table_rows(plan_text, "Boundaries", true);
        if let Some(h) = b_h {
            let from_idx = h
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "from" | "consumer"));
            let to_idx = h
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "to" | "provider"));
            for cells in &b_rows {
                if let Some(fi) = from_idx {
                    if let Some(val) = cells.get(fi) {
                        for tok in csv(val) {
                            add_part(&tok, "", &mut part_set, &mut folder_by_part);
                        }
                    }
                }
                if let Some(ti) = to_idx {
                    if let Some(val) = cells.get(ti) {
                        for tok in csv(val) {
                            add_part(&tok, "", &mut part_set, &mut folder_by_part);
                        }
                    }
                }
            }
        }
    }

    (part_set.into_iter().collect(), folder_by_part)
}

fn has_contract_markdown_files(real_root: &Path) -> bool {
    fn walk(dir: &Path, depth: usize) -> bool {
        if depth > 3 {
            return false;
        }
        let Ok(entries) = fs::read_dir(dir) else {
            return false;
        };
        for ent in entries.flatten() {
            let Ok(ft) = ent.file_type() else { continue };
            if ft.is_symlink() {
                continue;
            }
            let name = ent.file_name();
            let name_str = name.to_string_lossy();
            if name_str.starts_with('.') {
                continue;
            }
            if ft.is_file() && name_str.to_ascii_lowercase().ends_with(".md") {
                return true;
            }
            if ft.is_dir() && walk(&ent.path(), depth + 1) {
                return true;
            }
        }
        false
    }
    let contracts_dir = real_root.join("contracts");
    let Ok(meta) = fs::symlink_metadata(&contracts_dir) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return false;
    }
    walk(&contracts_dir, 0)
}

fn list_multi_part_candidate_subdirs(real_root: &Path) -> Vec<String> {
    for base in ["prompts", "src", "services"] {
        let abs = real_root.join(base);
        let Ok(meta) = fs::symlink_metadata(&abs) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            continue;
        }
        let Ok(entries) = fs::read_dir(&abs) else {
            continue;
        };
        let mut subs = Vec::new();
        for ent in entries.flatten() {
            let Ok(ft) = ent.file_type() else { continue };
            if ft.is_symlink() || !ft.is_dir() {
                continue;
            }
            let name = ent.file_name();
            let name_str = name.to_string_lossy();
            if name_str.starts_with('.') || name_str == "__pycache__" {
                continue;
            }
            subs.push(format!("{base}/{name_str}"));
        }
        if subs.len() >= 2 {
            subs.sort();
            return subs;
        }
    }
    Vec::new()
}

fn recipe_covers_cross_part_integration(recipe: &VerifyPathRecipe) -> bool {
    if let Some(cp) = recipe.cross_part() {
        return cp;
    }
    recipe.scope().is_some_and(|s| {
        matches!(
            s.trim().to_ascii_lowercase().as_str(),
            "integration" | "cross-part" | "cross_part" | "journey"
        )
    })
}

fn extract_declared_contract_paths(plan_text: &str, map_text: &str) -> Vec<String> {
    let mut paths = Vec::new();
    let mut seen = HashSet::new();
    for text in [plan_text, map_text] {
        if text.is_empty() {
            continue;
        }
        let (heading_opt, rows, _) = parse_section_table_rows(text, "Boundaries", true);
        if let Some(heading) = heading_opt {
            let contract_idx = heading
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "contract" | "contracts"));
            if let Some(idx) = contract_idx {
                for cells in &rows {
                    if let Some(cell) = cells.get(idx) {
                        for tok in csv(cell) {
                            let cleaned = clean(&tok);
                            let trimmed = cleaned
                                .strip_prefix("./")
                                .unwrap_or(&cleaned)
                                .trim_end_matches('/');
                            let low = trimmed.to_ascii_lowercase();
                            if low.is_empty() || matches!(low.as_str(), "-" | "*" | "all") {
                                continue;
                            }
                            if seen.insert(low.clone()) {
                                paths.push(low);
                            }
                        }
                    }
                }
            }
        }
    }
    paths
}

fn is_cross_part_contract_file(file_path: &str, declared_contracts: &[String]) -> bool {
    let clean_f = file_path
        .trim()
        .strip_prefix("./")
        .unwrap_or(file_path.trim());
    if clean_f.is_empty() {
        return false;
    }
    let low_f = clean_f.to_ascii_lowercase();
    if low_f.starts_with("product/contracts/") {
        return true;
    }
    for cp in declared_contracts {
        if cp.contains('*') || cp.contains('?') {
            if compile_glob_matcher(cp).is_some_and(|m| m.matches(&low_f)) {
                return true;
            }
        } else if low_f == *cp || low_f.starts_with(&format!("{cp}/")) {
            return true;
        }
    }
    false
}

fn focused_diff_requires_cross_part_integration(
    changed_surfaces: &[String],
    touched_contract_files: &[String],
    parts: &[String],
    folder_by_part: &HashMap<String, String>,
) -> bool {
    if !touched_contract_files.is_empty() {
        return true;
    }
    if changed_surfaces.is_empty() {
        return false;
    }
    let mut touched_parts = HashSet::new();
    for surf in changed_surfaces {
        let surf_parts = surface_matching_parts(surf, parts, folder_by_part);
        if surf_parts.is_empty() {
            return true;
        }
        for p in surf_parts {
            touched_parts.insert(p);
        }
    }
    touched_parts.len() >= 2
}

fn extract_wired_boundary_parts(plan_text: &str, map_text: &str) -> HashSet<String> {
    let mut wired = HashSet::new();
    for text in [plan_text, map_text] {
        if text.is_empty() {
            continue;
        }
        let (heading_opt, rows, _) = parse_section_table_rows(text, "Boundaries", true);
        if let Some(heading) = heading_opt {
            let from_idx = heading
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "from" | "consumer"));
            let to_idx = heading
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "to" | "provider"));
            for cells in &rows {
                if let Some(idx) = from_idx {
                    if let Some(cell) = cells.get(idx) {
                        for tok in csv(cell) {
                            let name = clean(&tok).to_ascii_lowercase();
                            if !name.is_empty() && !matches!(name.as_str(), "-" | "*" | "all") {
                                wired.insert(name);
                            }
                        }
                    }
                }
                if let Some(idx) = to_idx {
                    if let Some(cell) = cells.get(idx) {
                        for tok in csv(cell) {
                            let name = clean(&tok).to_ascii_lowercase();
                            if !name.is_empty() && !matches!(name.as_str(), "-" | "*" | "all") {
                                wired.insert(name);
                            }
                        }
                    }
                }
            }
        }
    }
    wired
}

fn surface_matching_parts(
    surface: &str,
    parts: &[String],
    folder_by_part: &HashMap<String, String>,
) -> Vec<String> {
    let clean_surf = surface.trim().strip_prefix("./").unwrap_or(surface.trim());
    let low_surf = clean_surf.to_ascii_lowercase();
    let mut matched = Vec::new();
    for part in parts {
        let low_part = part.to_ascii_lowercase();
        let seg_match = low_surf.split('/').any(|seg| seg == low_part);
        let folder_match = folder_by_part.get(part).is_some_and(|folder| {
            let lf = folder.to_ascii_lowercase();
            !lf.is_empty() && (low_surf == lf || low_surf.starts_with(&format!("{lf}/")))
        });
        if folder_match || seg_match {
            matched.push(low_part);
        }
    }
    matched
}

fn surfaces_exempt_from_integration(
    changed_surfaces: &[String],
    parts: &[String],
    folder_by_part: &HashMap<String, String>,
    wired_parts: &HashSet<String>,
    integration_recipes: &[&VerifyPathRecipe],
    exclude_parts: &[String],
) -> bool {
    let exclude_set: HashSet<String> = exclude_parts
        .iter()
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let mut touched_parts = HashSet::new();
    for surf in changed_surfaces {
        if integration_recipes.iter().any(|r| r.matches_file(surf)) {
            return false;
        }
        let surf_parts = surface_matching_parts(surf, parts, folder_by_part);
        if surf_parts.is_empty() {
            return false;
        }
        for p in surf_parts {
            touched_parts.insert(p);
        }
    }
    if touched_parts.is_empty() {
        return false;
    }
    if touched_parts.iter().all(|p| exclude_set.contains(p)) {
        return true;
    }
    if touched_parts.len() == 1 && !wired_parts.is_empty() {
        let only = touched_parts.iter().next().expect("len 1");
        if !wired_parts.contains(only) {
            return true;
        }
    }
    false
}

#[derive(Debug, Clone, Default)]
pub struct MultiPartGuardOptions<'a> {
    pub executed_proved_ids: Option<&'a HashSet<String>>,
    pub changed_surfaces: Option<&'a [String]>,
    pub touched_files: Option<&'a [String]>,
    pub matched_outcomes: Option<&'a BTreeMap<String, String>>,
    pub focused: bool,
}

/// `matched_outcomes` maps each matched `verify.paths` recipe that did not prove to
/// its outcome: `withheld` (the caller chose not to run it, for example because of
/// untrusted script edits), `missing-capabilities`, `failed`, `interrupted` or
/// `not-proved`. A matched integration recipe is never reported as a `when`-glob
/// gap (`[multi-part-integration-not-executed]`), because its globs did match (#3971).
pub fn inspect_multi_part_integration_guard(
    root: &Path,
    verify_config: &VerifyConfig,
    executed_proved_ids: Option<&HashSet<String>>,
    changed_surfaces: Option<&[String]>,
    matched_outcomes: Option<&BTreeMap<String, String>>,
) -> MultiPartGuardResult {
    inspect_multi_part_integration_guard_with_options(
        root,
        verify_config,
        &MultiPartGuardOptions {
            executed_proved_ids,
            changed_surfaces,
            touched_files: None,
            matched_outcomes,
            focused: false,
        },
    )
}

pub fn inspect_multi_part_integration_guard_with_options(
    root: &Path,
    verify_config: &VerifyConfig,
    opts: &MultiPartGuardOptions<'_>,
) -> MultiPartGuardResult {
    let clean_res = MultiPartGuardResult {
        applicable: false,
        parts: Vec::new(),
        covered: true,
        reasons: Vec::new(),
    };
    let Ok(real_root) = fs::canonicalize(root) else {
        return clean_res;
    };
    let Some(plan_text) = read_safe_utf8(&real_root, "product/plan.md", DEFAULT_MAX_FILE_BYTES)
    else {
        return clean_res;
    };
    if plan_text.trim().is_empty() {
        return clean_res;
    }
    let map_text =
        read_safe_utf8(&real_root, "product/map.md", DEFAULT_MAX_FILE_BYTES).unwrap_or_default();
    let (parts, folder_by_part) = extract_product_parts_from_plan(&plan_text, &map_text);

    if parts.len() < 2 {
        let has_map = !map_text.trim().is_empty();
        let has_contracts = has_contract_markdown_files(&real_root);
        let subdirs = list_multi_part_candidate_subdirs(&real_root);
        if subdirs.len() >= 2 && (parts.is_empty() || has_map || has_contracts) {
            let preview: Vec<&str> = subdirs.iter().take(4).map(String::as_str).collect();
            let detail = format_teaching_detail(
                &format!(
                    "product/plan.md exists alongside >=2 subdirectories ({}), yet only {} product part(s) could be parsed",
                    preview.join(", "),
                    parts.len()
                ),
                "Format product/map.md \"## Parts\" as a \"| Part | Folder | What it is |\" table (or bullet list) and product/plan.md \"## Runs\" with a \"Part\" column so multi-part integration checks can verify wiring",
                "pdd prove",
            );
            return MultiPartGuardResult {
                applicable: true,
                parts,
                covered: false,
                reasons: vec![format!(
                    "product/plan.md:1 [multi-part-plan-unparseable] {detail}"
                )],
            };
        }
        return MultiPartGuardResult {
            applicable: false,
            parts,
            covered: true,
            reasons: Vec::new(),
        };
    }

    let declared_contracts = extract_declared_contract_paths(&plan_text, &map_text);
    let mut touched_contract_set: BTreeSet<String> = BTreeSet::new();
    for file in opts
        .touched_files
        .unwrap_or(&[])
        .iter()
        .chain(opts.changed_surfaces.unwrap_or(&[]).iter())
    {
        if is_cross_part_contract_file(file, &declared_contracts) {
            let clean_f = file.trim().strip_prefix("./").unwrap_or(file.trim());
            touched_contract_set.insert(clean_f.to_string());
        }
    }
    let touched_contract_files: Vec<String> = touched_contract_set.into_iter().collect();

    if opts.focused {
        let surfaces = opts.changed_surfaces.unwrap_or(&[]);
        if !focused_diff_requires_cross_part_integration(
            surfaces,
            &touched_contract_files,
            &parts,
            &folder_by_part,
        ) {
            return MultiPartGuardResult {
                applicable: true,
                parts,
                covered: true,
                reasons: Vec::new(),
            };
        }
    }

    let integration_recipes: Vec<&VerifyPathRecipe> = verify_config
        .paths()
        .iter()
        .filter(|r| recipe_covers_cross_part_integration(r))
        .collect();
    if integration_recipes.is_empty() {
        if touched_contract_files.is_empty() {
            if let Some(surfaces) = opts.changed_surfaces {
                if !surfaces.is_empty() {
                    let wired_parts = extract_wired_boundary_parts(&plan_text, &map_text);
                    if surfaces_exempt_from_integration(
                        surfaces,
                        &parts,
                        &folder_by_part,
                        &wired_parts,
                        &integration_recipes,
                        verify_config.integration_exclude_parts(),
                    ) {
                        return MultiPartGuardResult {
                            applicable: true,
                            parts,
                            covered: true,
                            reasons: Vec::new(),
                        };
                    }
                }
            }
        }
        let first_two: Vec<&str> = parts.iter().take(2).map(String::as_str).collect();
        let detail = format_teaching_detail(
            &format!(
                "multi-part product has >=2 parts in product/plan.md ({}) but no unmocked cross-part integration recipe in pdd.json verify.paths",
                parts.join(", ")
            ),
            &format!(
                "Add a verify.paths recipe in pdd.json with \"scope\": \"integration\" (or \"scope\": \"cross-part\" / \"cross_part\": true) covering {} that runs an unmocked cross-part integration test",
                first_two.join(" and ")
            ),
            "pdd prove",
        );
        return MultiPartGuardResult {
            applicable: true,
            parts,
            covered: false,
            reasons: vec![format!(
                "pdd.json:1 [multi-part-integration-missing] {detail}"
            )],
        };
    }

    if let Some(proved_ids) = opts.executed_proved_ids {
        let surfaces = opts.changed_surfaces.unwrap_or(&[]);
        if !surfaces.is_empty() || !touched_contract_files.is_empty() {
            let integration_ids: Vec<&str> = integration_recipes.iter().map(|r| r.id()).collect();
            let ran_integration = integration_ids.iter().any(|id| proved_ids.contains(*id));
            if !ran_integration {
                if touched_contract_files.is_empty() && !surfaces.is_empty() {
                    let wired_parts = extract_wired_boundary_parts(&plan_text, &map_text);
                    if surfaces_exempt_from_integration(
                        surfaces,
                        &parts,
                        &folder_by_part,
                        &wired_parts,
                        &integration_recipes,
                        verify_config.integration_exclude_parts(),
                    ) {
                        return MultiPartGuardResult {
                            applicable: true,
                            parts,
                            covered: true,
                            reasons: Vec::new(),
                        };
                    }
                }
                let outcome_of = |id: &str| {
                    opts.matched_outcomes
                        .and_then(|m| m.get(id))
                        .map(String::as_str)
                };
                let withheld: Vec<&str> = integration_ids
                    .iter()
                    .copied()
                    .filter(|id| outcome_of(id) == Some("withheld"))
                    .collect();
                // Recipes that ran (or could not run) and did not pass. A withheld
                // recipe never hides one of these.
                let not_passed: Vec<String> = integration_ids
                    .iter()
                    .filter_map(|id| match outcome_of(id) {
                        Some("withheld") | None => None,
                        Some(o) => Some(format!("{id}: {o}")),
                    })
                    .collect();
                let mut reasons = Vec::new();
                if !not_passed.is_empty() {
                    let detail = format_teaching_detail(
                        &format!(
                            "cross-part integration recipe ({}) matched the changed production surfaces of multi-part product ({}) but did not pass",
                            not_passed.join(", "),
                            parts.join(", ")
                        ),
                        "Fix the result reported for that recipe above; the pdd.json `when` globs need no change",
                        "pdd prove",
                    );
                    reasons.push(format!(
                        "pdd.json:1 [multi-part-integration-not-passed] {detail}"
                    ));
                }
                if !withheld.is_empty() {
                    let detail = format_teaching_detail(
                        &format!(
                            "cross-part integration recipe ({}) matched the changed production surfaces of multi-part product ({}), but pdd prove withheld it because of untrusted working-tree/branch edits it depends on",
                            withheld.join(", "),
                            parts.join(", ")
                        ),
                        "Get human review of the untrusted edits named above and land them on the base branch; the pdd.json `when` globs need no change",
                        "pdd prove",
                    );
                    reasons.push(format!(
                        "pdd.json:1 [multi-part-integration-withheld] {detail}"
                    ));
                }
                if !reasons.is_empty() {
                    return MultiPartGuardResult {
                        applicable: true,
                        parts,
                        covered: false,
                        reasons,
                    };
                }
                let invariant = if !surfaces.is_empty() {
                    format!(
                        "multi-part product ({}) changed production surfaces ({}) without executing a passing cross-part integration recipe ({})",
                        parts.join(", "),
                        surfaces.join(", "),
                        integration_ids.join(", ")
                    )
                } else {
                    format!(
                        "multi-part product ({}) changed cross-part contract boundary ({}) without executing a passing cross-part integration recipe ({})",
                        parts.join(", "),
                        touched_contract_files.join(", "),
                        integration_ids.join(", ")
                    )
                };
                let detail = format_teaching_detail(
                    &invariant,
                    "Expand the cross-part integration recipe `when` globs in pdd.json so it executes for touched product surfaces",
                    "pdd prove",
                );
                return MultiPartGuardResult {
                    applicable: true,
                    parts,
                    covered: false,
                    reasons: vec![format!(
                        "pdd.json:1 [multi-part-integration-not-executed] {detail}"
                    )],
                };
            }
        }
    }

    MultiPartGuardResult {
        applicable: true,
        parts,
        covered: true,
        reasons: Vec::new(),
    }
}

pub fn classify_verify_path_tier(tier: Option<&str>, scope: Option<&str>) -> &'static str {
    if let Some(raw) = tier {
        match raw.trim().to_ascii_lowercase().as_str() {
            "simulated" => return "simulated",
            "real-host" => return "real-host",
            "adversarial" => return "adversarial",
            _ => {}
        }
    }
    if let Some(sc) = scope {
        match sc.trim().to_ascii_lowercase().as_str() {
            "adversarial" | "break-it" => return "adversarial",
            "simulated" | "unit" => return "simulated",
            _ => {}
        }
    }
    "real-host"
}

pub fn classify_recipe_tier(recipe: &VerifyPathRecipe) -> &'static str {
    classify_verify_path_tier(recipe.tier(), recipe.scope())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ProofTierGroup {
    label: String,
    status: String,
    runs: Vec<String>,
}

impl ProofTierGroup {
    pub fn label(&self) -> &str {
        &self.label
    }

    pub fn status(&self) -> &str {
        &self.status
    }

    pub fn runs(&self) -> &[String] {
        &self.runs
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ProofTiersSummary {
    simulated: ProofTierGroup,
    #[serde(rename = "realHost")]
    real_host: ProofTierGroup,
    adversarial: ProofTierGroup,
}

impl ProofTiersSummary {
    pub fn simulated(&self) -> &ProofTierGroup {
        &self.simulated
    }

    pub fn real_host(&self) -> &ProofTierGroup {
        &self.real_host
    }

    pub fn adversarial(&self) -> &ProofTierGroup {
        &self.adversarial
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ProofTierTestInput<'a> {
    pub command: &'a str,
    pub ok: bool,
    pub timed_out: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ProofTierPathInput<'a> {
    pub id: &'a str,
    pub tier: Option<&'a str>,
    pub scope: Option<&'a str>,
    pub status: &'a str,
}

fn summarize_tier_group(
    label: &str,
    test_result: Option<&ProofTierTestInput<'_>>,
    paths: &[&ProofTierPathInput<'_>],
) -> ProofTierGroup {
    let mut runs = Vec::new();
    let mut has_failed = false;
    let mut has_proved = false;
    let mut has_not_proved = false;

    if let Some(tr) = test_result {
        runs.push(tr.command.to_string());
        if tr.timed_out {
            has_not_proved = true;
        } else if tr.ok {
            has_proved = true;
        } else {
            has_failed = true;
        }
    }
    for entry in paths {
        runs.push(entry.id.to_string());
        if entry.status == "failed" {
            has_failed = true;
        } else if entry.status == "proved" {
            has_proved = true;
        } else {
            has_not_proved = true;
        }
    }

    let status = if has_failed {
        "Failed"
    } else if has_proved && !has_not_proved {
        "Proved"
    } else {
        "Not proved"
    };
    ProofTierGroup {
        label: label.to_string(),
        status: status.to_string(),
        runs,
    }
}

pub fn summarize_proof_tiers(
    test_result: Option<&ProofTierTestInput<'_>>,
    path_results: &[ProofTierPathInput<'_>],
) -> ProofTiersSummary {
    let mut simulated_paths = Vec::new();
    let mut real_host_paths = Vec::new();
    let mut adversarial_paths = Vec::new();
    for entry in path_results {
        match classify_verify_path_tier(entry.tier, entry.scope) {
            "adversarial" => adversarial_paths.push(entry),
            "simulated" => simulated_paths.push(entry),
            _ => real_host_paths.push(entry),
        }
    }
    ProofTiersSummary {
        simulated: summarize_tier_group("simulated", test_result, &simulated_paths),
        real_host: summarize_tier_group("real-host run", None, &real_host_paths),
        adversarial: summarize_tier_group("adversarial run", None, &adversarial_paths),
    }
}

pub fn format_proof_tiers_line(tiers: &ProofTiersSummary) -> String {
    format!(
        "Proof tiers: {}={}, {}={}, {}={}",
        tiers.simulated.label,
        tiers.simulated.status,
        tiers.real_host.label,
        tiers.real_host.status,
        tiers.adversarial.label,
        tiers.adversarial.status
    )
}

#[cfg(test)]
mod tests;

// Prompt: prompts/cli/prove.prompt.md

use crate::ownership::is_test_owned_path;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_exec;
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::subprocess::find_executable_on_path;
use pdd_infra::test_paths::{
    is_configured_test_path, is_non_production_pyproject_edit, read_pytest_testpaths,
};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
use std::io::IsTerminal;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

const MAX_VERIFY_PATHS: usize = 100;
const PROOF_TIERS: &[&str] = &["simulated", "local-live", "real-host", "adversarial"];
const VERIFY_KEYS: &[&str] = &[
    "test",
    "test_paths",
    "timeout_minutes",
    "trust_files",
    "required_tiers",
    "checks",
    "paths",
    "formal_command",
];
#[derive(Debug, Clone)]
pub struct VerifyPathRecipe {
    id: String,
    name: String,
    scope: Option<String>,
    tier: Option<String>,
    when: Vec<String>,
    matchers: Vec<GlobMatcher>,
    run: String,
    needs: Vec<String>,
    legacy_path: bool,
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

    pub fn is_legacy_path(&self) -> bool {
        self.legacy_path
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

mod tiers;
pub use tiers::{
    classify_verify_path_tier, format_proof_tiers_line, summarize_proof_tiers, ProofTierGroup,
    ProofTierPathInput, ProofTierTestInput, ProofTiersSummary,
};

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
    test_paths: Vec<String>,
    test_path_matchers: Vec<GlobMatcher>,
    trust_files: Vec<String>,
    trust_file_matchers: Vec<GlobMatcher>,
    required_tiers: Vec<String>,
    formal_command: Option<String>,
    timeout_minutes: Option<i32>,
    paths: Vec<VerifyPathRecipe>,
    errors: Vec<String>,
    warnings: Vec<String>,
    load_status: VerifyLoadStatus,
}

impl VerifyConfig {
    pub fn empty(source: Option<String>, load_status: VerifyLoadStatus) -> Self {
        Self {
            configured: false,
            source,
            test: None,
            test_paths: Vec::new(),
            test_path_matchers: Vec::new(),
            trust_files: Vec::new(),
            trust_file_matchers: Vec::new(),
            required_tiers: Vec::new(),
            formal_command: None,
            timeout_minutes: None,
            paths: Vec::new(),
            errors: Vec::new(),
            warnings: Vec::new(),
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

    pub fn timeout_minutes(&self) -> Option<i32> {
        self.timeout_minutes
    }

    pub fn test_paths(&self) -> &[String] {
        &self.test_paths
    }

    pub fn trust_files(&self) -> &[String] {
        &self.trust_files
    }

    pub fn required_tiers(&self) -> &[String] {
        &self.required_tiers
    }

    pub fn matched_trust_files(&self, touched_files: &[String]) -> Vec<String> {
        if self.trust_file_matchers.is_empty() {
            return Vec::new();
        }
        touched_files
            .iter()
            .filter(|raw| {
                let norm = raw.trim();
                let norm = norm.strip_prefix("./").unwrap_or(norm);
                !norm.is_empty() && self.trust_file_matchers.iter().any(|m| m.matches(norm))
            })
            .cloned()
            .collect()
    }

    pub fn matches_test_paths(&self, touched_files: &[String]) -> bool {
        self.test_path_matchers.is_empty()
            || touched_files.iter().any(|raw| {
                let norm = raw.trim();
                let norm = norm.strip_prefix("./").unwrap_or(norm);
                !norm.is_empty() && self.test_path_matchers.iter().any(|m| m.matches(norm))
            })
    }

    pub fn formal_command(&self) -> Option<&str> {
        self.formal_command.as_deref()
    }

    pub fn paths(&self) -> &[VerifyPathRecipe] {
        &self.paths
    }

    /// Alias for `paths()` covering both `verify.checks[]` and `verify.paths[]`.
    pub fn checks(&self) -> &[VerifyPathRecipe] {
        &self.paths
    }

    /// True when at least one recipe was declared under explicit `verify.checks[]`
    /// (as opposed to legacy `verify.paths[]`).
    pub fn has_explicit_checks(&self) -> bool {
        self.paths.iter().any(|r| !r.legacy_path)
    }

    /// Recipes declared explicitly under `verify.checks[]` (excluding legacy `verify.paths[]`).
    pub fn explicit_checks(&self) -> impl Iterator<Item = &VerifyPathRecipe> {
        self.paths.iter().filter(|r| !r.legacy_path)
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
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

pub fn is_production_surface_file(file_path: &str) -> bool {
    static NON_SURFACE_RE: OnceLock<Regex> = OnceLock::new();
    if !is_canonical_repo_path(file_path) || is_test_owned_path(file_path) {
        return false;
    }
    let re = NON_SURFACE_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:\.github|docs|prompts|user_stories|pdd/stories|contracts|verify)/|\.prompt\.md$|\.mdx?$|^(?:README|CHANGELOG|LICENSE|AGENTS|CLAUDE)(?:\.[^/]+)?$|^CODEOWNERS$|^(?:pdd|pdd-workspace|pdd-bindings|pdd-source)\.json$|(?:^|/)(?:__pycache__|\.pytest_cache|node_modules|\.venv|venv)/|\.(?:pyc|pyo)$|(?:^|/)(?:\.DS_Store|\.gitignore)$")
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

fn parse_optional_test_paths(
    sec_obj: &serde_json::Map<String, Value>,
    source_path: &str,
    errors: &mut Vec<String>,
) -> (Vec<String>, Vec<GlobMatcher>) {
    let Some(val) = sec_obj.get("test_paths") else {
        return (Vec::new(), Vec::new());
    };
    let Some(arr) = val.as_array() else {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" must be a non-empty array of glob patterns."
        ));
        return (Vec::new(), Vec::new());
    };
    if arr.is_empty() {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" must be a non-empty array of glob patterns."
        ));
        return (Vec::new(), Vec::new());
    }
    if arr.len() > MAX_VERIFY_PATHS {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" exceeds the maximum of {MAX_VERIFY_PATHS} entries."
        ));
        return (Vec::new(), Vec::new());
    }
    let mut globs = Vec::with_capacity(arr.len());
    for entry in arr {
        let Some(raw) = entry.as_str().map(str::trim).filter(|s| !s.is_empty()) else {
            errors.push(format!(
                "{source_path}: \"verify.test_paths\" must be a non-empty array of glob patterns."
            ));
            return (Vec::new(), Vec::new());
        };
        globs.push(raw.to_string());
    }
    let compiled: Option<Vec<GlobMatcher>> =
        globs.iter().map(|g| compile_glob_matcher(g)).collect();
    let Some(matchers) = compiled else {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" contains an invalid or oversized glob."
        ));
        return (Vec::new(), Vec::new());
    };
    (globs, matchers)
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

    let mut warnings = Vec::new();
    let mut errors = retired_errors;
    if val.get("verify").is_some() {
        for key in sec_obj
            .keys()
            .filter(|key| key.as_str() != "formal_targets" && !VERIFY_KEYS.contains(&key.as_str()))
        {
            if matches!(
                key.as_str(),
                "report" | "mutation_command" | "external" | "perf" | "integration_exclude_parts"
            ) {
                warnings.push(format!("{source_path}: retired setting verify.{key} is ignored. Move any required commands into verify.checks[]."));
                continue;
            }
            errors.push(format!(
                "{source_path}: unknown verification setting \"verify.{key}\"."
            ));
        }
    }
    let timeout_minutes = sec_obj.get("timeout_minutes").and_then(|value| {
        match value.as_i64() {
            Some(minutes @ 1..=120) => Some(minutes as i32),
            _ => {
                errors.push(format!("{source_path}: \"verify.timeout_minutes\" must be a whole number from 1 to 120."));
                None
            }
        }
    });
    let mut test = None;
    if let Some(v) = sec_obj.get("test") {
        match v.as_str().map(str::trim).filter(|s| !s.is_empty()) {
            Some(s) => test = Some(s.to_string()),
            None => errors.push(format!(
                "{source_path}: \"verify.test\" must be a nonblank command string."
            )),
        }
    }
    let (test_paths, test_path_matchers) =
        parse_optional_test_paths(sec_obj, source_path, &mut errors);
    let mut trust_files = Vec::new();
    let mut trust_file_matchers = Vec::new();
    if let Some(tf_val) = sec_obj.get("trust_files") {
        if let Some(arr) = tf_val.as_array() {
            for (idx, item) in arr.iter().enumerate() {
                match item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                    Some(pat) => match compile_glob_matcher(pat) {
                        Some(m) => {
                            trust_files.push(pat.to_string());
                            trust_file_matchers.push(m);
                        }
                        None => errors.push(format!(
                            "{source_path}: verify.trust_files[{idx}] contains an invalid or oversized glob."
                        )),
                    },
                    None => errors.push(format!(
                        "{source_path}: verify.trust_files[{idx}] must be a nonblank glob string."
                    )),
                }
            }
        } else {
            errors.push(format!(
                "{source_path}: \"verify.trust_files\" must be an array of glob strings."
            ));
        }
    }
    let mut required_tiers = Vec::new();
    if let Some(rt_val) = sec_obj.get("required_tiers") {
        if let Some(arr) = rt_val.as_array() {
            if arr.is_empty() {
                errors.push(format!(
                    "{source_path}: \"verify.required_tiers\" must be a non-empty array of proof tier names."
                ));
            } else {
                let mut seen_tiers = HashSet::new();
                for (idx, item) in arr.iter().enumerate() {
                    let normalized = item
                        .as_str()
                        .map(|s| s.trim().to_ascii_lowercase())
                        .filter(|s| !s.is_empty());
                    match normalized {
                        Some(tier) if PROOF_TIERS.contains(&tier.as_str()) => {
                            if !seen_tiers.insert(tier.clone()) {
                                errors.push(format!(
                                    "{source_path}: duplicate verify.required_tiers entry \"{tier}\"."
                                ));
                            } else {
                                required_tiers.push(tier);
                            }
                        }
                        _ => errors.push(format!(
                            "{source_path}: verify.required_tiers[{idx}] must be one of simulated, local-live, real-host, adversarial."
                        )),
                    }
                }
            }
        } else {
            errors.push(format!(
                "{source_path}: \"verify.required_tiers\" must be an array of proof tier names."
            ));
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
    let mut paths = Vec::new();
    let mut seen_ids = HashSet::new();
    for field in ["checks", "paths"] {
        if let Some(paths_val) = sec_obj.get(field) {
            if let Some(arr) = paths_val.as_array() {
                if paths.len() + arr.len() > MAX_VERIFY_PATHS {
                    errors.push(format!(
                        "{source_path}: \"verify.{field}\" exceeds the maximum of {MAX_VERIFY_PATHS} entries."
                    ));
                } else {
                    for (i, item) in arr.iter().enumerate() {
                        let Some(obj) = item.as_object() else {
                            errors.push(format!(
                                "{source_path}: verify.{field}[{i}] must be an object."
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
                                "{source_path}: verify.{field}[{i}].id must be a valid identifier."
                            ));
                            continue;
                        }
                        if !seen_ids.insert(id.to_string()) {
                            errors.push(format!(
                                "{source_path}: duplicate verify.{field} id \"{id}\"."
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
                                "{source_path}: verify.{field}[\"{id}\"].when must be a non-empty glob or array of globs."
                            ));
                            continue;
                        };
                        let matchers: Option<Vec<GlobMatcher>> =
                            when_list.iter().map(|g| compile_glob_matcher(g)).collect();
                        let Some(compiled_matchers) = matchers else {
                            errors.push(format!(
                                "{source_path}: verify.{field}[\"{id}\"].when contains an invalid or oversized glob."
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
                                "{source_path}: verify.{field}[\"{id}\"].run must be a nonblank command string."
                            ));
                            continue;
                        }

                        let mut scope = None;
                        if let Some(sc_val) = obj.get("scope") {
                            match sc_val.as_str().map(str::trim).filter(|s| id_re.is_match(s)) {
                                Some(s) => scope = Some(s.to_ascii_lowercase()),
                                None => {
                                    errors.push(format!(
                                        "{source_path}: verify.{field}[\"{id}\"].scope must be a valid identifier."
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
                                    "{source_path}: verify.{field}[\"{id}\"].tier must be one of \"simulated\", \"local-live\", \"real-host\", or \"adversarial\"."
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
                            let valid_needs = raw_needs
                                .filter(|list| list.iter().all(|c| id_re.is_match(c.trim())));
                            let Some(list) = valid_needs else {
                                errors.push(format!(
                                    "{source_path}: verify.{field}[\"{id}\"].needs must be an array of capability identifiers."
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
                            tier,
                            when: when_list,
                            matchers: compiled_matchers,
                            run: run.to_string(),
                            needs,
                            legacy_path: field == "paths",
                        });
                    }
                }
            } else {
                errors.push(format!(
                    "{source_path}: \"verify.{field}\" must be an array of path recipe objects."
                ));
            }
        }
    }

    let configured = test.is_some()
        || !test_paths.is_empty()
        || !trust_files.is_empty()
        || !required_tiers.is_empty()
        || timeout_minutes.is_some()
        || formal_command.is_some()
        || !paths.is_empty()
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
        test_paths,
        test_path_matchers,
        trust_files,
        trust_file_matchers,
        required_tiers,
        formal_command,
        timeout_minutes,
        paths,
        errors,
        warnings,
        load_status,
    }
}

/// Validate the verification section of a complete project configuration.
pub fn validate_verify_config(raw: &Value, source_path: &str) -> VerifyConfig {
    if raw.is_object() && raw.get("verify").is_none() {
        let mut config =
            VerifyConfig::empty(Some(source_path.to_string()), VerifyLoadStatus::Absent);
        config.errors = retired_formal_target_errors(raw, &Value::Null, source_path);
        if !config.errors.is_empty() {
            config.configured = true;
            config.load_status = VerifyLoadStatus::Invalid;
        }
        return config;
    }
    parse_verify_config(Some(raw), source_path)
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
            if trimmed.is_empty() {
                return VerifyConfig::empty(Some(src), VerifyLoadStatus::Absent);
            }
            if !trimmed.starts_with("100644 ") && !trimmed.starts_with("100755 ") {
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
        Ok(val) => validate_verify_config(&val, &source_path),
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
    if !cap.is_empty()
        && cap != "."
        && cap != ".."
        && !cap.contains(':')
        && !cap.contains('/')
        && !cap.contains('\\')
        && !cap.chars().any(char::is_whitespace)
    {
        let env_bt: BTreeMap<String, String> = env_map
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        return find_executable_on_path(cap, &env_bt).is_some();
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

pub fn classify_recipe_tier(recipe: &VerifyPathRecipe) -> &'static str {
    classify_verify_path_tier(recipe.tier(), recipe.scope())
}

#[cfg(test)]
mod tests;

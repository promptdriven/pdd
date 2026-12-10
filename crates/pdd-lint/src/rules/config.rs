use crate::rules::RawFinding;
use pdd_core::cli_version::{current_cli_version, evaluate_cli_version_from_value};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_show, merge_base, resolve_commit, resolve_default_base_ref};
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::is_canonical_repo_path;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

fn rule_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9_.-]{0,63}$").expect("valid regex"))
}

fn is_valid_severity(s: &str) -> bool {
    matches!(s, "off" | "warn" | "error")
}

fn is_removed_legacy_key(k: &str) -> bool {
    matches!(
        k,
        "commands" | "mutation_command" | "custom_rules" | "scenario"
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PromptHealthLimits {
    pub max_bytes: usize,
    pub max_lines: usize,
    pub dense_min_bytes: usize,
    pub max_mean_prose_bytes: usize,
    pub max_prose_chars: usize,
    pub max_json_line_chars: usize,
    pub min_duplicate_files: usize,
}

impl Default for PromptHealthLimits {
    fn default() -> Self {
        Self {
            max_bytes: 32 * 1024,
            max_lines: 500,
            dense_min_bytes: 16 * 1024,
            max_mean_prose_bytes: 220,
            max_prose_chars: 1_500,
            max_json_line_chars: 500,
            min_duplicate_files: 3,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ProjectLintConfig {
    configured: bool,
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
    prompt_health: PromptHealthLimits,
    denied_rules: HashSet<String>,
    ignore_paths: BTreeMap<String, GlobMatcher>,
    config_errors: Vec<RawFinding>,
    json_errors: Vec<RawFinding>,
    version_findings: Vec<RawFinding>,
    notes: Vec<String>,
}

impl ProjectLintConfig {
    pub fn is_configured(&self) -> bool {
        self.configured
    }

    pub fn disabled_rules(&self) -> &HashSet<String> {
        &self.disabled_rules
    }

    pub fn rule_severities(&self) -> &HashMap<String, String> {
        &self.rule_severities
    }

    pub(crate) fn prompt_health(&self) -> PromptHealthLimits {
        self.prompt_health
    }

    pub fn config_errors(&self) -> &[RawFinding] {
        &self.config_errors
    }

    pub fn json_errors(&self) -> &[RawFinding] {
        &self.json_errors
    }

    pub fn version_findings(&self) -> &[RawFinding] {
        &self.version_findings
    }

    pub fn notes(&self) -> &[String] {
        &self.notes
    }

    pub(crate) fn effective_policy(&self, base: Option<&BaseTrustedOverrides>) -> LintPolicy {
        let mut policy = match base {
            Some(base) => merge_base_trusted_policy(self, base),
            None => LintPolicy {
                disabled: self.disabled_rules.clone(),
                severities: self.rule_severities.clone(),
                ignore_paths: self.ignore_paths.clone(),
                untrusted: Vec::new(),
            },
        };
        for id in self
            .denied_rules
            .iter()
            .chain(base.into_iter().flat_map(|b| &b.denied_rules))
        {
            let severity = policy.severities.entry(id.clone()).or_default();
            if severity != "off" {
                *severity = "error".to_string();
            }
        }
        policy
    }
}

#[derive(Debug, Clone, Default)]
pub struct BaseTrustedOverrides {
    base_available: bool,
    base_sha: Option<String>,
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
    prompt_health: PromptHealthLimits,
    denied_rules: HashSet<String>,
    ignore_paths: BTreeMap<String, GlobMatcher>,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct LintPolicy {
    pub(crate) disabled: HashSet<String>,
    pub(crate) severities: HashMap<String, String>,
    ignore_paths: BTreeMap<String, GlobMatcher>,
    pub(crate) untrusted: Vec<String>,
}

impl LintPolicy {
    pub(crate) fn ignores(&self, path: &str) -> bool {
        self.ignore_paths
            .values()
            .any(|pattern| pattern.matches(path))
    }
}

impl BaseTrustedOverrides {
    pub fn base_available(&self) -> bool {
        self.base_available
    }

    pub fn base_sha(&self) -> Option<&str> {
        self.base_sha.as_deref()
    }

    pub fn disabled_rules(&self) -> &HashSet<String> {
        &self.disabled_rules
    }

    pub fn rule_severities(&self) -> &HashMap<String, String> {
        &self.rule_severities
    }

    pub(crate) fn prompt_health(&self) -> PromptHealthLimits {
        self.prompt_health
    }
}

#[derive(Default)]
struct ConfigAccumulator {
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
    prompt_health: PromptHealthLimits,
    denied_rules: HashSet<String>,
    ignore_paths: BTreeMap<String, GlobMatcher>,
    config_errors: Vec<RawFinding>,
    json_errors: Vec<RawFinding>,
    version_findings: Vec<RawFinding>,
    notes: Vec<String>,
}

impl ConfigAccumulator {
    fn push_config_error(&mut self, finding: RawFinding) {
        self.config_errors.push(finding);
    }

    fn push_json_error(&mut self, finding: RawFinding) {
        self.json_errors.push(finding);
    }

    fn check_cli_version(&mut self, parsed: &Value, running_version: &str) {
        let check = evaluate_cli_version_from_value(parsed, running_version);
        if check.is_drift() {
            self.version_findings.push(RawFinding::new(
                "pdd.json",
                1,
                0,
                "cli-version-drift",
                "cli version",
                "warn",
                check
                    .message
                    .unwrap_or_else(|| "Running pdd version does not satisfy pdd.json".to_string()),
                check.remediation,
            ));
        } else if check.is_invalid() {
            self.version_findings.push(RawFinding::new(
                "pdd.json",
                1,
                0,
                "invalid-cli-version-constraint",
                "cli version",
                "warn",
                check
                    .message
                    .unwrap_or_else(|| "Malformed CLI version constraint in pdd.json".to_string()),
                check.remediation,
            ));
        }
    }

    fn add_config_error(&mut self, source_path: &str, detail: String) {
        self.config_errors.push(RawFinding::new(
            source_path,
            1,
            0,
            "lint-config-invalid",
            "lint config",
            "error",
            detail,
            Some(format!(
                "Fix the \"lint\" configuration in {source_path} (see `pdd help lint`)"
            )),
        ));
    }

    fn merge_prompt_health(&mut self, value: &Value, source_path: &str) {
        let Some(thresholds) = value.as_object() else {
            self.add_config_error(
                source_path,
                format!("\"lint.prompt_health\" in {source_path} must be a JSON object."),
            );
            return;
        };
        for (key, value) in thresholds {
            let limits = &mut self.prompt_health;
            let slot = match key.as_str() {
                "max_bytes" => &mut limits.max_bytes,
                "max_lines" => &mut limits.max_lines,
                "dense_min_bytes" => &mut limits.dense_min_bytes,
                "max_mean_prose_bytes" => &mut limits.max_mean_prose_bytes,
                "max_prose_chars" => &mut limits.max_prose_chars,
                "max_json_line_chars" => &mut limits.max_json_line_chars,
                "min_duplicate_files" => &mut limits.min_duplicate_files,
                _ => {
                    self.add_config_error(
                        source_path,
                        format!("Unknown \"lint.prompt_health.{key}\" in {source_path}."),
                    );
                    continue;
                }
            };
            let min = if key == "min_duplicate_files" { 2 } else { 1 };
            if let Some(limit) = value
                .as_u64()
                .and_then(|limit| usize::try_from(limit).ok())
                .filter(|&limit| limit >= min)
            {
                *slot = limit;
            } else {
                self.add_config_error(
                    source_path,
                    format!(
                        "\"lint.prompt_health.{key}\" in {source_path} must be an integer from {min} to {}.",
                        usize::MAX
                    ),
                );
            }
        }
    }

    fn read_rule_ids(&mut self, value: &Value, key: &str, source_path: &str) -> HashSet<String> {
        let ids = value.as_array().and_then(|items| {
            items
                .iter()
                .map(|item| {
                    item.as_str()
                        .filter(|id| rule_id_re().is_match(id))
                        .map(str::to_owned)
                })
                .collect()
        });
        ids.unwrap_or_else(|| {
            self.add_config_error(
                source_path,
                format!("\"lint.{key}\" in {source_path} must be an array of valid rule IDs."),
            );
            HashSet::new()
        })
    }

    fn merge_section(&mut self, raw_lint: &Value, source_path: &str) {
        let Some(obj) = raw_lint.as_object() else {
            self.add_config_error(
                source_path,
                format!("\"lint\" in {source_path} must be a JSON object."),
            );
            return;
        };

        for (key, val) in obj {
            if is_removed_legacy_key(key) && !val.is_null() {
                self.notes.push(format!(
                    "Note: {source_path}: \"lint.{key}\" is ignored by pdd lint."
                ));
            }
        }

        if let Some(value) = obj.get("disable") {
            self.disabled_rules = self.read_rule_ids(value, "disable", source_path);
        }
        if let Some(value) = obj.get("deny") {
            self.denied_rules = self.read_rule_ids(value, "deny", source_path);
        }
        if let Some(value) = obj.get("ignore_paths") {
            let patterns = value.as_array().and_then(|items| {
                items
                    .iter()
                    .map(|item| {
                        let path = item.as_str()?;
                        let path = path.strip_prefix("./").unwrap_or(path);
                        if path.trim() != path || !is_canonical_repo_path(path) {
                            return None;
                        }
                        let matcher = compile_glob_matcher(path)?;
                        Some((matcher.raw().to_owned(), matcher))
                    })
                    .collect()
            });
            if let Some(patterns) = patterns {
                self.ignore_paths = patterns;
            } else {
                self.add_config_error(
                    source_path,
                    format!("\"lint.ignore_paths\" in {source_path} must be an array of valid repository-relative glob patterns."),
                );
            }
        }

        if let Some(rules_val) = obj.get("rules") {
            match rules_val.as_object() {
                Some(rules_map) => {
                    for (rule_id, sev_val) in rules_map {
                        let valid_sev = sev_val.as_str().is_some_and(is_valid_severity);
                        if !rule_id_re().is_match(rule_id) || !valid_sev {
                            self.add_config_error(
                                source_path,
                                format!(
                                    "Invalid \"lint.rules\" entry \"{rule_id}\" in {source_path} (severity must be \"off\", \"warn\", or \"error\")."
                                ),
                            );
                            continue;
                        }
                        if let Some(sev) = sev_val.as_str() {
                            self.rule_severities
                                .insert(rule_id.clone(), sev.to_string());
                        }
                    }
                }
                None => {
                    self.add_config_error(
                        source_path,
                        format!(
                            "\"lint.rules\" in {source_path} must be an object mapping rule IDs to \"off\" | \"warn\" | \"error\"."
                        ),
                    );
                }
            }
        }

        if let Some(value) = obj.get("prompt_health") {
            self.merge_prompt_health(value, source_path);
        }
    }

    fn finalize(self, configured: bool) -> ProjectLintConfig {
        ProjectLintConfig {
            configured,
            disabled_rules: self.disabled_rules,
            rule_severities: self.rule_severities,
            prompt_health: self.prompt_health,
            denied_rules: self.denied_rules,
            ignore_paths: self.ignore_paths,
            config_errors: self.config_errors,
            json_errors: self.json_errors,
            version_findings: self.version_findings,
            notes: self.notes,
        }
    }
}

pub fn load_project_lint_config_from_value(value: &Value) -> ProjectLintConfig {
    load_project_lint_config_from_value_with_version(value, current_cli_version())
}

pub fn load_project_lint_config_from_value_with_version(
    value: &Value,
    running_version: &str,
) -> ProjectLintConfig {
    let Some(obj) = value.as_object() else {
        return ProjectLintConfig::default();
    };
    let mut acc = ConfigAccumulator::default();
    acc.check_cli_version(value, running_version);
    let raw_lint = if let Some(inner) = obj.get("lint") {
        if inner.is_null() {
            return acc.finalize(false);
        }
        inner
    } else {
        value
    };
    acc.merge_section(raw_lint, "pdd.json");
    acc.finalize(true)
}

pub fn load_project_lint_config(root: &Path) -> ProjectLintConfig {
    load_project_lint_config_with_version(root, current_cli_version())
}

pub fn load_project_lint_config_with_version(
    root: &Path,
    running_version: &str,
) -> ProjectLintConfig {
    let Ok(real_root) = fs::canonicalize(root) else {
        return ProjectLintConfig::default();
    };
    let mut acc = ConfigAccumulator::default();
    match fs::symlink_metadata(real_root.join("pdd.json")) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                acc.push_config_error(RawFinding::new(
                    "pdd.json",
                    1,
                    0,
                    "lint-config-invalid",
                    "lint config",
                    "error",
                    "pdd.json must be a regular file, not a symlink.",
                    Some(
                        "Replace the symlink pdd.json with a regular file inside the repository"
                            .to_string(),
                    ),
                ));
                return acc.finalize(true);
            }
        }
        Err(_) => return ProjectLintConfig::default(),
    }

    let Some(raw_text) = read_safe_utf8(&real_root, "pdd.json", DEFAULT_MAX_FILE_BYTES) else {
        return ProjectLintConfig::default();
    };
    let parsed: Value = match serde_json::from_str(&raw_text) {
        Ok(v) => v,
        Err(_) => {
            acc.push_json_error(RawFinding::new(
                "pdd.json",
                1,
                0,
                "invalid-json",
                "json syntax",
                "error",
                "pdd.json contains invalid JSON.",
                Some("Repair the JSON syntax in pdd.json".to_string()),
            ));
            return acc.finalize(true);
        }
    };
    acc.check_cli_version(&parsed, running_version);
    if let Some(lint_val) = parsed
        .as_object()
        .and_then(|o| o.get("lint"))
        .filter(|v| !v.is_null())
    {
        acc.merge_section(lint_val, "pdd.json");
        return acc.finalize(true);
    }
    acc.finalize(false)
}

pub fn load_base_trusted_lint_overrides(
    root: &Path,
    base_ref: Option<&str>,
) -> BaseTrustedOverrides {
    let Ok(real_root) = fs::canonicalize(root) else {
        return BaseTrustedOverrides::default();
    };
    let ref_name = base_ref
        .map(str::to_string)
        .or_else(|| resolve_default_base_ref(&real_root));
    let Some(ref_name) = ref_name else {
        return BaseTrustedOverrides::default();
    };
    let Some(commit) = resolve_commit(&real_root, &ref_name) else {
        return BaseTrustedOverrides::default();
    };
    let Some(base_sha) = merge_base(&real_root, "HEAD", &commit) else {
        return BaseTrustedOverrides::default();
    };

    let mut acc = ConfigAccumulator::default();
    if let Ok(pkg_raw) = git_show(&real_root, &format!("{base_sha}:pdd.json")) {
        if let Ok(parsed) = serde_json::from_str::<Value>(&pkg_raw) {
            if let Some(lint_val) = parsed
                .as_object()
                .and_then(|o| o.get("lint"))
                .filter(|v| v.is_object())
            {
                let src = format!("{base_sha}:pdd.json");
                acc.merge_section(lint_val, &src);
            }
        }
    }

    BaseTrustedOverrides {
        base_available: true,
        base_sha: Some(base_sha),
        disabled_rules: acc.disabled_rules,
        rule_severities: acc.rule_severities,
        prompt_health: acc.prompt_health,
        denied_rules: acc.denied_rules,
        ignore_paths: acc.ignore_paths,
    }
}

fn merge_base_trusted_policy(
    lint_config: &ProjectLintConfig,
    base_trusted: &BaseTrustedOverrides,
) -> LintPolicy {
    let mut effective_disabled = base_trusted.disabled_rules.clone();
    let mut effective_severities = base_trusted.rule_severities.clone();
    let mut untrusted: Vec<String> = Vec::new();

    if lint_config.prompt_health != base_trusted.prompt_health {
        untrusted.push("lint.prompt_health".to_string());
    }

    for id in &lint_config.disabled_rules {
        if !base_trusted.disabled_rules.contains(id) {
            untrusted.push(format!("lint.disable:{id}"));
        }
    }
    for (id, sev) in &lint_config.rule_severities {
        let base_sev = base_trusted
            .rule_severities
            .get(id)
            .map(String::as_str)
            .unwrap_or("");
        if sev == "error" {
            effective_severities.insert(id.clone(), "error".to_string());
            effective_disabled.remove(id);
        } else if sev != base_sev {
            untrusted.push(format!("lint.rules.{id}={sev}"));
        }
    }

    for pattern in lint_config.ignore_paths.keys() {
        if !base_trusted.ignore_paths.contains_key(pattern) {
            untrusted.push(format!("lint.ignore_paths:{pattern}"));
        }
    }
    untrusted.sort();
    LintPolicy {
        disabled: effective_disabled,
        severities: effective_severities,
        ignore_paths: base_trusted.ignore_paths.clone(),
        untrusted,
    }
}

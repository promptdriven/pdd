use crate::rules::RawFinding;
use pdd_core::verify_paths::parse_verify_config;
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

const VERIFY_RECIPE_EXAMPLE: &str = r#"{"id": "smoke", "when": ["src/**"], "run": "npm test"}"#;

/// One concrete fix per error the authoritative verify parser can report.
fn verify_error_fix(error: &str) -> String {
    if error.contains("no longer supported") {
        return "Remove the key; pdd decides whether a formal test is code-bound from its imports and subprocess calls, not from declared target files".to_string();
    }
    if error.contains("verify.paths[") && error.contains("must be an object") {
        return format!("Replace the entry with a recipe object like {VERIFY_RECIPE_EXAMPLE}");
    }
    if error.contains(".id must be a valid identifier") {
        return "Give each entry an id of 1-64 characters from A-Z a-z 0-9 _ . : - starting with a letter or digit".to_string();
    }
    if error.contains("duplicate verify.") {
        return "Use one unique id per entry; merge or rename the duplicate".to_string();
    }
    if error.contains(".when contains an invalid or oversized glob") {
        return "Simplify the when glob: use repository-relative patterns such as \"src/**\" with few wildcards".to_string();
    }
    if error.contains(".when must be") {
        return "Set when to a non-empty glob string or array of globs, for example \"src/**\" or [\"src/**\", \"test/**\"]".to_string();
    }
    if error.contains(".run must be") {
        return "Set run to the nonblank command that proves this path, for example \"npm test\""
            .to_string();
    }
    if error.contains(".tier must be") {
        return "Set tier to \"simulated\", \"real-host\", or \"adversarial\"".to_string();
    }
    if error.contains(".scope must be") {
        return "Set scope to a short identifier such as \"unit\", \"integration\", or \"e2e\""
            .to_string();
    }
    if error.contains(".needs must be") {
        return "Set needs to an array of capability identifiers, for example [\"browser\"] or [\"node\", \"python3\"]"
            .to_string();
    }
    if error.contains("\"verify.paths\" must be an array") {
        return format!(
            "Set verify.paths to an array of recipe objects like [{VERIFY_RECIPE_EXAMPLE}]"
        );
    }
    if error.contains("\"verify\" must be a JSON object") {
        return format!(
            "Set \"verify\" to an object, for example {{\"paths\": [{VERIFY_RECIPE_EXAMPLE}]}}"
        );
    }
    if error.contains("verify.test") {
        return "Set verify.test to the repository test command, for example \"npm test\""
            .to_string();
    }
    if error.contains("verify.report") {
        return "Set verify.report to a repository-relative file path written by the test run"
            .to_string();
    }
    if error.contains("formal_command") {
        return "Set verify.formal_command to the nonblank command that runs the formal checks"
            .to_string();
    }
    if error.contains("mutation_command") {
        return "Set verify.mutation_command to the nonblank command that runs mutation checks"
            .to_string();
    }
    if error.contains("integration_exclude_parts") {
        return "Set verify.integration_exclude_parts to an array of nonblank part names, for example [\"docs\"]".to_string();
    }
    if error.contains("verify.external") {
        return "Fix the verify.external entry: id, run, and optional when/needs/timeout_ms/kind (\"cli\", \"web\", \"playwright\", or \"command\")".to_string();
    }
    if error.contains("verify.perf") {
        return "Fix the verify.perf entry: id, run, and optional when/needs/timeout_ms/metric/max_regression_pct/max_absolute_ms/min_delta_ms/samples".to_string();
    }
    if error.contains("exceeds the maximum") {
        return "Split or trim the list to stay within the documented maximum number of entries"
            .to_string();
    }
    "Fix the \"verify\" configuration in pdd.json (see the pdd skill's verification guide)"
        .to_string()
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
    notes: Vec<String>,
}

impl ConfigAccumulator {
    fn push_config_error(&mut self, finding: RawFinding) {
        self.config_errors.push(finding);
    }

    fn push_json_error(&mut self, finding: RawFinding) {
        self.json_errors.push(finding);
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

    /// Validate the already-read `pdd.json` `"verify"` value with the same parser
    /// `pdd prove` uses, so offline lint cannot pass where proof fails (#3842).
    /// This only reads the parser's errors: it never executes a recipe and never
    /// re-implements the schema.
    fn merge_verify_section(&mut self, root: &Value, source_path: &str) {
        let verify = parse_verify_config(Some(root), source_path);
        for error in verify.errors() {
            let unsupported = error.contains("no longer supported");
            self.config_errors.push(RawFinding::new(
                source_path,
                1,
                0,
                if unsupported {
                    "verify-config-unsupported"
                } else {
                    "verify-config-invalid"
                },
                "verify config",
                "error",
                error.clone(),
                Some(verify_error_fix(error)),
            ));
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
            notes: self.notes,
        }
    }
}

pub fn load_project_lint_config_from_value(value: &Value) -> ProjectLintConfig {
    let mut acc = ConfigAccumulator::default();
    acc.merge_verify_section(value, "pdd.json");
    let Some(obj) = value.as_object() else {
        return acc.finalize(false);
    };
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
    acc.merge_verify_section(&parsed, "pdd.json");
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

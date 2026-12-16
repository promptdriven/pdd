// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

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

fn valid_budget_cost_usd(raw: &str) -> bool {
    let trimmed = raw.trim();
    let clean = trimmed.strip_prefix('$').unwrap_or(trimmed);
    if clean.is_empty() {
        return false;
    }
    let (whole_str, frac_str) = match clean.split_once('.') {
        Some((w, f)) => {
            if f.contains('.') || f.is_empty() || f.len() > 6 {
                return false;
            }
            (w, f)
        }
        None => (clean, ""),
    };
    if whole_str.is_empty()
        || !whole_str.bytes().all(|b| b.is_ascii_digit())
        || !frac_str.bytes().all(|b| b.is_ascii_digit())
    {
        return false;
    }
    let Ok(whole) = whole_str.parse::<u64>() else {
        return false;
    };
    let mut frac_micros = 0u64;
    if !frac_str.is_empty() {
        let mut padded = frac_str.to_string();
        while padded.len() < 6 {
            padded.push('0');
        }
        frac_micros = padded.parse::<u64>().unwrap_or(0);
    }
    whole
        .checked_mul(1_000_000)
        .and_then(|w| w.checked_add(frac_micros))
        .is_some_and(|m| m > 0 && m <= 10_000_000_000)
}

fn canonical_rule(id: &str) -> &str {
    match id {
        "compact-scenario-warning" => "patch-null-deletes-key",
        "contract-missing" => "seed-file-missing",
        "diff-conflict-marker" => "conflict-marker",
        "lint-config-invalid" => "pdd-config-invalid",
        "story-criteria-missing" => "story-missing-criteria",
        "source-unavailable" => "source-missing",
        "invalid-predicate" | "compact-scenario-compile" => "invalid-check",
        "invalid-call-check" | "invalid-contains" => "unsupported-check",
        _ => id,
    }
}

fn is_valid_severity(s: &str) -> bool {
    matches!(s, "off" | "warn" | "error")
}

fn is_removed_legacy_key(k: &str) -> bool {
    matches!(
        k,
        "commands" | "mutation_command" | "custom_rules" | "scenario" | "prompt_health"
    )
}

#[derive(Debug, Clone, Default)]
pub struct ProjectLintConfig {
    configured: bool,
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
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
}

#[derive(Default)]
struct ConfigAccumulator {
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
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

    fn check_verify(&mut self, parsed: &Value) {
        let mut active = parsed.clone();
        for (section, key) in [("verify", "formal_targets"), ("formal", "target_files")] {
            if active
                .get_mut(section)
                .and_then(Value::as_object_mut)
                .and_then(|obj| obj.remove(key))
                .is_some()
            {
                self.config_errors.push(RawFinding::new(
                    "pdd.json",
                    1,
                    0,
                    "retired-verify-key",
                    "project config",
                    "warn",
                    format!("The retired setting {section}.{key} cannot establish code coverage."),
                    Some(format!(
                        "Remove {section}.{key} and run production code from the test"
                    )),
                ));
            }
        }
        if active.get("verify").is_some() {
            let verify = parse_verify_config(Some(&active), "pdd.json");
            for error in verify.errors() {
                self.add_config_error("pdd.json", error.clone());
            }
        }
    }

    fn check_budget_and_telemetry(&mut self, parsed: &Value) {
        let Some(root_obj) = parsed.as_object() else {
            return;
        };
        if let Some(budget_val) = root_obj.get("budget").filter(|v| !v.is_null()) {
            match budget_val.as_object() {
                None => {
                    self.add_config_error(
                        "pdd.json",
                        "\"budget\" in pdd.json must be a JSON object.".to_string(),
                    );
                }
                Some(bobj) => {
                    for key in bobj.keys() {
                        if !matches!(
                            key.as_str(),
                            "max_tokens" | "max_cost_usd" | "max_consecutive_retries"
                        ) {
                            self.add_config_error(
                                "pdd.json",
                                format!("Unknown \"budget.{key}\" key in pdd.json."),
                            );
                        }
                    }
                    if let Some(v) = bobj.get("max_tokens").filter(|v| !v.is_null()) {
                        if !v.as_u64().is_some_and(|n| (1..=1_000_000_000).contains(&n)) {
                            self.add_config_error(
                                "pdd.json",
                                "\"budget.max_tokens\" in pdd.json must be an integer between 1 and 1000000000.".to_string(),
                            );
                        }
                    }
                    if let Some(v) = bobj.get("max_cost_usd").filter(|v| !v.is_null()) {
                        let raw = v
                            .as_str()
                            .map(str::to_string)
                            .or_else(|| v.is_number().then(|| v.to_string()));
                        if !raw.as_deref().is_some_and(valid_budget_cost_usd) {
                            self.add_config_error(
                                "pdd.json",
                                "\"budget.max_cost_usd\" in pdd.json must be a positive USD amount up to 10000 (at most 6 decimal places).".to_string(),
                            );
                        }
                    }
                    if let Some(v) = bobj.get("max_consecutive_retries").filter(|v| !v.is_null()) {
                        if !v.as_u64().is_some_and(|n| (1..=100).contains(&n)) {
                            self.add_config_error(
                                "pdd.json",
                                "\"budget.max_consecutive_retries\" in pdd.json must be an integer between 1 and 100.".to_string(),
                            );
                        }
                    }
                }
            }
        }
        if let Some(tel_val) = root_obj.get("telemetry").filter(|v| !v.is_null()) {
            match tel_val.as_object() {
                None => {
                    self.add_config_error(
                        "pdd.json",
                        "\"telemetry\" in pdd.json must be a JSON object.".to_string(),
                    );
                }
                Some(tobj) => {
                    for key in tobj.keys() {
                        if !matches!(key.as_str(), "repo_metadata" | "project_id") {
                            self.add_config_error(
                                "pdd.json",
                                format!("Unknown \"telemetry.{key}\" key in pdd.json."),
                            );
                        }
                    }
                    if let Some(v) = tobj.get("repo_metadata").filter(|v| !v.is_null()) {
                        if !v.is_boolean() {
                            self.add_config_error(
                                "pdd.json",
                                "\"telemetry.repo_metadata\" in pdd.json must be a boolean."
                                    .to_string(),
                            );
                        }
                    }
                    if let Some(v) = tobj.get("project_id").filter(|v| !v.is_null()) {
                        let valid = v.as_str().map(str::trim).is_some_and(|s| {
                            !s.is_empty() && !s.contains("..") && rule_id_re().is_match(s)
                        });
                        if !valid {
                            self.add_config_error(
                                "pdd.json",
                                "\"telemetry.project_id\" in pdd.json must be 1..64 safe identifier characters without '..' or path separators.".to_string(),
                            );
                        }
                    }
                }
            }
        }
    }

    fn add_config_error(&mut self, source_path: &str, detail: String) {
        self.config_errors.push(RawFinding::new(
            source_path,
            1,
            0,
            "pdd-config-invalid",
            "project config",
            "error",
            detail,
            Some(format!("Fix the project configuration in {source_path}")),
        ));
    }

    fn read_rule_ids(&mut self, value: &Value, key: &str, source_path: &str) -> HashSet<String> {
        let ids = value.as_array().and_then(|items| {
            items
                .iter()
                .map(|item| {
                    item.as_str()
                        .filter(|id| rule_id_re().is_match(id))
                        .map(|id| canonical_rule(id).to_owned())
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

    fn merge_ignore(&mut self, value: &Value, source_path: &str) {
        if let Some(ignore) = value.get("ignore") {
            let ids = self.read_rule_ids(ignore, "ignore", source_path);
            self.disabled_rules.extend(ids);
        }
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

        self.merge_ignore(raw_lint, source_path);
        if let Some(value) = obj.get("disable") {
            let ids = self.read_rule_ids(value, "disable", source_path);
            self.disabled_rules.extend(ids);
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
                                .insert(canonical_rule(rule_id).to_owned(), sev.to_string());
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
    }

    fn finalize(self, configured: bool) -> ProjectLintConfig {
        ProjectLintConfig {
            configured,
            disabled_rules: self.disabled_rules,
            rule_severities: self.rule_severities,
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
    let Some(obj) = value.as_object() else {
        acc.add_config_error("pdd.json", "pdd.json must be a JSON object.".to_string());
        return acc.finalize(false);
    };
    acc.check_verify(value);
    acc.check_budget_and_telemetry(value);
    let raw_lint = if let Some(inner) = obj.get("lint") {
        acc.merge_ignore(value, "pdd.json");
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
                    "pdd-config-invalid",
                    "project config",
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
    if !parsed.is_object() {
        acc.add_config_error("pdd.json", "pdd.json must be a JSON object.".to_string());
        return acc.finalize(false);
    }
    acc.check_verify(&parsed);
    acc.check_budget_and_telemetry(&parsed);
    acc.merge_ignore(&parsed, "pdd.json");
    if let Some(lint_val) = parsed.get("lint").filter(|v| !v.is_null()) {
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
            acc.merge_ignore(&parsed, "pdd.json");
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

use crate::rules::scenario_hygiene::ScenarioHygieneConfig;
use crate::rules::RawFinding;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_show, merge_base, resolve_commit, resolve_default_base_ref};
use regex::Regex;
use serde_json::Value;
use std::collections::{HashMap, HashSet};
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
    matches!(k, "commands" | "mutation_command" | "custom_rules")
}

#[derive(Debug, Clone, Default)]
pub struct ProjectLintConfig {
    configured: bool,
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
    scenario_config: ScenarioHygieneConfig,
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

    pub fn scenario_config(&self) -> ScenarioHygieneConfig {
        self.scenario_config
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
}

#[derive(Debug, Clone, Default)]
pub struct BaseTrustedOverrides {
    base_available: bool,
    base_sha: Option<String>,
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
    scenario_config: ScenarioHygieneConfig,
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

    pub fn scenario_config(&self) -> ScenarioHygieneConfig {
        self.scenario_config
    }
}

#[derive(Default)]
struct ConfigAccumulator {
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
    max_steps: Option<usize>,
    max_world_bytes: Option<usize>,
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

        if let Some(disable_val) = obj.get("disable") {
            match disable_val.as_array() {
                Some(arr)
                    if arr
                        .iter()
                        .all(|item| item.as_str().is_some_and(|s| rule_id_re().is_match(s))) =>
                {
                    for item in arr {
                        if let Some(id) = item.as_str() {
                            self.disabled_rules.insert(id.to_string());
                        }
                    }
                }
                _ => {
                    self.add_config_error(
                        source_path,
                        format!(
                            "\"lint.disable\" in {source_path} must be an array of valid rule IDs."
                        ),
                    );
                }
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

        if let Some(sc_val) = obj.get("scenario") {
            match sc_val.as_object() {
                Some(sc_obj) => {
                    if let Some(ms_val) = sc_obj.get("max_steps") {
                        let ok_int = ms_val.as_i64().filter(|&n| (1..=10_000).contains(&n));
                        match ok_int {
                            Some(n) => self.max_steps = Some(n as usize),
                            None => self.add_config_error(
                                source_path,
                                format!(
                                    "\"lint.scenario.max_steps\" in {source_path} must be an integer between 1 and 10000."
                                ),
                            ),
                        }
                    }
                    if let Some(mw_val) = sc_obj.get("max_world_bytes") {
                        let ok_int = mw_val.as_i64().filter(|&n| (256..=10_000_000).contains(&n));
                        match ok_int {
                            Some(n) => self.max_world_bytes = Some(n as usize),
                            None => self.add_config_error(
                                source_path,
                                format!(
                                    "\"lint.scenario.max_world_bytes\" in {source_path} must be an integer between 256 and 10000000."
                                ),
                            ),
                        }
                    }
                }
                None => {
                    self.add_config_error(
                        source_path,
                        format!("\"lint.scenario\" in {source_path} must be a JSON object."),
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
            scenario_config: ScenarioHygieneConfig::new(self.max_steps, self.max_world_bytes),
            config_errors: self.config_errors,
            json_errors: self.json_errors,
            notes: self.notes,
        }
    }
}

pub fn load_project_lint_config_from_value(value: &Value) -> ProjectLintConfig {
    let Some(obj) = value.as_object() else {
        return ProjectLintConfig::default();
    };
    let raw_lint = if let Some(inner) = obj.get("lint") {
        if inner.is_null() {
            return ProjectLintConfig::default();
        }
        inner
    } else {
        value
    };
    let mut acc = ConfigAccumulator::default();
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
    if let Some(lint_val) = parsed
        .as_object()
        .and_then(|o| o.get("lint"))
        .filter(|v| !v.is_null())
    {
        acc.merge_section(lint_val, "pdd.json");
        return acc.finalize(true);
    }
    ProjectLintConfig::default()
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
        scenario_config: ScenarioHygieneConfig::new(acc.max_steps, acc.max_world_bytes),
    }
}

pub(crate) fn merge_base_trusted_policy(
    lint_config: &ProjectLintConfig,
    base_trusted: &BaseTrustedOverrides,
    default_max_steps: usize,
    default_max_world_bytes: usize,
) -> (
    HashSet<String>,
    HashMap<String, String>,
    ScenarioHygieneConfig,
    Vec<String>,
) {
    let mut effective_disabled = base_trusted.disabled_rules.clone();
    let mut effective_severities = base_trusted.rule_severities.clone();
    let mut untrusted: Vec<String> = Vec::new();

    let base_max_steps = base_trusted
        .scenario_config
        .max_steps()
        .unwrap_or(default_max_steps);
    let base_max_world = base_trusted
        .scenario_config
        .max_world_bytes()
        .unwrap_or(default_max_world_bytes);
    let mut effective_max_steps = base_max_steps;
    let mut effective_max_world = base_max_world;

    if let Some(wt_steps) = lint_config.scenario_config.max_steps() {
        if wt_steps > base_max_steps {
            untrusted.push("lint.scenario.max_steps".to_string());
        } else {
            effective_max_steps = wt_steps;
        }
    }
    if let Some(wt_world) = lint_config.scenario_config.max_world_bytes() {
        if wt_world > base_max_world {
            untrusted.push("lint.scenario.max_world_bytes".to_string());
        } else {
            effective_max_world = wt_world;
        }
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

    (
        effective_disabled,
        effective_severities,
        ScenarioHygieneConfig::new(Some(effective_max_steps), Some(effective_max_world)),
        untrusted,
    )
}

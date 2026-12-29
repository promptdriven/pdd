// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use crate::rules::RawFinding;
use pdd_core::runtime_scope::{
    parse_legacy_source_config_json, parse_runtime_upload_policy_value,
    DEPRECATED_SOURCE_IGNORED_WARNING, DEPRECATED_SOURCE_WARNING, LEGACY_SOURCE_CONFIG_FILE,
};
use pdd_core::verify_paths::parse_verify_config;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_show, merge_base, resolve_commit, resolve_default_base_ref};
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::is_canonical_repo_path;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

fn rule_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9_.-]{0,63}$").expect("valid regex"))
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
    matches!(s, "off" | "info" | "warn" | "error")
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
    allowed_external_link_prefixes: BTreeSet<String>,
    ui_entry_paths: BTreeSet<String>,
    ui_surface_roots: BTreeSet<String>,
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

    pub fn allowed_external_link_prefixes(&self) -> &BTreeSet<String> {
        &self.allowed_external_link_prefixes
    }

    pub fn ui_entry_paths(&self) -> &BTreeSet<String> {
        &self.ui_entry_paths
    }

    pub fn ui_surface_roots(&self) -> &BTreeSet<String> {
        &self.ui_surface_roots
    }

    pub(crate) fn effective_policy(&self, base: Option<&BaseTrustedOverrides>) -> LintPolicy {
        let mut policy = match base {
            Some(base) => merge_base_trusted_policy(self, base),
            None => LintPolicy {
                disabled: self.disabled_rules.clone(),
                severities: self.rule_severities.clone(),
                ignore_paths: self.ignore_paths.clone(),
                allowed_external_link_prefixes: self
                    .allowed_external_link_prefixes
                    .iter()
                    .cloned()
                    .collect(),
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
    allowed_external_link_prefixes: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct LintPolicy {
    pub(crate) disabled: HashSet<String>,
    pub(crate) severities: HashMap<String, String>,
    ignore_paths: BTreeMap<String, GlobMatcher>,
    allowed_external_link_prefixes: Vec<String>,
    pub(crate) untrusted: Vec<String>,
}

impl LintPolicy {
    pub(crate) fn ignores(&self, path: &str) -> bool {
        self.ignore_paths
            .values()
            .any(|pattern| pattern.matches(path))
    }

    pub(crate) fn ignore_matchers(&self) -> Vec<GlobMatcher> {
        self.ignore_paths.values().cloned().collect()
    }

    pub(crate) fn allowed_external_link_prefixes(&self) -> &[String] {
        &self.allowed_external_link_prefixes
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
    allowed_external_link_prefixes: BTreeSet<String>,
    ui_entry_paths: BTreeSet<String>,
    ui_surface_roots: BTreeSet<String>,
    config_errors: Vec<RawFinding>,
    json_errors: Vec<RawFinding>,
    notes: Vec<String>,
}

fn normalize_ui_config_path(raw: &str, allow_trailing_slash: bool) -> Option<String> {
    let trimmed = raw.trim();
    let stripped = trimmed.strip_prefix("./").unwrap_or(trimmed);
    let normalized = if allow_trailing_slash {
        stripped.trim_end_matches('/')
    } else {
        stripped
    };
    if normalized.is_empty()
        || normalized.contains('\\')
        || normalized
            .chars()
            .any(|c| (c as u32) <= 0x1f || (0x7f..=0x9f).contains(&(c as u32)))
        || normalized.starts_with('/')
    {
        return None;
    }
    let bytes = normalized.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return None;
    }
    if normalized
        .split('/')
        .any(|seg| seg.is_empty() || seg == "." || seg == ".." || seg.eq_ignore_ascii_case(".git"))
    {
        return None;
    }
    Some(normalized.to_string())
}

fn is_prompt_entry_path(normalized: &str) -> bool {
    normalized
        .rsplit('/')
        .next()
        .unwrap_or(normalized)
        .strip_suffix(".prompt.md")
        .is_some_and(|stem| !stem.trim().is_empty())
}

fn normalize_external_link_prefix(raw: &str) -> Option<String> {
    if raw.is_empty() || raw.trim() != raw || raw.len() > 256 {
        return None;
    }
    if raw.starts_with('/') || raw.starts_with('~') {
        return None;
    }
    if raw.bytes().any(|b| {
        b <= 0x1f
            || b == 0x7f
            || matches!(
                b,
                b'\\' | b'*' | b'?' | b'[' | b']' | b'{' | b'}' | b':' | b'$' | b'%'
            )
    }) {
        return None;
    }
    let had_trailing_slash = raw.ends_with('/');
    let stripped = raw.strip_prefix("./").unwrap_or(raw);
    let body = stripped.strip_suffix('/').unwrap_or(stripped);
    if body.is_empty() {
        return None;
    }
    let mut seen_concrete = false;
    for seg in body.split('/') {
        if seg.is_empty() || seg == "." || seg.eq_ignore_ascii_case(".git") {
            return None;
        }
        if seg == ".." {
            if seen_concrete {
                return None;
            }
        } else {
            seen_concrete = true;
        }
    }
    if !seen_concrete {
        return None;
    }
    Some(if had_trailing_slash {
        format!("{body}/")
    } else {
        body.to_string()
    })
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

    fn check_runtime(&mut self, parsed: &Value) {
        if parsed.get("runtime").is_some_and(|v| !v.is_null()) {
            if let Err(err) = parse_runtime_upload_policy_value(parsed) {
                self.add_config_error("pdd.json", err.message().to_string());
            }
        }
    }

    fn parse_prompt_entry_value(&mut self, val: &Value, field: &str) -> Option<String> {
        let Some(raw) = val.as_str() else {
            self.add_config_error(
                "pdd.json",
                format!("\"{field}\" in pdd.json must be a repo-relative .prompt.md path."),
            );
            return None;
        };
        let Some(norm) = normalize_ui_config_path(raw, false).filter(|p| is_prompt_entry_path(p))
        else {
            self.add_config_error(
                "pdd.json",
                format!(
                    "\"{field}\" in pdd.json must be a safe repo-relative .prompt.md path without traversal."
                ),
            );
            return None;
        };
        Some(norm)
    }

    fn parse_surface_entry(&mut self, val: &Value, field: &str) {
        match val {
            Value::String(raw) => {
                let trimmed = raw.trim();
                let had_trailing_slash = trimmed.ends_with('/');
                let Some(norm) = normalize_ui_config_path(trimmed, true) else {
                    self.add_config_error(
                        "pdd.json",
                        format!(
                            "\"{field}\" in pdd.json must be a safe repo-relative surface root or .prompt.md entry path."
                        ),
                    );
                    return;
                };
                if is_prompt_entry_path(&norm) {
                    if had_trailing_slash {
                        self.add_config_error(
                            "pdd.json",
                            format!(
                                "\"{field}\" in pdd.json cannot use a trailing slash on a .prompt.md entry path."
                            ),
                        );
                    } else {
                        self.ui_entry_paths.insert(norm);
                    }
                } else {
                    self.ui_surface_roots.insert(norm);
                }
            }
            Value::Object(map) => {
                let mut declared = false;
                if let Some(name) = map.get("name").filter(|v| !v.is_null()) {
                    if !name.as_str().is_some_and(|s| !s.trim().is_empty()) {
                        self.add_config_error(
                            "pdd.json",
                            format!("\"{field}.name\" in pdd.json must be a non-empty string."),
                        );
                    }
                }
                if let Some(root_val) = map.get("root").filter(|v| !v.is_null()) {
                    declared = true;
                    let valid_root = root_val
                        .as_str()
                        .and_then(|s| normalize_ui_config_path(s, true))
                        .filter(|p| !p.ends_with(".prompt.md"));
                    if let Some(root_path) = valid_root {
                        self.ui_surface_roots.insert(root_path);
                    } else {
                        self.add_config_error(
                            "pdd.json",
                            format!(
                                "\"{field}.root\" in pdd.json must be a safe repo-relative directory path."
                            ),
                        );
                    }
                }
                if let Some(entry_val) = map.get("entry").filter(|v| !v.is_null()) {
                    declared = true;
                    if let Some(entry) =
                        self.parse_prompt_entry_value(entry_val, &format!("{field}.entry"))
                    {
                        self.ui_entry_paths.insert(entry);
                    }
                }
                if let Some(entries_val) = map.get("entries").filter(|v| !v.is_null()) {
                    declared = true;
                    match entries_val.as_array() {
                        Some(items) if !items.is_empty() => {
                            for item in items {
                                if let Some(entry) = self
                                    .parse_prompt_entry_value(item, &format!("{field}.entries"))
                                {
                                    self.ui_entry_paths.insert(entry);
                                }
                            }
                        }
                        _ => self.add_config_error(
                            "pdd.json",
                            format!(
                                "\"{field}.entries\" in pdd.json must be a non-empty array of .prompt.md paths."
                            ),
                        ),
                    }
                }
                if !declared {
                    self.add_config_error(
                        "pdd.json",
                        format!(
                            "\"{field}\" in pdd.json must declare at least one of \"root\", \"entry\", or \"entries\"."
                        ),
                    );
                }
            }
            _ => self.add_config_error(
                "pdd.json",
                format!(
                    "\"{field}\" in pdd.json must be a surface root path, .prompt.md path, or surface object."
                ),
            ),
        }
    }

    fn check_ui_surfaces(&mut self, parsed: &Value) {
        if let Some(entries_val) = parsed.get("entries").filter(|v| !v.is_null()) {
            match entries_val {
                Value::Array(items) => {
                    for item in items {
                        if let Some(entry) = self.parse_prompt_entry_value(item, "entries") {
                            self.ui_entry_paths.insert(entry);
                        }
                    }
                }
                Value::Object(map) => {
                    for (key, item) in map {
                        if key.trim().is_empty() {
                            self.add_config_error(
                                "pdd.json",
                                "\"entries\" in pdd.json must not contain blank surface keys."
                                    .to_string(),
                            );
                            continue;
                        }
                        if let Some(entry) =
                            self.parse_prompt_entry_value(item, &format!("entries.{key}"))
                        {
                            self.ui_entry_paths.insert(entry);
                        }
                    }
                }
                _ => self.add_config_error(
                    "pdd.json",
                    "\"entries\" in pdd.json must be an array or object of repo-relative .prompt.md paths."
                        .to_string(),
                ),
            }
        }
        if let Some(surfaces_val) = parsed.get("surfaces").filter(|v| !v.is_null()) {
            match surfaces_val {
                Value::Array(items) => {
                    for (idx, item) in items.iter().enumerate() {
                        self.parse_surface_entry(item, &format!("surfaces[{idx}]"));
                    }
                }
                Value::Object(map) => {
                    for (key, item) in map {
                        if key.trim().is_empty() {
                            self.add_config_error(
                                "pdd.json",
                                "\"surfaces\" in pdd.json must not contain blank surface keys."
                                    .to_string(),
                            );
                            continue;
                        }
                        self.parse_surface_entry(item, &format!("surfaces.{key}"));
                    }
                }
                _ => self.add_config_error(
                    "pdd.json",
                    "\"surfaces\" in pdd.json must be an array or object of UI surface declarations."
                        .to_string(),
                ),
            }
        }
    }

    fn check_legacy_source_config(&mut self, real_root: &Path, has_runtime_include: bool) {
        let meta = match fs::symlink_metadata(real_root.join(LEGACY_SOURCE_CONFIG_FILE)) {
            Ok(meta) => meta,
            Err(_) => return,
        };
        if meta.file_type().is_symlink() {
            self.push_config_error(RawFinding::new(
                LEGACY_SOURCE_CONFIG_FILE,
                1,
                0,
                "pdd-config-invalid",
                "project config",
                "error",
                format!("{LEGACY_SOURCE_CONFIG_FILE} must be a regular file, not a symlink."),
                Some(format!(
                    "Remove {LEGACY_SOURCE_CONFIG_FILE} and configure \"runtime.include\" in pdd.json instead"
                )),
            ));
            return;
        }
        if !meta.file_type().is_file() {
            self.push_config_error(RawFinding::new(
                LEGACY_SOURCE_CONFIG_FILE,
                1,
                0,
                "pdd-config-invalid",
                "project config",
                "error",
                format!("{LEGACY_SOURCE_CONFIG_FILE} must be a regular file."),
                Some(format!(
                    "Remove {LEGACY_SOURCE_CONFIG_FILE} and configure \"runtime.include\" in pdd.json instead"
                )),
            ));
            return;
        }
        if meta.len() as usize > DEFAULT_MAX_FILE_BYTES {
            self.push_config_error(RawFinding::new(
                LEGACY_SOURCE_CONFIG_FILE,
                1,
                0,
                "pdd-config-invalid",
                "project config",
                "error",
                format!("{LEGACY_SOURCE_CONFIG_FILE} exceeds the maximum size limit."),
                Some(format!(
                    "Remove {LEGACY_SOURCE_CONFIG_FILE} and configure \"runtime.include\" in pdd.json instead"
                )),
            ));
            return;
        }
        let (detail, fix) = if has_runtime_include {
            (
                DEPRECATED_SOURCE_IGNORED_WARNING.to_string(),
                format!("Remove the deprecated {LEGACY_SOURCE_CONFIG_FILE} file"),
            )
        } else {
            (
                DEPRECATED_SOURCE_WARNING.to_string(),
                format!(
                    "Move \"include\" from {LEGACY_SOURCE_CONFIG_FILE} into \"runtime.include\" in pdd.json and remove {LEGACY_SOURCE_CONFIG_FILE}"
                ),
            )
        };
        self.push_config_error(RawFinding::new(
            LEGACY_SOURCE_CONFIG_FILE,
            1,
            0,
            "deprecated-source-config",
            "project config",
            "warn",
            detail,
            Some(fix),
        ));
        let Some(raw_text) =
            read_safe_utf8(real_root, LEGACY_SOURCE_CONFIG_FILE, DEFAULT_MAX_FILE_BYTES)
        else {
            self.add_config_error(
                LEGACY_SOURCE_CONFIG_FILE,
                format!("{LEGACY_SOURCE_CONFIG_FILE} cannot be read as valid UTF-8 text."),
            );
            return;
        };
        if serde_json::from_str::<Value>(&raw_text).is_err() {
            self.push_json_error(RawFinding::new(
                LEGACY_SOURCE_CONFIG_FILE,
                1,
                0,
                "invalid-json",
                "json syntax",
                "error",
                format!("{LEGACY_SOURCE_CONFIG_FILE} contains invalid JSON."),
                Some(format!(
                    "Repair or remove {LEGACY_SOURCE_CONFIG_FILE} and move \"include\" into \"runtime.include\" in pdd.json"
                )),
            ));
        } else if let Err(err) = parse_legacy_source_config_json(&raw_text) {
            self.add_config_error(LEGACY_SOURCE_CONFIG_FILE, err.message().to_string());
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
        if let Some(value) = obj.get("allowed_external_link_prefixes") {
            let prefixes = value.as_array().and_then(|items| {
                items
                    .iter()
                    .map(|item| item.as_str().and_then(normalize_external_link_prefix))
                    .collect::<Option<BTreeSet<String>>>()
            });
            if let Some(prefixes) = prefixes {
                self.allowed_external_link_prefixes = prefixes;
            } else {
                self.add_config_error(
                    source_path,
                    format!("\"lint.allowed_external_link_prefixes\" in {source_path} must be an array of non-empty relative path prefixes with at least one named directory segment."),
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
                                    "Invalid \"lint.rules\" entry \"{rule_id}\" in {source_path} (severity must be \"off\", \"info\", \"warn\", or \"error\")."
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
                            "\"lint.rules\" in {source_path} must be an object mapping rule IDs to \"off\" | \"info\" | \"warn\" | \"error\"."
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
            allowed_external_link_prefixes: self.allowed_external_link_prefixes,
            ui_entry_paths: self.ui_entry_paths,
            ui_surface_roots: self.ui_surface_roots,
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
    acc.check_runtime(value);
    acc.check_ui_surfaces(value);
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
    let mut configured = false;
    let mut has_runtime_include = false;
    if let Ok(meta) = fs::symlink_metadata(real_root.join("pdd.json")) {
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
            acc.check_legacy_source_config(&real_root, false);
            return acc.finalize(true);
        }
        if let Some(raw_text) = read_safe_utf8(&real_root, "pdd.json", DEFAULT_MAX_FILE_BYTES) {
            match serde_json::from_str::<Value>(&raw_text) {
                Ok(parsed) => {
                    if !parsed.is_object() {
                        acc.add_config_error(
                            "pdd.json",
                            "pdd.json must be a JSON object.".to_string(),
                        );
                    } else {
                        has_runtime_include = parsed
                            .get("runtime")
                            .and_then(Value::as_object)
                            .and_then(|rt| rt.get("include"))
                            .is_some_and(|v| !v.is_null());
                        acc.check_verify(&parsed);
                        acc.check_runtime(&parsed);
                        acc.check_ui_surfaces(&parsed);
                        acc.merge_ignore(&parsed, "pdd.json");
                        if let Some(lint_val) = parsed.get("lint").filter(|v| !v.is_null()) {
                            acc.merge_section(lint_val, "pdd.json");
                            configured = true;
                        }
                    }
                }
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
                    configured = true;
                }
            }
        }
    }

    acc.check_legacy_source_config(&real_root, has_runtime_include);
    acc.finalize(configured)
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
        allowed_external_link_prefixes: acc.allowed_external_link_prefixes,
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
    for prefix in &lint_config.allowed_external_link_prefixes {
        if !base_trusted.allowed_external_link_prefixes.contains(prefix) {
            untrusted.push(format!("lint.allowed_external_link_prefixes:{prefix}"));
        }
    }
    untrusted.sort();
    LintPolicy {
        disabled: effective_disabled,
        severities: effective_severities,
        ignore_paths: base_trusted.ignore_paths.clone(),
        allowed_external_link_prefixes: base_trusted
            .allowed_external_link_prefixes
            .iter()
            .cloned()
            .collect(),
        untrusted,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn ui_entries_and_surfaces_parse_valid_shapes_and_fail_closed_on_invalid_shapes() {
        let valid = load_project_lint_config_from_value(&json!({
            "entries": {
                "workspace": "./prompts/v2/workspace/canvas.prompt.md"
            },
            "surfaces": [
                "prompts/v2/visitor/",
                "prompts/v2/kiosk/lobby.prompt.md",
                {
                    "name": "admin",
                    "root": "./prompts/v2/admin/",
                    "entry": "prompts/v2/admin/index.prompt.md",
                    "entries": ["prompts/v2/admin/alt.prompt.md"],
                    "endpoint": "/mcp/admin"
                }
            ]
        }));
        assert!(
            valid.config_errors().is_empty(),
            "{:?}",
            valid.config_errors()
        );
        assert_eq!(
            valid.ui_entry_paths().iter().cloned().collect::<Vec<_>>(),
            vec![
                "prompts/v2/admin/alt.prompt.md",
                "prompts/v2/admin/index.prompt.md",
                "prompts/v2/kiosk/lobby.prompt.md",
                "prompts/v2/workspace/canvas.prompt.md",
            ]
        );
        assert_eq!(
            valid.ui_surface_roots().iter().cloned().collect::<Vec<_>>(),
            vec!["prompts/v2/admin", "prompts/v2/visitor"]
        );

        let nulls = load_project_lint_config_from_value(&json!({
            "entries": null,
            "surfaces": null
        }));
        assert!(
            nulls.config_errors().is_empty(),
            "{:?}",
            nulls.config_errors()
        );

        for bad in [
            json!({"entries": "prompts/a.prompt.md"}),
            json!({"entries": ["../escape.prompt.md"]}),
            json!({"entries": ["/abs/path.prompt.md"]}),
            json!({"entries": ["C:prompts/a.prompt.md"]}),
            json!({"entries": ["prompts\\a.prompt.md"]}),
            json!({"entries": [".git/hooks/a.prompt.md"]}),
            json!({"entries": ["prompts/not-a-prompt.md"]}),
            json!({"entries": {"  ": "prompts/a.prompt.md"}}),
            json!({"surfaces": 42}),
            json!({"surfaces": ["prompts/v2/home.prompt.md/"]}),
            json!({"surfaces": [{"name": "empty"}]}),
            json!({"surfaces": [{"root": "prompts/v2/home.prompt.md"}]}),
            json!({"surfaces": [{"root": "../escape"}]}),
            json!({"surfaces": [{"entries": []}]}),
            json!({"surfaces": {" ": "prompts/v2/workspace"}}),
        ] {
            let cfg = load_project_lint_config_from_value(&bad);
            assert!(
                cfg.config_errors()
                    .iter()
                    .any(|f| f.code() == "pdd-config-invalid"),
                "expected pdd-config-invalid for {bad}, got {:?}",
                cfg.config_errors()
            );
        }
    }

    #[test]
    fn base_trust_flags_untrusted_info_downgrade_and_preserves_denied_error() {
        let head = load_project_lint_config_from_value(&json!({
            "lint": {
                "rules": {
                    "slice-overloaded": "info",
                    "broken-dependency-link": "info"
                }
            }
        }));
        assert!(
            head.config_errors().is_empty(),
            "{:?}",
            head.config_errors()
        );
        let mut base = BaseTrustedOverrides {
            base_available: true,
            ..Default::default()
        };
        base.denied_rules
            .insert("broken-dependency-link".to_string());
        let policy = head.effective_policy(Some(&base));
        assert!(
            policy
                .untrusted
                .iter()
                .any(|u| u.contains("slice-overloaded")),
            "{:?}",
            policy.untrusted
        );
        assert_eq!(
            policy
                .severities
                .get("broken-dependency-link")
                .map(String::as_str),
            Some("error"),
            "{:?}",
            policy.severities
        );
        assert!(
            !policy.severities.contains_key("slice-overloaded"),
            "untrusted head info downgrade must not take effect: {:?}",
            policy.severities
        );
    }
}

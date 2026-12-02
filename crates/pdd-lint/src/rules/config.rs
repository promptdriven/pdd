use crate::rules::scenario_hygiene::ScenarioHygieneConfig;
use crate::rules::RawFinding;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, git_show, merge_base, resolve_commit, resolve_default_base_ref};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

const MAX_LINT_COMMANDS: usize = 16;

fn rule_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9_.-]{0,63}$").expect("valid regex"))
}

fn is_valid_severity(s: &str) -> bool {
    matches!(s, "off" | "warn" | "error")
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LintCommandSpec {
    id: String,
    command: String,
}

impl LintCommandSpec {
    pub fn new(id: impl Into<String>, command: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            command: command.into(),
        }
    }

    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn command(&self) -> &str {
        &self.command
    }
}

#[derive(Debug, Clone, Default)]
pub struct ProjectLintConfig {
    configured: bool,
    disabled_rules: HashSet<String>,
    rule_severities: HashMap<String, String>,
    commands: Vec<LintCommandSpec>,
    mutation_command: Option<String>,
    scenario_config: ScenarioHygieneConfig,
    config_errors: Vec<RawFinding>,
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

    pub fn commands(&self) -> &[LintCommandSpec] {
        &self.commands
    }

    pub fn mutation_command(&self) -> Option<&str> {
        self.mutation_command.as_deref()
    }

    pub fn scenario_config(&self) -> ScenarioHygieneConfig {
        self.scenario_config
    }

    pub fn config_errors(&self) -> &[RawFinding] {
        &self.config_errors
    }
}

#[derive(Debug, Clone, Default)]
pub struct BaseTrustedCommands {
    base_sha: Option<String>,
    source: Option<String>,
    commands: Vec<LintCommandSpec>,
    mutation_command: Option<String>,
    skipped_commands: bool,
    skipped_mutation_command: bool,
    skipped_untrusted: bool,
}

impl BaseTrustedCommands {
    pub fn base_sha(&self) -> Option<&str> {
        self.base_sha.as_deref()
    }

    pub fn source(&self) -> Option<&str> {
        self.source.as_deref()
    }

    pub fn commands(&self) -> &[LintCommandSpec] {
        &self.commands
    }

    pub fn mutation_command(&self) -> Option<&str> {
        self.mutation_command.as_deref()
    }

    pub fn skipped_commands(&self) -> bool {
        self.skipped_commands
    }

    pub fn skipped_mutation_command(&self) -> bool {
        self.skipped_mutation_command
    }

    pub fn skipped_untrusted(&self) -> bool {
        self.skipped_untrusted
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
    command_order: Vec<String>,
    commands: HashMap<String, LintCommandSpec>,
    mutation_command: Option<String>,
    scenario_max_steps: Option<usize>,
    scenario_max_world_bytes: Option<usize>,
    config_errors: Vec<RawFinding>,
}

impl ConfigAccumulator {
    fn add_error(&mut self, source_path: &str, detail: String) {
        self.push_error(RawFinding::new(
            source_path,
            1,
            0,
            "lint-config-invalid",
            "lint config",
            "error",
            detail,
            Some(format!(
                "Fix the invalid \"lint\" configuration entry in {source_path}"
            )),
        ));
    }

    fn push_error(&mut self, finding: RawFinding) {
        self.config_errors.push(finding);
    }

    fn insert_command(&mut self, cmd: LintCommandSpec) {
        if !self.commands.contains_key(&cmd.id) {
            self.command_order.push(cmd.id.clone());
        }
        self.commands.insert(cmd.id.clone(), cmd);
    }

    fn finalize(mut self, configured: bool) -> ProjectLintConfig {
        let commands = self
            .command_order
            .into_iter()
            .filter_map(|id| self.commands.remove(&id))
            .collect();
        ProjectLintConfig {
            configured,
            disabled_rules: self.disabled_rules,
            rule_severities: self.rule_severities,
            commands,
            mutation_command: self.mutation_command,
            scenario_config: ScenarioHygieneConfig::new(
                self.scenario_max_steps,
                self.scenario_max_world_bytes,
            ),
            config_errors: self.config_errors,
        }
    }

    fn merge_section(&mut self, raw_lint: &Value, source_path: &str, allow_commands: bool) {
        let Some(obj) = raw_lint.as_object() else {
            self.add_error(
                source_path,
                format!("\"lint\" in {source_path} must be a JSON object."),
            );
            return;
        };

        if let Some(disable) = obj.get("disable") {
            let valid = disable.as_array().is_some_and(|arr| {
                arr.iter()
                    .all(|v| v.as_str().is_some_and(|id| rule_id_re().is_match(id)))
            });
            if !valid {
                self.add_error(
                    source_path,
                    format!(
                        "\"lint.disable\" in {source_path} must be an array of valid rule IDs."
                    ),
                );
            } else if let Some(arr) = disable.as_array() {
                for id in arr.iter().filter_map(Value::as_str) {
                    self.disabled_rules.insert(id.to_string());
                }
            }
        }

        if let Some(rules) = obj.get("rules") {
            let Some(rule_map) = rules.as_object() else {
                self.add_error(
                    source_path,
                    format!("\"lint.rules\" in {source_path} must be an object mapping rule IDs to \"off\", \"warn\", or \"error\"."),
                );
                return;
            };
            for (id, spec) in rule_map {
                if !rule_id_re().is_match(id) {
                    self.add_error(
                        source_path,
                        format!("Invalid rule ID \"{id}\" in \"lint.rules\"."),
                    );
                    continue;
                }
                let sev = spec.as_str().or_else(|| {
                    spec.as_object()
                        .and_then(|o| o.get("severity"))
                        .and_then(Value::as_str)
                });
                let Some(sev_str) = sev.filter(|s| is_valid_severity(s)) else {
                    self.add_error(
                        source_path,
                        format!("Rule \"{id}\" in \"lint.rules\" must use severity \"off\", \"warn\", or \"error\"."),
                    );
                    continue;
                };
                self.rule_severities.insert(id.clone(), sev_str.to_string());
                if sev_str == "off" {
                    self.disabled_rules.insert(id.clone());
                } else {
                    self.disabled_rules.remove(id);
                }
            }
        }

        if let Some(scenario) = obj.get("scenario") {
            if let Some(sc_obj) = scenario.as_object() {
                for (k, v) in sc_obj {
                    if k != "max_steps" && k != "max_world_bytes" {
                        self.add_error(
                            source_path,
                            format!(
                                "Unknown key \"{k}\" in \"lint.scenario\" ({source_path}); allowed keys are \"max_steps\" and \"max_world_bytes\"."
                            ),
                        );
                        continue;
                    }
                    let valid = v
                        .as_u64()
                        .filter(|&n| (1..=1_000_000_000).contains(&n))
                        .and_then(|n| usize::try_from(n).ok());
                    let Some(val) = valid else {
                        self.add_error(
                            source_path,
                            format!("\"lint.scenario.{k}\" in {source_path} must be a positive integer."),
                        );
                        continue;
                    };
                    if k == "max_steps" {
                        self.scenario_max_steps = Some(val);
                    } else if k == "max_world_bytes" {
                        self.scenario_max_world_bytes = Some(val);
                    }
                }
            } else {
                self.add_error(
                    source_path,
                    format!(
                        "\"lint.scenario\" in {source_path} must be a JSON object with optional positive integers \"max_steps\" and \"max_world_bytes\"."
                    ),
                );
            }
        }

        if let Some(cmds) = obj.get("commands") {
            if !allow_commands {
                self.add_error(
                    source_path,
                    format!(
                        "\"lint.commands\" is only permitted in merge-base pdd.json, not {source_path}."
                    ),
                );
            } else if let Some(arr) = cmds.as_array() {
                for (idx, entry) in arr.iter().enumerate() {
                    let parsed = match entry {
                        Value::String(s) => {
                            Some((format!("cmd-{}", idx + 1), s.trim().to_string()))
                        }
                        Value::Object(m) => {
                            let id = m
                                .get("id")
                                .and_then(Value::as_str)
                                .map(|s| s.trim().to_string())
                                .unwrap_or_else(|| format!("cmd-{}", idx + 1));
                            let cmd = m
                                .get("command")
                                .and_then(Value::as_str)
                                .map(|s| s.trim().to_string())
                                .unwrap_or_default();
                            Some((id, cmd))
                        }
                        _ => None,
                    };
                    let Some((id, command)) =
                        parsed.filter(|(id, cmd)| !cmd.is_empty() && rule_id_re().is_match(id))
                    else {
                        self.add_error(
                            source_path,
                            format!("Entry {idx} in \"lint.commands\" must be a nonblank command string or {{id, command}} object."),
                        );
                        continue;
                    };
                    if !self.commands.contains_key(&id) && self.commands.len() >= MAX_LINT_COMMANDS
                    {
                        self.add_error(
                            source_path,
                            format!(
                                "\"lint.commands\" exceeds the maximum of {MAX_LINT_COMMANDS} commands."
                            ),
                        );
                        break;
                    }
                    self.insert_command(LintCommandSpec { id, command });
                }
            } else {
                self.add_error(
                    source_path,
                    format!("\"lint.commands\" in {source_path} must be an array of shell command strings or {{id, command}} objects."),
                );
            }
        }

        if let Some(mut_cmd) = obj.get("mutation_command") {
            if !allow_commands {
                self.add_error(
                    source_path,
                    format!(
                        "\"lint.mutation_command\" is only permitted in merge-base pdd.json, not {source_path}."
                    ),
                );
            } else if let Some(s) = mut_cmd.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                self.mutation_command = Some(s.to_string());
            } else {
                self.add_error(
                    source_path,
                    format!("\"lint.mutation_command\" in {source_path} must be a nonblank command string."),
                );
            }
        }
    }
}

fn load_workspace_lint_rule_files(real_root: &Path, acc: &mut ConfigAccumulator) -> bool {
    for rel_dir in ["rules", "rules/lint"] {
        let Ok(meta) = fs::symlink_metadata(real_root.join(rel_dir)) else {
            return false;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            return false;
        }
    }
    let Ok(rd) = fs::read_dir(real_root.join("rules/lint")) else {
        return false;
    };
    let mut entries: Vec<String> = rd
        .filter_map(Result::ok)
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|name| name.ends_with(".json"))
        .collect();
    entries.sort();

    let mut loaded_any = false;
    for name in entries {
        let rel_path = format!("rules/lint/{name}");
        match fs::symlink_metadata(real_root.join(&rel_path)) {
            Ok(meta) if meta.file_type().is_symlink() => {
                acc.config_errors.push(RawFinding::new(
                    &rel_path,
                    1,
                    0,
                    "lint-config-invalid",
                    "lint config",
                    "error",
                    format!("{rel_path} must be a regular file, not a symlink."),
                    Some(format!(
                        "Replace symlink {rel_path} with a regular JSON file"
                    )),
                ));
                loaded_any = true;
                continue;
            }
            Err(_) => continue,
            _ => {}
        }
        let Some(raw_text) = read_safe_utf8(real_root, &rel_path, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        loaded_any = true;
        let parsed: Value = match serde_json::from_str(&raw_text) {
            Ok(v) => v,
            Err(_) => {
                acc.config_errors.push(RawFinding::new(
                    &rel_path,
                    1,
                    0,
                    "lint-config-invalid",
                    "lint config",
                    "error",
                    format!("{rel_path} contains invalid JSON."),
                    Some(format!("Repair the JSON syntax in {rel_path}")),
                ));
                continue;
            }
        };
        if parsed.is_array() {
            continue;
        }
        acc.merge_section(&parsed, &rel_path, false);
    }
    loaded_any
}

pub fn load_project_lint_config(root: &Path) -> ProjectLintConfig {
    let Ok(real_root) = fs::canonicalize(root) else {
        return ProjectLintConfig::default();
    };
    let mut acc = ConfigAccumulator::default();
    let mut configured = load_workspace_lint_rule_files(&real_root, &mut acc);
    if let Some(raw_text) = read_safe_utf8(&real_root, "pdd.json", DEFAULT_MAX_FILE_BYTES) {
        let parsed: Value = match serde_json::from_str(&raw_text) {
            Ok(v) => v,
            Err(_) => {
                acc.push_error(RawFinding::new(
                    "pdd.json",
                    1,
                    0,
                    "lint-config-invalid",
                    "lint config",
                    "error",
                    "pdd.json contains invalid JSON.".to_string(),
                    Some("Repair the JSON syntax in pdd.json".to_string()),
                ));
                return acc.finalize(true);
            }
        };
        if let Some(lint_section) = parsed
            .as_object()
            .and_then(|o| o.get("lint"))
            .filter(|v| !v.is_null())
        {
            configured = true;
            acc.merge_section(lint_section, "pdd.json", true);
        }
    }
    if configured {
        acc.finalize(true)
    } else {
        ProjectLintConfig::default()
    }
}

pub fn load_project_lint_config_from_value(raw: &Value) -> ProjectLintConfig {
    let Some(obj) = raw.as_object() else {
        return ProjectLintConfig::default();
    };
    let section = match obj.get("lint") {
        Some(v) if !v.is_null() => v,
        Some(_) => return ProjectLintConfig::default(),
        None => raw,
    };
    let mut acc = ConfigAccumulator::default();
    acc.merge_section(section, "pdd.json", true);
    acc.finalize(true)
}

pub fn load_base_trusted_lint_commands(root: &Path, base_ref: Option<&str>) -> BaseTrustedCommands {
    let Ok(real_root) = fs::canonicalize(root) else {
        return BaseTrustedCommands::default();
    };
    let mut wt_commands = Vec::new();
    let mut wt_mutation = None;
    if let Some(wt_raw) = read_safe_utf8(&real_root, "pdd.json", DEFAULT_MAX_FILE_BYTES) {
        if let Ok(Value::Object(wt_obj)) = serde_json::from_str::<Value>(&wt_raw) {
            if let Some(lint) = wt_obj.get("lint").and_then(Value::as_object) {
                if lint.contains_key("commands") || lint.contains_key("mutation_command") {
                    let mut sub = serde_json::Map::new();
                    if let Some(c) = lint.get("commands") {
                        sub.insert("commands".into(), c.clone());
                    }
                    if let Some(m) = lint.get("mutation_command") {
                        sub.insert("mutation_command".into(), m.clone());
                    }
                    let mut acc = ConfigAccumulator::default();
                    acc.merge_section(&Value::Object(sub), "pdd.json", true);
                    let fin = acc.finalize(true);
                    wt_commands = fin.commands;
                    wt_mutation = fin.mutation_command;
                }
            }
        }
    }

    let wt_has_any = !wt_commands.is_empty() || wt_mutation.is_some();
    let resolved_ref = base_ref
        .map(String::from)
        .or_else(|| resolve_default_base_ref(&real_root));
    let Some(r) = resolved_ref else {
        return BaseTrustedCommands {
            skipped_untrusted: wt_has_any,
            ..Default::default()
        };
    };
    let Some(commit) = resolve_commit(&real_root, &r) else {
        return BaseTrustedCommands {
            skipped_untrusted: wt_has_any,
            ..Default::default()
        };
    };
    let Some(base_sha) = merge_base(&real_root, "HEAD", &commit) else {
        return BaseTrustedCommands {
            skipped_untrusted: wt_has_any,
            ..Default::default()
        };
    };

    let mut base_commands = Vec::new();
    let mut base_mutation = None;
    if let Ok(show_raw) = git_show(&real_root, &format!("{base_sha}:pdd.json")) {
        if let Ok(Value::Object(parsed)) = serde_json::from_str::<Value>(&show_raw) {
            if let Some(lint) = parsed.get("lint").and_then(Value::as_object) {
                let mut sub = serde_json::Map::new();
                if let Some(c) = lint.get("commands") {
                    sub.insert("commands".into(), c.clone());
                }
                if let Some(m) = lint.get("mutation_command") {
                    sub.insert("mutation_command".into(), m.clone());
                }
                let mut acc = ConfigAccumulator::default();
                acc.merge_section(&Value::Object(sub), &format!("{base_sha}:pdd.json"), true);
                let fin = acc.finalize(true);
                base_commands = fin.commands;
                base_mutation = fin.mutation_command;
            }
        }
    }

    let skipped_commands = !wt_commands.is_empty() && wt_commands != base_commands;
    let skipped_mutation_command = wt_mutation.is_some() && wt_mutation != base_mutation;
    let skipped_untrusted = skipped_commands || skipped_mutation_command;
    let source = format!("{base_sha}:pdd.json");
    BaseTrustedCommands {
        base_sha: Some(base_sha),
        source: Some(source),
        commands: base_commands,
        mutation_command: base_mutation,
        skipped_commands,
        skipped_mutation_command,
        skipped_untrusted,
    }
}

pub fn load_base_trusted_lint_overrides(
    root: &Path,
    base_ref: Option<&str>,
) -> BaseTrustedOverrides {
    let Ok(real_root) = fs::canonicalize(root) else {
        return BaseTrustedOverrides::default();
    };
    let resolved_ref = base_ref
        .map(String::from)
        .or_else(|| resolve_default_base_ref(&real_root));
    let Some(r) = resolved_ref else {
        return BaseTrustedOverrides::default();
    };
    let Some(commit) = resolve_commit(&real_root, &r) else {
        return BaseTrustedOverrides::default();
    };
    let Some(base_sha) = merge_base(&real_root, "HEAD", &commit) else {
        return BaseTrustedOverrides::default();
    };

    let mut acc = ConfigAccumulator::default();
    let ls = git_exec(
        &real_root,
        &["ls-tree", "--name-only", &base_sha, "--", "rules/lint/"],
    );
    if ls.ok() {
        let mut files: Vec<String> = ls
            .stdout_utf8()
            .lines()
            .map(str::trim)
            .filter(|s| s.ends_with(".json"))
            .map(String::from)
            .collect();
        files.sort();
        for rel_path in files {
            if let Ok(raw) = git_show(&real_root, &format!("{base_sha}:{rel_path}")) {
                if let Ok(parsed) = serde_json::from_str::<Value>(&raw) {
                    if !parsed.is_array() {
                        acc.merge_section(&parsed, &format!("{base_sha}:{rel_path}"), false);
                    }
                }
            }
        }
    }
    if let Ok(raw) = git_show(&real_root, &format!("{base_sha}:pdd.json")) {
        if let Ok(Value::Object(parsed)) = serde_json::from_str::<Value>(&raw) {
            if let Some(lint) = parsed.get("lint").filter(|v| v.is_object()) {
                acc.merge_section(lint, &format!("{base_sha}:pdd.json"), true);
            }
        }
    }

    let fin = acc.finalize(true);
    BaseTrustedOverrides {
        base_available: true,
        base_sha: Some(base_sha),
        disabled_rules: fin.disabled_rules,
        rule_severities: fin.rule_severities,
        scenario_config: fin.scenario_config,
    }
}

pub struct EffectiveBasePolicy {
    pub disabled_rules: HashSet<String>,
    pub rule_severities: HashMap<String, String>,
    pub commands: Vec<LintCommandSpec>,
    pub mutation_command: Option<String>,
    pub scenario_config: ScenarioHygieneConfig,
    pub untrusted_overrides: Vec<String>,
}

pub fn merge_base_trusted_policy(
    lint_config: &ProjectLintConfig,
    base_trusted: &BaseTrustedOverrides,
    base_cmds: &BaseTrustedCommands,
) -> EffectiveBasePolicy {
    let mut untrusted = Vec::new();
    let effective_commands = base_cmds.commands.clone();
    let effective_mutation = base_cmds.mutation_command.clone();
    if base_cmds.skipped_commands {
        untrusted.push("lint.commands".to_string());
    }
    if base_cmds.skipped_mutation_command {
        untrusted.push("lint.mutation_command".to_string());
    }
    let mut effective_disabled = base_trusted.disabled_rules.clone();
    let mut effective_severities = base_trusted.rule_severities.clone();

    let base_max_steps = base_trusted.scenario_config.effective_max_steps();
    let base_max_world_bytes = base_trusted.scenario_config.effective_max_world_bytes();
    let mut eff_max_steps = lint_config.scenario_config.effective_max_steps();
    let mut eff_max_world_bytes = lint_config.scenario_config.effective_max_world_bytes();
    if eff_max_steps > base_max_steps {
        untrusted.push("lint.scenario.max_steps".to_string());
        eff_max_steps = base_max_steps;
    }
    if eff_max_world_bytes > base_max_world_bytes {
        untrusted.push("lint.scenario.max_world_bytes".to_string());
        eff_max_world_bytes = base_max_world_bytes;
    }
    let effective_scenario_config =
        ScenarioHygieneConfig::new(Some(eff_max_steps), Some(eff_max_world_bytes));

    let mut sorted_disabled: Vec<&String> = lint_config.disabled_rules.iter().collect();
    sorted_disabled.sort();
    for id in sorted_disabled {
        if !base_trusted.disabled_rules.contains(id) {
            untrusted.push(format!("{id} (disable)"));
        }
    }
    let sorted_sevs: BTreeMap<&String, &String> = lint_config.rule_severities.iter().collect();
    for (id, wt_sev) in sorted_sevs {
        let base_sev = base_trusted.rule_severities.get(id).map(String::as_str);
        if wt_sev == "error" {
            effective_severities.insert(id.clone(), "error".to_string());
            effective_disabled.remove(id);
        } else if wt_sev == "off" {
            if base_sev != Some("off") && !base_trusted.disabled_rules.contains(id) {
                let disable_tag = format!("{id} (disable)");
                if !untrusted.contains(&disable_tag) {
                    untrusted.push(format!("{id}: off"));
                }
            }
        } else if wt_sev == "warn" {
            if matches!(base_sev, Some("warn" | "off")) {
                effective_severities.insert(id.clone(), "warn".to_string());
                effective_disabled.remove(id);
            } else {
                untrusted.push(format!("{id}: warn"));
            }
        }
    }

    EffectiveBasePolicy {
        disabled_rules: effective_disabled,
        rule_severities: effective_severities,
        commands: effective_commands,
        mutation_command: effective_mutation,
        scenario_config: effective_scenario_config,
        untrusted_overrides: untrusted,
    }
}

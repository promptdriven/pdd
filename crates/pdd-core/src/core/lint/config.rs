// Prompt: prompts/pdd-core/lint.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::core::glob::compile_glob_matcher;

pub const MAX_CUSTOM_LINT_RULES: usize = 100;
pub const MAX_REGEX_PATTERN_LEN: usize = 512;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CustomLintRule {
    pub code: String,
    pub severity: String,
    pub pattern: String,
    pub globs: Vec<String>,
    pub message: String,
    pub fix: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct LintConfig {
    pub severity_overrides: BTreeMap<String, String>,
    pub disabled_rules: BTreeSet<String>,
    pub custom_rules: Vec<CustomLintRule>,
    pub errors: Vec<String>,
}

pub fn is_safe_regex_pattern(pattern: &str) -> Result<(), String> {
    if pattern.is_empty() {
        return Err("regex pattern must not be empty".to_string());
    }
    if pattern.chars().count() > MAX_REGEX_PATTERN_LEN {
        return Err(format!(
            "regex pattern exceeds {MAX_REGEX_PATTERN_LEN} characters"
        ));
    }
    if pattern.bytes().any(|b| b == 0) {
        return Err("regex pattern contains NUL byte".to_string());
    }
    // Rust's regex crate guarantees linear-time NFA execution and rejects backreferences/lookarounds.
    Regex::new(pattern)
        .map(|_| ())
        .map_err(|e| format!("invalid or unsafe regex pattern: {e}"))
}

pub fn is_non_suppressible_rule(code: &str) -> bool {
    matches!(code, "lint-config-invalid" | "lint-config-untrusted")
}

pub fn parse_lint_config(
    pdd_json_raw: Option<&str>,
    extra_rule_files: &[(String, String)],
) -> LintConfig {
    let mut cfg = LintConfig::default();

    if let Some(raw) = pdd_json_raw {
        match serde_json::from_str::<Value>(raw) {
            Err(e) => {
                cfg.errors.push(format!("pdd.json: invalid JSON ({e})"));
            }
            Ok(Value::Object(root)) => {
                if let Some(lint_val) = root.get("lint") {
                    if !lint_val.is_null() {
                        match lint_val.as_object() {
                            None => cfg
                                .errors
                                .push("pdd.json: lint must be an object".to_string()),
                            Some(lint_obj) => {
                                if let Some(rules_val) = lint_obj.get("rules") {
                                    if let Some(rules_obj) = rules_val.as_object() {
                                        for (code, sev_val) in rules_obj {
                                            let Some(sev) = sev_val.as_str() else {
                                                cfg.errors.push(format!(
                                                    "pdd.json: lint.rules.{code} must be \"error\", \"warn\", or \"off\""
                                                ));
                                                continue;
                                            };
                                            if !matches!(sev, "error" | "warn" | "off") {
                                                cfg.errors.push(format!(
                                                    "pdd.json: lint.rules.{code} has invalid severity \"{sev}\""
                                                ));
                                                continue;
                                            }
                                            if is_non_suppressible_rule(code) && sev != "error" {
                                                cfg.errors.push(format!(
                                                    "pdd.json: rule \"{code}\" is non-suppressible"
                                                ));
                                                continue;
                                            }
                                            if sev == "off" {
                                                cfg.disabled_rules.insert(code.clone());
                                            } else {
                                                cfg.severity_overrides
                                                    .insert(code.clone(), sev.to_string());
                                            }
                                        }
                                    } else {
                                        cfg.errors.push(
                                            "pdd.json: lint.rules must be an object".to_string(),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok(_) => {
                cfg.errors
                    .push("pdd.json: root must be a JSON object".to_string());
            }
        }
    }

    for (file_path, raw) in extra_rule_files {
        match serde_json::from_str::<Value>(raw) {
            Err(e) => {
                cfg.errors.push(format!("{file_path}: invalid JSON ({e})"));
            }
            Ok(Value::Object(obj)) => {
                let items: Vec<&Value> =
                    if let Some(arr) = obj.get("rules").and_then(Value::as_array) {
                        arr.iter().collect()
                    } else if obj.contains_key("code") {
                        vec![&Value::Null] // handled below
                    } else {
                        cfg.errors.push(format!(
                        "{file_path}: expected object with \"rules\" array or single rule object"
                    ));
                        continue;
                    };

                let parse_one = |rule_obj: &serde_json::Map<String, Value>,
                                 cfg: &mut LintConfig| {
                    if cfg.custom_rules.len() >= MAX_CUSTOM_LINT_RULES {
                        cfg.errors.push(format!(
                            "{file_path}: exceeds maximum of {MAX_CUSTOM_LINT_RULES} custom lint rules"
                        ));
                        return;
                    }
                    let code = match rule_obj.get("code").and_then(Value::as_str) {
                        Some(s) if !s.trim().is_empty() => s.trim().to_string(),
                        _ => {
                            cfg.errors
                                .push(format!("{file_path}: custom rule missing non-blank code"));
                            return;
                        }
                    };
                    let severity = match rule_obj.get("severity").and_then(Value::as_str) {
                        Some("error") => "error".to_string(),
                        Some("warn") | None => "warn".to_string(),
                        Some(other) => {
                            cfg.errors.push(format!(
                                "{file_path}: custom rule \"{code}\" invalid severity \"{other}\""
                            ));
                            return;
                        }
                    };
                    let pattern = match rule_obj.get("pattern").and_then(Value::as_str) {
                        Some(p) => {
                            if let Err(e) = is_safe_regex_pattern(p) {
                                cfg.errors
                                    .push(format!("{file_path}: custom rule \"{code}\" {e}"));
                                return;
                            }
                            p.to_string()
                        }
                        None => {
                            cfg.errors.push(format!(
                                "{file_path}: custom rule \"{code}\" missing pattern"
                            ));
                            return;
                        }
                    };
                    let mut globs = Vec::new();
                    if let Some(arr) = rule_obj.get("globs").and_then(Value::as_array) {
                        for gv in arr {
                            match gv.as_str() {
                                Some(g) => match compile_glob_matcher(g) {
                                    Ok(_) => globs.push(g.to_string()),
                                    Err(e) => {
                                        cfg.errors.push(format!(
                                            "{file_path}: custom rule \"{code}\" invalid glob \"{g}\" ({})",
                                            e.code()
                                        ));
                                        return;
                                    }
                                },
                                None => {
                                    cfg.errors.push(format!(
                                        "{file_path}: custom rule \"{code}\" glob must be string"
                                    ));
                                    return;
                                }
                            }
                        }
                    }
                    let message = rule_obj
                        .get("message")
                        .and_then(Value::as_str)
                        .unwrap_or("Custom lint rule violated")
                        .to_string();
                    let fix = rule_obj
                        .get("fix")
                        .and_then(Value::as_str)
                        .unwrap_or("resolve the custom lint violation")
                        .to_string();
                    cfg.custom_rules.push(CustomLintRule {
                        code,
                        severity,
                        pattern,
                        globs,
                        message,
                        fix,
                    });
                };

                if obj.contains_key("code") && !obj.contains_key("rules") {
                    parse_one(&obj, &mut cfg);
                } else {
                    for item in items {
                        if let Some(ro) = item.as_object() {
                            parse_one(ro, &mut cfg);
                        } else {
                            cfg.errors
                                .push(format!("{file_path}: rule entry must be an object"));
                        }
                    }
                }
            }
            Ok(_) => {
                cfg.errors
                    .push(format!("{file_path}: root must be a JSON object"));
            }
        }
    }

    cfg
}

impl LintConfig {
    pub fn check_untrusted_weakening(&self, head_cfg: &LintConfig) -> Vec<String> {
        let mut problems = Vec::new();
        for rule in &head_cfg.disabled_rules {
            if !self.disabled_rules.contains(rule) {
                problems.push(format!(
                    "working-tree lint config disables rule \"{rule}\" not disabled in merge base"
                ));
            }
        }
        for (code, head_sev) in &head_cfg.severity_overrides {
            let base_sev = self
                .severity_overrides
                .get(code)
                .map(String::as_str)
                .unwrap_or("error");
            if base_sev == "error" && head_sev != "error" {
                problems.push(format!(
                    "working-tree lint config weakens rule \"{code}\" from error to {head_sev}"
                ));
            }
        }
        if head_cfg.custom_rules.len() < self.custom_rules.len() {
            problems.push(
                "working-tree lint config removes custom lint rule(s) present in merge base"
                    .to_string(),
            );
        }
        problems
    }
    pub fn effective_severity<'a>(&'a self, code: &str, default_sev: &'a str) -> Option<&'a str> {
        if is_non_suppressible_rule(code) {
            return Some("error");
        }
        if self.disabled_rules.contains(code) {
            return None;
        }
        if let Some(ov) = self.severity_overrides.get(code) {
            return Some(ov.as_str());
        }
        Some(default_sev)
    }
}

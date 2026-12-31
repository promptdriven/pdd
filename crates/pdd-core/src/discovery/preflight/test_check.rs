// Prompt: prompts/cli/test-selection.prompt.md

use crate::discovery::markdown_refs::story_complexity_warning_line;
use crate::discovery::preflight::schema::{show_str, show_value};
use crate::discovery::preflight::{prompt_refusal, prompt_tree_problems, PreflightCache};
use crate::discovery::{read_text_file, PreflightProblem};
use crate::scenario::checks::positional_index;
use crate::scenario::exact_json::ExactJson;
use crate::scenario::V1_SCENARIO_SCHEMA;
use crate::scenario::{criterion_name, extract_story_criteria, numbered_story_criteria};
use crate::workspace::WorkspacePolicy;
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::{Arc, OnceLock};

const TOP_KEYS: &[&str] = &[
    "schema_version",
    "story_path",
    "criteria",
    "initial_world",
    "steps",
    "entry_paths",
    "simulation",
    "$simulation",
    "check_exemptions",
    "context",
    "context_byte_budget",
    "criteria_scope",
    "prompt_mappings",
    "app_maps",
];

const REQUIRED_KEYS: &[&str] = &["schema_version", "criteria", "initial_world", "steps"];
const REQUIRED_STEP_KEYS: &[&str] = &["step_id", "entry_path", "operation", "input", "checks"];
const OPTIONAL_STEP_KEYS: &[&str] = &["expected_error", "simulation_overrides", "model"];

const RULE_OPS: &[&str] = &[
    "at_most",
    "at_least",
    "lt",
    "lte",
    "gt",
    "gte",
    "not_contains",
    "all_in",
    "equals_ignore_case",
];

const EXACT_BASE_OPS: &[&str] = &[
    "equals",
    "not_equals",
    "one_of",
    "count",
    "integer_relation",
];

const HTML_LAYOUT_OPS: &[&str] = &[
    "no_overlap",
    "max_header_viewport_ratio",
    "no_horizontal_overflow",
    "no_mid_word_wrap",
    "svg_geometry",
    "dom_transition",
];

const CALLS_OPS: &[&str] = &["count", "equals", "not_equals", "one_of"];
const ERROR_OPS: &[&str] = &["count", "equals", "exists", "not_equals", "one_of"];
const CHECK_TARGETS: &[&str] = &["result", "world", "calls", "error", "input"];
const CHECK_KEYS: &[&str] = &[
    "criterion_id",
    "target",
    "path",
    "op",
    "value",
    "json_path",
    "html",
    "measure",
    "ref_target",
    "ref_path",
    "ref_json_path",
    "derivation",
];

fn is_exact_op(op: &str) -> bool {
    EXACT_BASE_OPS.contains(&op) || RULE_OPS.contains(&op)
}

fn is_check_op(op: &str) -> bool {
    is_exact_op(op) || matches!(op, "exists" | "contains")
}

fn is_valid_json_pointer(path: &str) -> bool {
    if path.is_empty() {
        return true;
    }
    if !path.starts_with('/') {
        return false;
    }
    let bytes = path.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'~' {
            match bytes.get(i + 1) {
                Some(b'0' | b'1') => i += 2,
                _ => return false,
            }
        } else {
            i += 1;
        }
    }
    true
}

fn is_html_layout_check(check: &Map<String, Value>) -> bool {
    check.get("target").and_then(Value::as_str) == Some("result")
        && check
            .get("html")
            .and_then(Value::as_object)
            .and_then(|h| h.get("kind"))
            .and_then(Value::as_str)
            == Some("layout")
}

fn is_check_op_for(check: &Map<String, Value>, op: &str) -> bool {
    is_check_op(op) || (is_html_layout_check(check) && HTML_LAYOUT_OPS.contains(&op))
}

pub(crate) fn exact_check(check: &Map<String, Value>) -> bool {
    let op = check.get("op").and_then(Value::as_str).unwrap_or("");
    is_exact_op(op)
        || (check.contains_key("html") && op == "exists")
        || (is_html_layout_check(check) && HTML_LAYOUT_OPS.contains(&op))
}

fn ordinary_inexact_check(check: &Map<String, Value>) -> bool {
    let op = check.get("op").and_then(Value::as_str).unwrap_or("");
    let target = check.get("target").and_then(Value::as_str).unwrap_or("");
    let Some(path) = check.get("path").and_then(Value::as_str) else {
        return false;
    };
    matches!(op, "exists" | "contains")
        && CHECK_TARGETS.contains(&target)
        && is_valid_json_pointer(path)
        && (op != "contains" || check.contains_key("value"))
}

pub fn first_difference(test_texts: &[String], story_texts: &[String]) -> String {
    let mut left: Vec<&str> = story_texts.iter().map(String::as_str).collect();
    for text in test_texts {
        if let Some(idx) = left.iter().position(|t| *t == text.as_str()) {
            left.remove(idx);
        } else {
            return format!("The test has this criterion, but the story does not: \"{text}\"");
        }
    }
    let first = left.first().copied().unwrap_or("");
    format!("The story has this criterion, but the test does not: \"{first}\"")
}

pub fn criterion_plan_valid(doc: &Map<String, Value>, story: &[String]) -> bool {
    let Some(criteria) = doc.get("criteria").and_then(Value::as_array) else {
        return false;
    };
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return false;
    };
    if criteria.is_empty() {
        return false;
    }
    let mut declared = HashSet::new();
    let mut remaining: Vec<&str> = story.iter().map(String::as_str).collect();
    for item in criteria {
        let Some(obj) = item.as_object() else {
            return false;
        };
        if obj.len() != 2 {
            return false;
        }
        let Some(id) = obj
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        else {
            return false;
        };
        let Some(text) = obj.get("text").and_then(Value::as_str) else {
            return false;
        };
        if !declared.insert(id) {
            return false;
        }
        let Some(pos) = remaining.iter().position(|t| *t == text) else {
            return false;
        };
        remaining.remove(pos);
    }
    let mut exact = HashSet::new();
    for step in steps {
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for chk_val in checks {
                let Some(chk) = chk_val.as_object() else {
                    return false;
                };
                let Some(cid) = chk.get("criterion_id").and_then(Value::as_str) else {
                    return false;
                };
                if !declared.contains(cid) {
                    return false;
                }
                if exact_check(chk) {
                    exact.insert(cid);
                }
            }
        }
    }
    for step in steps {
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for chk_val in checks {
                let Some(chk) = chk_val.as_object() else {
                    return false;
                };
                let cid = chk
                    .get("criterion_id")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                if !exact.contains(cid) && !ordinary_inexact_check(chk) {
                    return false;
                }
            }
        }
    }
    true
}

pub fn has_authored_coverage(doc: &Value) -> bool {
    doc.get("criteria_scope").is_some()
        || doc
            .get("check_exemptions")
            .is_some_and(|value| !value.as_array().is_some_and(Vec::is_empty))
}

fn is_valid_check_exemption(exemption: &Map<String, Value>) -> bool {
    let Some(reason) = exemption
        .get("reason")
        .and_then(Value::as_str)
        .filter(|r| !r.trim().is_empty())
    else {
        return false;
    };
    if !exemption
        .get("criterion_id")
        .and_then(Value::as_str)
        .is_some_and(|id| !id.trim().is_empty())
    {
        return false;
    }
    match exemption.len() {
        // Legacy authored form: { criterion_id, reason }
        2 => true,
        // Wire / hosted form: { criterion_id, reason, detail }
        3 => {
            matches!(reason, "out-of-scope" | "live-nondeterministic-value")
                && exemption
                    .get("detail")
                    .and_then(Value::as_str)
                    .is_some_and(|d| !d.trim().is_empty())
        }
        // Wire / hosted prompt-defect form: { criterion_id, reason, detail, ambiguity_ids }
        4 => {
            reason == "prompt-defect"
                && exemption
                    .get("detail")
                    .and_then(Value::as_str)
                    .is_some_and(|d| !d.trim().is_empty())
                && exemption
                    .get("ambiguity_ids")
                    .and_then(Value::as_array)
                    .is_some_and(|ids| {
                        let mut uniq = HashSet::new();
                        !ids.is_empty()
                            && ids.iter().all(|v| {
                                v.as_str()
                                    .is_some_and(|s| !s.trim().is_empty() && uniq.insert(s))
                            })
                    })
        }
        _ => false,
    }
}

fn coverage_references<'a>(
    doc: &'a Map<String, Value>,
    key: &str,
    ids: &HashSet<&str>,
    test_path: &str,
    story_path: &str,
) -> Result<Vec<&'a str>, PreflightProblem> {
    let Some(value) = doc.get(key) else {
        return Ok(Vec::new());
    };
    let is_scope = key == "criteria_scope";
    let code = if is_scope {
        "invalid-criteria-scope"
    } else {
        "invalid-check-exemptions"
    };
    let shape = if is_scope {
        "criteria_scope must be a nonempty array of criterion ID strings."
    } else {
        "check_exemptions must be an array of objects with a criterion_id and a nonblank reason."
    };
    let items = value
        .as_array()
        .filter(|items| !is_scope || !items.is_empty())
        .ok_or_else(|| PreflightProblem::new(test_path, code, key, shape))?;
    let mut seen = HashSet::new();
    let mut references = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let section = format!("{key}[{index}]");
        let reference = if is_scope {
            item.as_str()
        } else {
            item.as_object()
                .filter(|exemption| is_valid_check_exemption(exemption))
                .and_then(|exemption| exemption.get("criterion_id"))
                .and_then(Value::as_str)
        };
        let id = reference
            .filter(|id| !id.trim().is_empty())
            .ok_or_else(|| PreflightProblem::new(test_path, code, &section, shape))?;
        if !ids.contains(id) {
            return Err(PreflightProblem::new(
                test_path,
                "unknown-criterion",
                section,
                format!(
                    "{key} names {}, which is not a criterion ID of {story_path}.",
                    show_str(id)
                ),
            ));
        }
        if !seen.insert(id) {
            return Err(PreflightProblem::new(
                test_path,
                code,
                section,
                format!("{key} names criterion {} more than once.", show_str(id)),
            ));
        }
        references.push(id);
    }
    Ok(references)
}

fn exact_problem(path: &str, name: &str) -> PreflightProblem {
    PreflightProblem::new(path, "criterion-needs-exact-check", "criteria",
        format!("The checks for {name} do not establish valid criterion coverage."))
        .with_hint(format!("Use an exact check: {}. An HTML selector existence or layout check also counts. Pair ordinary exists or contains checks with an exact check.",
            EXACT_BASE_OPS.iter().chain(RULE_OPS).copied().collect::<Vec<_>>().join(", ")))
}

#[derive(Debug, Clone)]
pub struct StoryCoverage {
    covered: Vec<bool>,
    supplemental: Vec<bool>,
    names: Vec<String>,
    pub authored: bool,
}

impl StoryCoverage {
    pub fn include(&mut self, other: &Self) {
        for (covered, sibling) in self.covered.iter_mut().zip(&other.covered) {
            *covered |= sibling;
        }
        for (weak, sibling) in self.supplemental.iter_mut().zip(&other.supplemental) {
            *weak |= sibling;
        }
        self.authored |= other.authored;
    }

    pub fn names(&self) -> impl Iterator<Item = (&str, bool)> {
        self.names
            .iter()
            .map(String::as_str)
            .zip(self.covered.iter().copied())
    }

    pub fn supplemental_problem(&self, story_path: &str) -> Option<PreflightProblem> {
        self.names()
            .zip(&self.supplemental)
            .find_map(|((name, covered), weak)| {
                (!covered && *weak).then(|| exact_problem(story_path, name))
            })
    }

    pub fn unchecked(&self, story_path: &str) -> Option<PreflightProblem> {
        self.unchecked_with(story_path, self.covered.iter().copied())
    }

    fn unchecked_with(
        &self,
        story_path: &str,
        coverage: impl Iterator<Item = bool>,
    ) -> Option<PreflightProblem> {
        let missing: Vec<_> = self
            .names
            .iter()
            .map(String::as_str)
            .zip(coverage)
            .filter_map(|(name, covered)| (!covered).then_some(name))
            .collect();
        if missing.is_empty() {
            return None;
        }
        Some(
            PreflightProblem::new(
                story_path,
                "unchecked-criteria",
                "criteria",
                format!(
                    "Story {story_path} has uncovered criteria: {}.",
                    missing.join(", ")
                ),
            )
            .with_hint("Add exact checks for the uncovered criteria in the Story's test suite."),
        )
    }
}

fn preflight_app_maps(
    maps: &Value,
    test_path: &str,
    available: impl Fn(&str) -> bool,
) -> Option<PreflightProblem> {
    let Some(entries) = maps.as_array() else {
        return Some(PreflightProblem::new(
            test_path,
            "invalid-app-maps",
            "app_maps",
            "app_maps must be a list of repository-relative paths.",
        ));
    };
    // Validate the complete declaration before touching any named file.
    let mut seen = HashSet::new();
    for (index, entry) in entries.iter().enumerate() {
        let invalid = |message: &str| {
            PreflightProblem::new(
                test_path,
                "invalid-app-maps",
                format!("app_maps[{index}]"),
                message,
            )
        };
        let Some(path) = entry.as_str().filter(|path| {
            !matches!(path.as_bytes(), [b'a'..=b'z' | b'A'..=b'Z', b':', ..])
                && !path.contains('\\')
                && !path.chars().any(char::is_control)
                && !path.split('/').any(|part| matches!(part, "" | "." | ".."))
        }) else {
            return Some(invalid(
                "Each app map must be a safe repository-relative path.",
            ));
        };
        if !seen.insert(path) {
            return Some(invalid(&format!(
                "{test_path}: app_maps[{index}] repeats {path:?}."
            )));
        }
    }
    for (index, entry) in entries.iter().enumerate() {
        let path = entry.as_str().expect("validated map path");
        if !available(path) {
            return Some(PreflightProblem::new(
                test_path,
                "source-unavailable",
                format!("app_maps[{index}]"),
                format!("{test_path}: app_maps[{index}] cannot read {path:?} in this workspace."),
            ));
        }
    }
    None
}

pub fn document_refusal(
    doc_val: &Value,
    test_path: &str,
    allow_omitted_criteria: bool,
) -> Option<PreflightProblem> {
    let Some(doc) = doc_val.as_object() else {
        return Some(PreflightProblem::new(
            test_path,
            "invalid-document",
            "scenario",
            format!("{test_path} is not a JSON object."),
        ));
    };
    let omit_crit = allow_omitted_criteria
        && doc
            .get("story_path")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.is_empty());
    let missing: Vec<&str> = REQUIRED_KEYS
        .iter()
        .copied()
        .filter(|&k| !(omit_crit && k == "criteria") && !doc.contains_key(k))
        .collect();
    let extra: Vec<&str> = doc
        .keys()
        .map(String::as_str)
        .filter(|k| !TOP_KEYS.contains(k))
        .collect();
    if !missing.is_empty() {
        let joined: Vec<String> = missing.iter().map(|k| format!("\"{k}\"")).collect();
        return Some(PreflightProblem::new(
            test_path,
            "invalid-document",
            "scenario",
            format!("The test has no {}.", joined.join(", ")),
        ));
    }
    if !extra.is_empty() {
        let joined: Vec<String> = extra.iter().map(|k| format!("\"{k}\"")).collect();
        return Some(PreflightProblem::new(
            test_path,
            "invalid-document",
            "scenario",
            format!(
                "The test has keys the interpreter does not know: {}.",
                joined.join(", ")
            ),
        ));
    }
    if doc.get("schema_version").and_then(Value::as_str) != Some(V1_SCENARIO_SCHEMA) {
        return Some(PreflightProblem::new(
            test_path,
            "invalid-document",
            "schema_version",
            format!("schema_version must be \"{V1_SCENARIO_SCHEMA}\"."),
        ));
    }
    None
}

fn step_problem(step_val: &Value) -> Option<String> {
    let note = "Required step keys: step_id, entry_path, operation, input, checks; optional step keys: expected_error, simulation_overrides, model.";
    let Some(step) = step_val.as_object() else {
        return Some(format!("A step must be a JSON object. {note}"));
    };
    let missing: Vec<&str> = REQUIRED_STEP_KEYS
        .iter()
        .copied()
        .filter(|k| !step.contains_key(*k))
        .collect();
    let extra: Vec<&str> = step
        .keys()
        .map(String::as_str)
        .filter(|k| !REQUIRED_STEP_KEYS.contains(k) && !OPTIONAL_STEP_KEYS.contains(k))
        .collect();
    if !missing.is_empty() || !extra.is_empty() {
        let mut parts = Vec::new();
        if !missing.is_empty() {
            let plural = if missing.len() > 1 { "s" } else { "" };
            let keys: Vec<String> = missing.iter().map(|k| format!("\"{k}\"")).collect();
            parts.push(format!("missing required key{plural} {}", keys.join(", ")));
        }
        if !extra.is_empty() {
            let plural = if extra.len() > 1 { "s" } else { "" };
            let keys: Vec<String> = extra.iter().map(|k| format!("\"{k}\"")).collect();
            parts.push(format!("unknown key{plural} {}", keys.join(", ")));
        }
        return Some(format!("Invalid step ({}). {note}", parts.join("; ")));
    }
    let bad_strings: Vec<&str> = ["step_id", "entry_path", "operation"]
        .into_iter()
        .filter(|k| {
            step.get(*k)
                .and_then(Value::as_str)
                .is_none_or(str::is_empty)
        })
        .collect();
    if !bad_strings.is_empty() {
        let keys: Vec<String> = bad_strings.iter().map(|k| format!("\"{k}\"")).collect();
        let tail = if bad_strings.len() > 1 {
            "nonblank strings"
        } else {
            "a nonblank string"
        };
        return Some(format!("Step {} must be {tail}.", keys.join(", ")));
    }
    None
}

fn check_shape(chk_val: &Value) -> Option<&Map<String, Value>> {
    let chk = chk_val.as_object()?;
    if ["criterion_id", "target", "path", "op"]
        .iter()
        .all(|k| chk.contains_key(*k))
    {
        Some(chk)
    } else {
        None
    }
}

fn has_check_ref(chk: &Map<String, Value>) -> bool {
    chk.contains_key("ref_target")
        || chk.contains_key("ref_path")
        || chk.contains_key("ref_json_path")
        || chk
            .get("value")
            .and_then(Value::as_object)
            .is_some_and(|v| v.contains_key("ref_target") || v.contains_key("ref_path"))
}

fn criterion_shape(item: &Value) -> bool {
    let Some(obj) = item.as_object() else {
        return false;
    };
    obj.len() == 2
        && obj
            .get("id")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.is_empty())
        && obj
            .get("text")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.is_empty())
}

fn id_only_criterion(item: &Value) -> Option<&str> {
    if let Some(s) = item.as_str() {
        if !s.is_empty() && s.trim() == s {
            return Some(s);
        }
    }
    if let Some(obj) = item.as_object() {
        if obj.len() == 1 {
            if let Some(id) = obj.get("id").and_then(Value::as_str) {
                if !id.is_empty() && id.trim() == id {
                    return Some(id);
                }
            }
        }
    }
    None
}

fn resolve_criteria_for_preflight(
    doc: &Map<String, Value>,
    story_source: &str,
    test_path: &str,
) -> Result<Map<String, Value>, PreflightProblem> {
    let Some(story_path) = doc
        .get("story_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    else {
        return Ok(doc.clone());
    };
    if !doc.contains_key("criteria") {
        let numbered = numbered_story_criteria(Some(story_source), true);
        if numbered.is_empty() {
            return Err(PreflightProblem::new(
                test_path,
                "story-missing-criteria",
                "story_path",
                format!("{story_path} has no numbered \"## Acceptance criteria\" list."),
            ));
        }
        let mut next = doc.clone();
        let crits: Vec<Value> = numbered
            .into_iter()
            .enumerate()
            .map(|(i, text)| {
                serde_json::json!({
                    "id": format!("AC{}", i + 1),
                    "text": text
                })
            })
            .collect();
        next.insert("criteria".to_string(), Value::Array(crits));
        return Ok(next);
    }
    let Some(arr) = doc.get("criteria").and_then(Value::as_array) else {
        return Err(PreflightProblem::new(
            test_path,
            "invalid-criterion",
            "criteria",
            "The test has no criteria.",
        ));
    };
    if arr.is_empty() {
        return Err(PreflightProblem::new(
            test_path,
            "invalid-criterion",
            "criteria",
            "The test has no criteria.",
        ));
    }
    if arr.iter().all(criterion_shape) {
        return Ok(doc.clone());
    }
    let has_id_only = arr.iter().any(|item| id_only_criterion(item).is_some());
    static AC_RE: OnceLock<Regex> = OnceLock::new();
    let ac_re = AC_RE.get_or_init(|| Regex::new(r"(?i)^ac-?([1-9][0-9]*)$").expect("re"));
    let mut ids: HashSet<String> = HashSet::new();
    let mut positions: HashSet<usize> = HashSet::new();
    let mut out_criteria: Vec<Value> = Vec::with_capacity(arr.len());
    let mut numbered_opt: Option<Vec<String>> = None;
    for (index, item) in arr.iter().enumerate() {
        if criterion_shape(item) {
            let id = item["id"].as_str().expect("checked");
            let pos = if has_id_only {
                ac_re
                    .captures(id)
                    .and_then(|c| c[1].parse::<usize>().ok())
                    .unwrap_or(0)
            } else {
                0
            };
            if ids.contains(id) || (pos > 0 && positions.contains(&pos)) {
                return Err(PreflightProblem::new(
                    test_path,
                    "duplicate-criterion",
                    format!("criteria[{index}]"),
                    format!("The criterion ID {id} is used twice."),
                ));
            }
            ids.insert(id.to_string());
            if pos > 0 {
                positions.insert(pos);
            }
            out_criteria.push(item.clone());
            continue;
        }
        let Some(id) = id_only_criterion(item) else {
            return Err(PreflightProblem::new(
                test_path,
                "invalid-criterion",
                format!("criteria[{index}]"),
                "Each criterion has only a nonempty \"id\" and \"text\", or a numbered ID (\"AC1\" or {\"id\": \"AC1\"}).",
            ));
        };
        if !ids.insert(id.to_string()) {
            return Err(PreflightProblem::new(
                test_path,
                "duplicate-criterion",
                format!("criteria[{index}]"),
                format!("The criterion ID {id} is used twice."),
            ));
        }
        let numbered =
            numbered_opt.get_or_insert_with(|| numbered_story_criteria(Some(story_source), true));
        if numbered.is_empty() {
            return Err(PreflightProblem::new(
                test_path,
                "story-missing-criteria",
                "story_path",
                format!("{story_path} has no numbered \"## Acceptance criteria\" list."),
            ));
        }
        let pos = ac_re
            .captures(id)
            .and_then(|c| c[1].parse::<usize>().ok())
            .unwrap_or(0);
        if pos == 0 || pos > numbered.len() {
            return Err(PreflightProblem::new(
                test_path,
                "invalid-criterion",
                format!("criteria[{index}]"),
                format!(
                    "Criterion ID {} does not match numbered item 1..{} in {story_path}.",
                    show_str(id),
                    numbered.len()
                ),
            ));
        }
        if !positions.insert(pos) {
            return Err(PreflightProblem::new(
                test_path,
                "duplicate-criterion",
                format!("criteria[{index}]"),
                format!("The criterion ID {id} is used twice."),
            ));
        }
        out_criteria.push(serde_json::json!({
            "id": id,
            "text": numbered[pos - 1],
        }));
    }
    let mut next = doc.clone();
    next.insert("criteria".to_string(), Value::Array(out_criteria));
    Ok(next)
}

/// Detect `story-criterion-mismatch` for a parsed v1/compiled scenario against its Story text.
pub fn detect_story_criterion_mismatch(
    doc_val: &Value,
    default_story_path: Option<&str>,
    story_source: &str,
    test_path: &str,
) -> Option<PreflightProblem> {
    let doc = doc_val.as_object()?;
    if document_refusal(doc_val, test_path, true).is_some() {
        return None;
    }
    let sp = doc
        .get("story_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())?;
    if let Some(expected_sp) = default_story_path {
        if sp != expected_sp {
            return None;
        }
    }
    let resolved = resolve_criteria_for_preflight(doc, story_source, test_path).ok()?;
    let story = extract_story_criteria(Some(story_source));
    if story.is_empty() {
        return None;
    }
    let criteria = resolved.get("criteria")?.as_array()?;
    let mut test_texts: Vec<String> = criteria
        .iter()
        .filter_map(|c| c.get("text").and_then(Value::as_str).map(String::from))
        .collect();
    test_texts.sort();
    let mut story_texts = story.clone();
    story_texts.sort();
    if test_texts != story_texts && !criterion_plan_valid(&resolved, &story) {
        return Some(PreflightProblem::new(
            test_path,
            "story-criterion-mismatch",
            "criteria",
            first_difference(&test_texts, &story_texts),
        ));
    }
    None
}

pub struct TestPreflightOutcome {
    pub refusals: Vec<PreflightProblem>,
    pub warnings: Vec<String>,
    pub coverage: Option<StoryCoverage>,
}

/// Full Node-equivalent `preflight` for one test using shared caches so `pdd files` stays fast.
#[allow(clippy::too_many_arguments)]
pub fn preflight_test_doc(
    root: &Path,
    visible_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    test_path: &str,
    test_story_path: Option<&str>,
    doc_opt: Option<&Value>,
    raw_line_count: usize,
    test_error: Option<&str>,
    short_refusal: Option<&crate::scenario::checks::ScenarioRefusal>,
    allow_missing_interfaces: bool,
    local_lint: bool,
    cache: &mut PreflightCache,
    file_cache: &mut HashMap<String, Option<Arc<str>>>,
) -> TestPreflightOutcome {
    let mut warnings = Vec::new();
    let mut visited_prompts: Vec<String> = Vec::new();
    let mut visited_prompt_set: HashSet<String> = HashSet::new();
    let mut visited_modes: HashSet<String> = HashSet::new();
    let mut executable_paths: HashSet<String> = HashSet::new();
    let mut source_error: Option<PreflightProblem> = None;

    // 1. Discover prompt closure independently of validation (runtime-preflight.mjs:2474-2490)
    if let Some(steps) = doc_opt
        .and_then(|d| d.get("steps"))
        .and_then(Value::as_array)
    {
        let mut stack: Vec<(String, bool)> = steps
            .iter()
            .filter_map(|s| s.get("entry_path").and_then(Value::as_str))
            .map(|p| (p.to_string(), true))
            .collect();
        stack.reverse();
        while let Some((path, executable)) = stack.pop() {
            let identity = format!("{}:{path}", if executable { "call" } else { "context" });
            if !visited_modes.insert(identity) {
                continue;
            }
            if executable {
                executable_paths.insert(path.clone());
            }
            if visited_prompt_set.insert(path.clone()) {
                visited_prompts.push(path.clone());
            }
            let pr = match cache.load_prompt(root, visible_set, &path, workspace) {
                Ok(pr) => pr,
                Err(prob) => {
                    source_error = Some(
                        PreflightProblem::new(
                            test_path,
                            prob.code(),
                            "source",
                            prob.message(),
                        )
                        .with_hint(
                            "Restore the named dependency, make it readable, or correct its declared path.",
                        ),
                    );
                    break;
                }
            };
            let md_targets = cache.targets_for_prompt(&path, pr.text(), visible_set);
            for target in md_targets.into_iter().rev() {
                stack.push((target, false));
            }
            if let Some(calls) = pr
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(Value::as_array)
            {
                for call in calls.iter().rev() {
                    if let Some(target) = call.get("target").and_then(Value::as_str) {
                        stack.push((target.to_string(), executable));
                    }
                }
            }
        }
    }

    let mut coverage = None;
    let mut refusals = if let Some(err_prob) = source_error {
        vec![err_prob]
    } else {
        check_test_inner(
            root,
            visible_set,
            workspace,
            test_path,
            test_story_path,
            doc_opt,
            test_error,
            short_refusal,
            &executable_paths,
            allow_missing_interfaces,
            local_lint,
            cache,
            file_cache,
            &mut coverage,
        )
    };

    // 2. Native-only prompt freshness check across ALL visited prompts (runtime-preflight.mjs:2495-2497)
    for p in &visited_prompts {
        if let Some(pr) = cache.get_prompt_ok(p) {
            if !local_lint && pr.native_only() {
                if let Some(prob) = prompt_refusal(&pr, "interface") {
                    refusals.push(prob.with_path(test_path));
                }
            }
        }
    }

    if !local_lint {
        warnings.extend(doc_opt.and_then(|doc| {
            story_complexity_warning_line(test_path, test_story_path, doc, raw_line_count)
        }));
    }

    if !refusals.is_empty() {
        coverage = None;
    }
    TestPreflightOutcome {
        refusals,
        warnings,
        coverage,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_test_inner(
    root: &Path,
    visible_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    test_path: &str,
    test_story_path: Option<&str>,
    doc_opt: Option<&Value>,
    test_error: Option<&str>,
    short_refusal: Option<&crate::scenario::checks::ScenarioRefusal>,
    executable_paths: &HashSet<String>,
    allow_missing_interfaces: bool,
    local_lint: bool,
    cache: &mut PreflightCache,
    file_cache: &mut HashMap<String, Option<Arc<str>>>,
    coverage: &mut Option<StoryCoverage>,
) -> Vec<PreflightProblem> {
    if let Some(err) = test_error {
        if let Some(sr) = short_refusal {
            let mut problem =
                PreflightProblem::new(test_path, sr.code(), sr.section(), sr.message());
            if !sr.hint().is_empty() {
                problem = problem.with_hint(sr.hint());
            }
            return vec![problem];
        }
        return vec![
            PreflightProblem::new(test_path, "invalid-document", "scenario", err).with_hint(
                "Fix the named test file, make it readable, or keep one file for the Story.",
            ),
        ];
    }

    let Some(doc_val) = doc_opt else {
        return vec![PreflightProblem::new(
            test_path,
            "invalid-document",
            "scenario",
            format!("{test_path} is not a JSON object."),
        )];
    };

    if let Some(shape) = document_refusal(doc_val, test_path, true) {
        return vec![shape];
    }
    let doc = doc_val.as_object().expect("checked object");
    if let Some(maps) = doc.get("app_maps") {
        if let Some(problem) = preflight_app_maps(maps, test_path, |path| {
            visible_set.contains(path)
                && workspace.allows(path)
                && read_text_file(root, path).is_ok()
        }) {
            return vec![problem];
        }
    }
    let Some(story_path) = doc
        .get("story_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    else {
        return vec![PreflightProblem::new(
            test_path,
            "pdd-no-story",
            "story_path",
            "The test has no story_path. Name its story, for example \"user_stories/<story>.md\".",
        )];
    };
    if let Some(expected_sp) = test_story_path {
        if story_path != expected_sp {
            return vec![PreflightProblem::new(
                test_path,
                "pdd-story-mismatch",
                "story_path",
                format!("{test_path} is the test of {expected_sp} by its name, but its story_path names {story_path}. Make them agree."),
            )];
        }
    }
    if !visible_set.contains(story_path) {
        return vec![PreflightProblem::new(
            test_path,
            "story-missing",
            "story_path",
            format!("{story_path} is not a Git-visible file."),
        )];
    }

    let story_source: Arc<str> = if let Some(cached) = file_cache.get(story_path) {
        match cached {
            Some(s) => Arc::clone(s),
            None => {
                return vec![PreflightProblem::new(
                    test_path,
                    "story-missing",
                    "source",
                    format!("{story_path}: file not found."),
                )];
            }
        }
    } else {
        match read_text_file(root, story_path) {
            Ok(text) => {
                let arc: Arc<str> = Arc::from(text);
                file_cache.insert(story_path.to_string(), Some(Arc::clone(&arc)));
                arc
            }
            Err(err) => {
                file_cache.insert(story_path.to_string(), None);
                return vec![PreflightProblem::new(
                    test_path,
                    "story-missing",
                    "source",
                    err,
                )];
            }
        }
    };

    let resolved_doc = match resolve_criteria_for_preflight(doc, &story_source, test_path) {
        Ok(d) => d,
        Err(prob) => return vec![prob],
    };

    let story = cache.story_criteria_for(story_path, &story_source);
    if story.is_empty() {
        return vec![PreflightProblem::new(
            test_path,
            "story-missing-criteria",
            "story_path",
            format!("{story_path} has no numbered \"## Acceptance criteria\" list."),
        )];
    }

    let criteria_arr = resolved_doc
        .get("criteria")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let mut test_texts: Vec<String> = criteria_arr
        .iter()
        .filter_map(|c| c.get("text").and_then(Value::as_str).map(String::from))
        .collect();
    test_texts.sort();
    let mut story_texts = story.clone();
    story_texts.sort();
    if test_texts != story_texts && !criterion_plan_valid(&resolved_doc, &story) {
        return vec![PreflightProblem::new(
            test_path,
            "story-criterion-mismatch",
            "criteria",
            first_difference(&test_texts, &story_texts),
        )];
    }

    let Some(steps) = resolved_doc
        .get("steps")
        .and_then(Value::as_array)
        .filter(|s| !s.is_empty())
    else {
        return vec![PreflightProblem::new(
            test_path,
            "missing-steps",
            "steps",
            "The test has no steps.",
        )];
    };

    let ids: HashSet<&str> = criteria_arr
        .iter()
        .filter_map(|c| c.get("id").and_then(Value::as_str))
        .collect();
    if ids.len() != criteria_arr.len() {
        return vec![PreflightProblem::new(
            test_path,
            "duplicate-criterion",
            "criteria",
            "Each criterion must have a unique ID.",
        )];
    }
    let scope =
        match coverage_references(&resolved_doc, "criteria_scope", &ids, test_path, story_path) {
            Ok(scope) => scope,
            Err(problem) => return vec![problem],
        };
    let exemptions = match coverage_references(
        &resolved_doc,
        "check_exemptions",
        &ids,
        test_path,
        story_path,
    ) {
        Ok(exemptions) => exemptions,
        Err(problem) => return vec![problem],
    };
    let native = executable_paths
        .iter()
        .any(|p| cache.get_prompt_ok(p).is_some_and(|pr| pr.native_only()));
    let mut exact: HashSet<&str> = HashSet::new();
    let mut supplemental = HashSet::new();
    let mut checked_schema_entries: HashSet<&str> = HashSet::new();
    let doc_sim: HashSet<&str> = resolved_doc
        .get("simulation")
        .and_then(Value::as_object)
        .into_iter()
        .flat_map(|obj| obj.keys().map(String::as_str))
        .collect();

    for (index, step_val) in steps.iter().enumerate() {
        let section = format!("steps[{index}]");
        let step_num = index + 1;
        if let Some(broken_step) = step_problem(step_val) {
            return vec![
                PreflightProblem::new(test_path, "invalid-step", section, broken_step)
                    .with_step(step_num),
            ];
        }
        let step = step_val.as_object().expect("checked object");
        if step
            .get("input")
            .and_then(Value::as_object)
            .is_some_and(|o| o.contains_key("$step_result"))
        {
            return vec![PreflightProblem::new(
                test_path,
                "scalar-input",
                format!("{section}.input"),
                "Step \"input\" cannot be a bare \"$step\" / \"$step_result\" reference; pass an object whose field values reference \"$step\".",
            )
            .with_step(step_num)];
        }
        if let Some(model_val) = step.get("model") {
            if model_val.as_str().is_none_or(|m| m.trim().is_empty()) {
                return vec![PreflightProblem::new(
                    test_path,
                    "invalid-step-model",
                    format!("{section}.model"),
                    "A step model must be a model name (a string).",
                )
                .with_step(step_num)];
            }
        }
        let entry_path = step
            .get("entry_path")
            .and_then(Value::as_str)
            .expect("checked nonblank string");
        let operation = step
            .get("operation")
            .and_then(Value::as_str)
            .expect("checked nonblank string");

        let prompt = match cache.load_prompt(root, visible_set, entry_path, workspace) {
            Ok(pr) => pr,
            Err(prob) => {
                return vec![PreflightProblem::new(
                    test_path,
                    prob.code(),
                    "source",
                    prob.message(),
                )
                .with_hint(
                    "Restore the named dependency, make it readable, or correct its declared path.",
                )];
            }
        };
        let lazy_missing = allow_missing_interfaces && prompt.error() == Some("interface-missing");
        let structural_prompt_error = matches!(
            prompt.error(),
            Some(
                "entry-missing"
                    | "source-missing"
                    | "pdd-two-interfaces"
                    | "interface-duplicate"
                    | "invalid-json"
                    | "interface-invalid-json"
                    | "interface-invalid"
            )
        );
        if (!local_lint && !lazy_missing) || structural_prompt_error {
            if let Some(broken) = prompt_refusal(&prompt, &section) {
                return vec![broken.with_path(test_path).with_step(step_num)];
            }
        }

        let overrides = step.get("simulation_overrides").and_then(Value::as_array);
        let has_step_override = overrides.is_some_and(|rows| !rows.is_empty());
        let skip_schema = !has_step_override && !checked_schema_entries.insert(entry_path);
        let binding_keys: HashSet<&str> = doc_sim
            .iter()
            .copied()
            .chain(
                overrides
                    .into_iter()
                    .flatten()
                    .filter_map(|row| row.get("operation").and_then(Value::as_str)),
            )
            .collect();
        if !skip_schema {
            let mut sim_ports = HashSet::new();
            for key in &binding_keys {
                sim_ports.insert((*key).to_string());
                if let Some((module, _)) = key.split_once('.') {
                    sim_ports.insert(module.to_string());
                }
            }
            let sim_ports_ref = (!sim_ports.is_empty()).then_some(&sim_ports);
            match prompt_tree_problems(
                root,
                visible_set,
                workspace,
                entry_path,
                cache,
                allow_missing_interfaces,
                sim_ports_ref,
                local_lint,
            ) {
                Ok(issues) => {
                    if !issues.is_empty() {
                        return issues;
                    }
                }
                Err(prob) => {
                    return vec![PreflightProblem::new(
                        test_path,
                        prob.code(),
                        "source",
                        prob.message(),
                    )];
                }
            }
        }

        if local_lint && !native {
            if let Some(problem) = super::ports::missing_simulation_binding(
                root,
                visible_set,
                workspace,
                cache,
                &prompt,
                operation,
                step,
                &binding_keys,
            ) {
                return vec![problem.with_path(test_path).with_step(step_num)];
            }
        }

        let has_compiled_interface = !lazy_missing && prompt.interface_obj().is_some();
        let entry = if !has_compiled_interface {
            None
        } else {
            prompt
                .interface_obj()
                .and_then(|o| o.get("entries"))
                .and_then(Value::as_array)
                .and_then(|arr| {
                    arr.iter().find(|item| {
                        item.get("operation").and_then(Value::as_str) == Some(operation)
                    })
                })
        };
        if ((has_compiled_interface && entry.is_none())
            || (!local_lint && !lazy_missing && entry.is_none()))
            && !native
        {
            return vec![PreflightProblem::new(
                test_path,
                "entry-operation-missing",
                section,
                format!("{entry_path} has no operation \"{operation}\"."),
            )
            .with_step(step_num)];
        }
        let expected_error = step.get("expected_error");
        let error_step = expected_error.is_some();
        let Some(checks) = step.get("checks").and_then(Value::as_array) else {
            return vec![PreflightProblem::new(
                test_path,
                "invalid-check",
                format!("{section}.checks"),
                "checks must be a list.",
            )
            .with_step(step_num)];
        };
        let mut error_checks = 0usize;
        let mut result_with_error_refusal: Option<PreflightProblem> = None;
        for (check_index, check_val) in checks.iter().enumerate() {
            let check_section = format!("{section}.checks[{check_index}]");
            let Some(check) = check_shape(check_val) else {
                return vec![PreflightProblem::new(
                    test_path,
                    "invalid-check",
                    check_section,
                    "A check has criterion_id, target, path and op.",
                )
                .with_step(step_num)];
            };
            let mut extra_keys: Vec<&str> = check
                .keys()
                .map(String::as_str)
                .filter(|k| !CHECK_KEYS.contains(k))
                .collect();
            extra_keys.sort();
            if !extra_keys.is_empty() {
                let op = check.get("op").and_then(Value::as_str).unwrap_or("");
                let is_pred = RULE_OPS.contains(&op) || op == "integer_relation";
                let shown: Vec<String> = extra_keys.iter().map(|k| show_str(k)).collect();
                let (code, msg) = if is_pred {
                    (
                        "invalid-check",
                        format!(
                            "The check predicate has unsupported keys: {}.",
                            shown.join(", ")
                        ),
                    )
                } else {
                    (
                        "invalid-check",
                        format!("The check has unknown keys: {}.", shown.join(", ")),
                    )
                };
                return vec![
                    PreflightProblem::new(test_path, code, check_section, msg).with_step(step_num)
                ];
            }
            let target = check.get("target").and_then(Value::as_str);
            if target.is_none_or(|t| !CHECK_TARGETS.contains(&t)) {
                let msg = if target == Some("output") {
                    "A check target must be \"result\", \"world\", \"calls\", \"error\" or \"input\". Use target \"result\" to check a step's returned output."
                } else {
                    "A check target must be \"result\", \"world\", \"calls\", \"error\" or \"input\"."
                };
                return vec![
                    PreflightProblem::new(test_path, "invalid-check", check_section, msg)
                        .with_step(step_num),
                ];
            }
            if let Some(html) = check.get("html").filter(|_| !is_html_layout_check(check)) {
                let validation = html
                    .get("selector")
                    .ok_or_else(|| "An HTML check needs a selector.".to_string())
                    .and_then(crate::scenario::validate_html_selector);
                if let Err(message) = validation {
                    return vec![PreflightProblem::new(
                        test_path,
                        "invalid-check",
                        check_section,
                        message,
                    )
                    .with_step(step_num)];
                }
            }
            let target = target.expect("checked");
            let op_val = check.get("op").expect("checked");
            let op_str = op_val.as_str();
            if op_str.is_none_or(|o| !is_check_op_for(check, o)) {
                let mut supported: Vec<&str> = EXACT_BASE_OPS
                    .iter()
                    .chain(RULE_OPS.iter())
                    .copied()
                    .chain(["exists", "contains"])
                    .collect();
                supported.sort();
                return vec![PreflightProblem::new(
                    test_path,
                    "unsupported-check",
                    check_section,
                    format!(
                        "Unsupported check op {}. Supported ops: {}.",
                        show_value(op_val),
                        supported.join(", ")
                    ),
                )
                .with_step(step_num)];
            }
            let op = op_str.expect("checked");
            if target == "calls" || target == "error" {
                let allowed = if target == "calls" {
                    CALLS_OPS.join(", ")
                } else {
                    ERROR_OPS.join(", ")
                };
                if has_check_ref(check) {
                    return vec![PreflightProblem::new(
                        test_path,
                        "unsupported-check",
                        check_section,
                        format!("Cross-path reference checks (ref_target/ref_path) apply only to \"result\", \"world\", and \"input\" targets, not \"{target}\"."),
                    )
                    .with_step(step_num)
                    .with_hint(format!(
                        "Check target \"result\", \"world\", or \"input\", or use a literal value with an op supported for \"{target}\" ({allowed})."
                    ))];
                }
                if RULE_OPS.contains(&op) || op == "integer_relation" {
                    return vec![PreflightProblem::new(
                        test_path,
                        "unsupported-check",
                        check_section,
                        format!("Check op \"{op}\" applies only to \"result\", \"world\", and \"input\" targets; target \"{target}\" supports {allowed}."),
                    )
                    .with_step(step_num)
                    .with_hint(format!(
                        "Change target to \"result\", \"world\", or \"input\", or use a supported op for \"{target}\" ({allowed})."
                    ))];
                }
                if op == "contains" {
                    return vec![PreflightProblem::new(
                        test_path,
                        "unsupported-check",
                        check_section,
                        format!("Check op \"contains\" applies only to \"result\", \"world\", and \"input\" targets, not \"{target}\"."),
                    )
                    .with_step(step_num)
                    .with_hint(format!(
                        "Change target to \"result\", \"world\", or \"input\", or use a supported op for \"{target}\" ({allowed})."
                    ))];
                }
                if target == "calls" && op == "exists" {
                    return vec![PreflightProblem::new(
                        test_path,
                        "unsupported-check",
                        check_section,
                        "Target \"calls\" does not support op \"exists\"; it supports count, equals, not_equals, and one_of.",
                    )
                    .with_step(step_num)
                    .with_hint("Use \"equals\" with an integer call count (including 0) on /internal/<id> or /resources/<id>, or \"count\" on /internal or /resources.")];
                }
            }
            if target == "result" && error_step && result_with_error_refusal.is_none() {
                result_with_error_refusal = Some(
                    PreflightProblem::new(
                        test_path,
                        "invalid-check",
                        check_section.clone(),
                        "A step with expected_error cannot check a successful result. Check the error instead.",
                    )
                    .with_step(step_num),
                );
            }
            let cid_val = check.get("criterion_id").expect("checked");
            let Some(cid) = cid_val.as_str().filter(|c| ids.contains(c)) else {
                return vec![PreflightProblem::new(
                    test_path,
                    "unknown-criterion",
                    check_section,
                    format!(
                        "The check names {}, which is not a criterion ID.",
                        show_value(cid_val)
                    ),
                )
                .with_step(step_num)];
            };
            if exact_check(check) {
                exact.insert(cid);
            }
            if target == "error"
                && check.get("path").and_then(Value::as_str) == Some("/code")
                && op == "equals"
                && check.get("value") == expected_error
            {
                error_checks += 1;
            }
        }
        if error_step && error_checks == 0 {
            let exp_disp = expected_error
                .and_then(Value::as_str)
                .map(String::from)
                .unwrap_or_else(|| expected_error.map(|v| v.to_string()).unwrap_or_default());
            return vec![PreflightProblem::new(
                test_path,
                "missing-error-check",
                format!("{section}.checks"),
                format!("An error step needs one check: target \"error\", path \"/code\", op \"equals\", value \"{exp_disp}\"."),
            )
            .with_step(step_num)];
        }
        if let Some(refusal) = result_with_error_refusal {
            return vec![refusal];
        }
    }

    for step in steps {
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for chk_val in checks {
                if let Some(chk) = chk_val.as_object() {
                    let cid = chk
                        .get("criterion_id")
                        .and_then(Value::as_str)
                        .unwrap_or("");
                    if !exact.contains(cid) {
                        if !ordinary_inexact_check(chk) {
                            return vec![exact_problem(test_path, cid)];
                        }
                        if local_lint && !exemptions.contains(&cid) {
                            supplemental.insert(cid);
                        }
                    }
                }
            }
        }
    }
    if let Some(id) = scope.iter().find(|id| !exact.contains(*id)) {
        let text = criteria_arr
            .iter()
            .find(|c| c["id"].as_str() == Some(id))
            .and_then(|c| c["text"].as_str())
            .unwrap_or(id);
        return vec![PreflightProblem::new(
            test_path,
            "unchecked-criteria",
            "criteria_scope",
            format!(
                "Scoped criterion {} ({text}) needs an exact check in this test.",
                show_str(id)
            ),
        )];
    }
    // A companion still needs one exact check of its own to enter the union.
    if exact.is_empty() {
        if let Some(id) = supplemental.iter().min() {
            return vec![exact_problem(test_path, id)];
        }
        return vec![PreflightProblem::new(
            test_path,
            "unchecked-criteria",
            "criteria",
            "No criterion has an exact check.",
        )
        .with_hint("Add an exact result, world or call-count check for an observable criterion.")];
    }

    let mut assigned = vec![false; story.len()];
    let mut covered = vec![false; story.len()];
    let mut weak = vec![false; story.len()];
    for criterion in criteria_arr {
        let id = criterion["id"].as_str().expect("resolved criterion ID");
        let text = criterion["text"].as_str().expect("resolved criterion text");
        let matches = |index: usize| !assigned[index] && story[index] == text;
        let index = positional_index(&ExactJson::Str(id.to_string()))
            .checked_sub(1)
            .filter(|&index| index < story.len() && matches(index))
            .or_else(|| (0..story.len()).find(|&index| matches(index)))
            .expect("resolved criteria match the Story");
        assigned[index] = true;
        weak[index] = supplemental.contains(id);
        covered[index] = exact.contains(id) || exemptions.contains(&id);
    }
    *coverage = Some(StoryCoverage {
        names: story
            .iter()
            .enumerate()
            .map(|(index, text)| {
                criterion_name(text).map_or_else(|| format!("AC{}", index + 1), str::to_string)
            })
            .collect(),
        covered,
        supplemental: weak,
        authored: !scope.is_empty() || !exemptions.is_empty(),
    });
    Vec::new()
}

// Prompt: prompts/cli/runtime-seam.prompt.md

use crate::discovery::markdown_refs::story_complexity_warning_line;
use crate::discovery::preflight::schema::{show_str, show_value};
use crate::discovery::preflight::{prompt_refusal, prompt_schema_refusals, PreflightCache};
use crate::discovery::{read_text_file, PreflightProblem};
use crate::scenario::checks::{extract_story_criteria, numbered_story_criteria};
use crate::scenario::{criterion_content_id, V1_SCENARIO_SCHEMA};
use crate::workspace::WorkspacePolicy;
use regex::Regex;
use serde::Serialize;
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NotCheckedCriterion {
    pub criterion_id: String,
    pub text: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedCriterionPlan {
    pub criteria: Vec<(String, String)>,
    pub not_checked: Vec<NotCheckedCriterion>,
    pub checked: usize,
    /// Map from scenario-local `criterion_id` -> canonical Story-scoped slot key (`"slot:<idx>"`).
    pub story_key_by_id: HashMap<String, String>,
    /// Canonical Story-scoped keys in Story order (`"slot:0"`, `"slot:1"`, ...).
    pub story_keys: Vec<String>,
    /// Criteria that have at least one inexact check in `steps`.
    pub has_inexact_check_ids: HashSet<String>,
    /// `(step_id, criterion_id)` pairs where that step has >=1 exact check and 0 inexact checks.
    pub exact_only_step_pairs: HashSet<(String, String)>,
}

impl CapturedCriterionPlan {
    pub fn story_key_for(&self, criterion_id: &str) -> Option<&str> {
        self.story_key_by_id.get(criterion_id).map(String::as_str)
    }

    pub fn all_checks_exact_for(&self, criterion_id: &str) -> bool {
        !self.has_inexact_check_ids.contains(criterion_id)
            && !self
                .not_checked
                .iter()
                .any(|nc| nc.criterion_id == criterion_id)
    }

    pub fn step_checks_only_exact(&self, step_id: &str, criterion_id: &str) -> bool {
        self.exact_only_step_pairs
            .contains(&(step_id.to_string(), criterion_id.to_string()))
    }
}

fn positional_story_slot(id: &str, story_len: usize) -> Option<usize> {
    let trimmed = id.trim();
    let num_str = if let Some(rest) = trimmed
        .strip_prefix("ac-")
        .or_else(|| trimmed.strip_prefix("AC-"))
        .or_else(|| trimmed.strip_prefix("ac"))
        .or_else(|| trimmed.strip_prefix("AC"))
    {
        rest
    } else {
        trimmed
    };
    if num_str.is_empty() || !num_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let idx: usize = num_str.parse().ok()?;
    if idx >= 1 && idx <= story_len {
        Some(idx - 1)
    } else {
        None
    }
}

fn content_id_story_slot(
    id: &str,
    text: &str,
    story: &[String],
    story_path: Option<&str>,
) -> Option<usize> {
    let sp = story_path?;
    if !id.starts_with("ac-sha256-") {
        return None;
    }
    let base = criterion_content_id(text, sp);
    let occurrence: usize = if id == base {
        1
    } else {
        let suffix = id.strip_prefix(&format!("{base}-"))?;
        if suffix.is_empty() || !suffix.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let n: usize = suffix.parse().ok()?;
        if n < 2 {
            return None;
        }
        n
    };
    let mut seen = 0usize;
    for (slot, item) in story.iter().enumerate() {
        if item == text {
            seen += 1;
            if seen == occurrence {
                return Some(slot);
            }
        }
    }
    None
}

pub fn is_exact_check_obj(check: &Map<String, Value>) -> bool {
    let op = check.get("op").and_then(Value::as_str).unwrap_or("");
    is_exact_op(op) || (check.contains_key("html") && op == "exists")
}

fn exact_check(check: &Map<String, Value>) -> bool {
    is_exact_check_obj(check)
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

/// Compute the canonical criterion plan for a v1 scenario against its Story's criteria.
/// Single source of truth shared by preflight validation (`criterion_plan_valid`),
/// capture-time `check_exemptions` generation, and Story-level reconciliation.
pub fn compute_criterion_plan(
    doc: &Map<String, Value>,
    story: &[String],
) -> Option<CapturedCriterionPlan> {
    let criteria_arr = doc.get("criteria").and_then(Value::as_array)?;
    let steps = doc.get("steps").and_then(Value::as_array)?;
    if criteria_arr.is_empty() || doc.contains_key("criteria_scope") {
        return None;
    }
    if let Some(ex) = doc.get("check_exemptions") {
        if !ex.as_array().is_some_and(Vec::is_empty) {
            return None;
        }
    }
    let story_path = doc
        .get("story_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    let mut declared: HashSet<String> = HashSet::new();
    let mut criteria: Vec<(String, String)> = Vec::with_capacity(criteria_arr.len());
    for item in criteria_arr {
        let obj = item.as_object()?;
        if obj.len() != 2 {
            return None;
        }
        let id = obj
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())?;
        let text = obj.get("text").and_then(Value::as_str)?;
        if !declared.insert(id.to_string()) {
            return None;
        }
        criteria.push((id.to_string(), text.to_string()));
    }
    // Resolve declared scenario criteria onto canonical Story slots (`0..story.len()`):
    // Pass 1 aligns explicit positional (`ac-2`, `AC2`, `2`) or content IDs (`ac-sha256-...`)
    // to their matching Story slot when the text matches; Pass 2 matches remaining declarations
    // to the first unused Story slot with identical text.
    let mut slot_taken: Vec<bool> = vec![false; story.len()];
    let mut decl_slots: Vec<Option<usize>> = vec![None; criteria.len()];
    for (i, (id, text)) in criteria.iter().enumerate() {
        let preferred = positional_story_slot(id, story.len())
            .or_else(|| content_id_story_slot(id, text, story, story_path));
        if let Some(slot) = preferred {
            if !slot_taken[slot] && story[slot] == *text {
                slot_taken[slot] = true;
                decl_slots[i] = Some(slot);
            }
        }
    }
    for (i, (_, text)) in criteria.iter().enumerate() {
        if decl_slots[i].is_some() {
            continue;
        }
        let slot = story
            .iter()
            .enumerate()
            .position(|(idx, s)| !slot_taken[idx] && s == text)?;
        slot_taken[slot] = true;
        decl_slots[i] = Some(slot);
    }

    let mut story_key_by_id: HashMap<String, String> = HashMap::with_capacity(story.len());
    for ((id, _), slot) in criteria.iter().zip(decl_slots.iter()) {
        if let Some(slot) = slot {
            story_key_by_id.insert(id.clone(), format!("slot:{slot}"));
        }
    }

    let mut assigned: HashSet<String> = HashSet::new();
    let mut exact: HashSet<String> = HashSet::new();
    let mut has_inexact_check_ids: HashSet<String> = HashSet::new();
    let mut exact_step_pairs: HashSet<(String, String)> = HashSet::new();
    let mut inexact_step_pairs: HashSet<(String, String)> = HashSet::new();
    for step in steps {
        let step_id = step
            .get("step_id")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for chk_val in checks {
                let chk = chk_val.as_object()?;
                let cid = chk.get("criterion_id").and_then(Value::as_str)?;
                if !declared.contains(cid) {
                    return None;
                }
                assigned.insert(cid.to_string());
                if exact_check(chk) {
                    exact.insert(cid.to_string());
                    if !step_id.is_empty() {
                        exact_step_pairs.insert((step_id.clone(), cid.to_string()));
                    }
                } else {
                    has_inexact_check_ids.insert(cid.to_string());
                    if !step_id.is_empty() {
                        inexact_step_pairs.insert((step_id.clone(), cid.to_string()));
                    }
                }
            }
        }
    }
    for step in steps {
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for chk_val in checks {
                let chk = chk_val.as_object()?;
                let cid = chk
                    .get("criterion_id")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                if !exact.contains(cid) && !ordinary_inexact_check(chk) {
                    return None;
                }
            }
        }
    }

    let mut not_checked: Vec<NotCheckedCriterion> = Vec::new();
    for (id, text) in &criteria {
        if !exact.contains(id) {
            let reason = if assigned.contains(id) {
                "no exact check is assigned"
            } else {
                "no check is assigned"
            };
            not_checked.push(NotCheckedCriterion {
                criterion_id: id.clone(),
                text: text.clone(),
                reason: reason.to_string(),
            });
        }
    }

    let mut used: HashSet<String> = criteria.iter().map(|(id, _)| id.clone()).collect();
    let use_content_ids = story_path.is_some()
        && !criteria.is_empty()
        && criteria.iter().all(|(id, _)| id.starts_with("ac-sha256-"));

    for (index, text) in story.iter().enumerate() {
        if slot_taken[index] {
            continue;
        }
        let base = if use_content_ids {
            criterion_content_id(text, story_path.expect("checked"))
        } else {
            format!("ac-{}", index + 1)
        };
        let mut id = base.clone();
        let mut n = 2usize;
        while used.contains(&id) {
            id = format!("{base}-{n}");
            n += 1;
        }
        used.insert(id.clone());
        story_key_by_id.insert(id.clone(), format!("slot:{index}"));
        criteria.push((id.clone(), text.clone()));
        not_checked.push(NotCheckedCriterion {
            criterion_id: id,
            text: text.clone(),
            reason: "the test has no criterion for this Story item".to_string(),
        });
    }

    let exact_only_step_pairs: HashSet<(String, String)> = exact_step_pairs
        .difference(&inexact_step_pairs)
        .cloned()
        .collect();
    let story_keys: Vec<String> = (0..story.len())
        .map(|slot| format!("slot:{slot}"))
        .collect();
    let checked = criteria.len().saturating_sub(not_checked.len());
    Some(CapturedCriterionPlan {
        criteria,
        not_checked,
        checked,
        story_key_by_id,
        story_keys,
        has_inexact_check_ids,
        exact_only_step_pairs,
    })
}

pub fn criterion_plan_valid(doc: &Map<String, Value>, story: &[String]) -> bool {
    compute_criterion_plan(doc, story).is_some()
}

pub fn partial_test_refusal(doc: &Map<String, Value>, test_path: &str) -> Option<PreflightProblem> {
    if doc.contains_key("criteria_scope") {
        return Some(PreflightProblem::new(
            test_path,
            "pdd-partial-test",
            "criteria_scope",
            "In the beta a test checks the whole story. Remove criteria_scope and check_exemptions.",
        ));
    }
    if let Some(ex) = doc.get("check_exemptions") {
        if !ex.as_array().is_some_and(Vec::is_empty) {
            return Some(PreflightProblem::new(
                test_path,
                "pdd-partial-test",
                "check_exemptions",
                "In the beta a test checks the whole story. Remove criteria_scope and check_exemptions.",
            ));
        }
    }
    None
}

fn app_maps_refusal(doc: &Map<String, Value>, test_path: &str) -> Option<PreflightProblem> {
    let val = doc.get("app_maps")?;
    let Some(arr) = val.as_array() else {
        return Some(PreflightProblem::new(
            test_path,
            "invalid-app-maps",
            "app_maps",
            "app_maps must be a list of repository-relative paths.",
        ));
    };
    let mut seen = HashSet::new();
    for (index, item) in arr.iter().enumerate() {
        let section = format!("app_maps[{index}]");
        let Some(p) = item.as_str() else {
            return Some(PreflightProblem::new(
                test_path,
                "invalid-app-maps",
                section,
                "Each app map must be a safe repository-relative path.",
            ));
        };
        let bad = p.is_empty()
            || p.contains('\\')
            || p.chars().any(char::is_control)
            || (p.len() >= 2 && p.as_bytes()[0].is_ascii_alphabetic() && p.as_bytes()[1] == b':')
            || p.split('/')
                .any(|part| part.is_empty() || part == "." || part == "..");
        if bad {
            return Some(PreflightProblem::new(
                test_path,
                "invalid-app-maps",
                section,
                "Each app map must be a safe repository-relative path.",
            ));
        }
        if !seen.insert(p) {
            return Some(PreflightProblem::new(
                test_path,
                "invalid-app-maps",
                section,
                format!("{p} is listed twice."),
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
    app_maps_refusal(doc, test_path)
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
                "story-criteria-missing",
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
                "story-criteria-missing",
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
    if partial_test_refusal(doc, test_path).is_some() {
        return None;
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
        )
    };

    // 2. Native-only prompt freshness check across ALL visited prompts (runtime-preflight.mjs:2495-2497)
    for p in &visited_prompts {
        if let Some(pr) = cache.get_prompt_ok(p) {
            if pr.native_only() {
                if let Some(prob) = prompt_refusal(&pr, "interface") {
                    refusals.push(prob.with_path(test_path));
                }
            }
        }
    }

    // 3. Warnings from visited prompts & scenario complexity
    for p in &visited_prompts {
        if let Some(pr) = cache.get_prompt_ok(p) {
            if let Some(line) = cache.prose_warning_for_prompt(pr.path(), pr.text()) {
                if !warnings.contains(&line) {
                    warnings.push(line);
                }
            }
        }
    }
    if let Some(doc) = doc_opt {
        if let Some(line) =
            story_complexity_warning_line(test_path, test_story_path, doc, raw_line_count)
        {
            if !warnings.contains(&line) {
                warnings.push(line);
            }
        }
    }

    TestPreflightOutcome { refusals, warnings }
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
) -> Vec<PreflightProblem> {
    if let Some(err) = test_error {
        if let Some(sr) = short_refusal {
            return vec![PreflightProblem::new(
                test_path,
                sr.code(),
                sr.section(),
                sr.message(),
            )];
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
    if let Some(partial) = partial_test_refusal(doc, test_path) {
        return vec![partial];
    }

    let story_source: Arc<str> = if let Some(cached) = file_cache.get(story_path) {
        match cached {
            Some(s) => Arc::clone(s),
            None => {
                return vec![PreflightProblem::new(
                    test_path,
                    "source-unavailable",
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
                    "source-unavailable",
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
            "story-criteria-missing",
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
    let native = executable_paths
        .iter()
        .any(|p| cache.get_prompt_ok(p).is_some_and(|pr| pr.native_only()));
    let mut exact: HashSet<&str> = HashSet::new();
    let mut checked_schema_entries: HashSet<(&str, bool)> = HashSet::new();
    let has_doc_sim = resolved_doc
        .get("simulation")
        .and_then(Value::as_object)
        .is_some_and(|o| !o.is_empty());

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
        if !lazy_missing {
            if let Some(broken) = prompt_refusal(&prompt, &section) {
                return vec![broken.with_path(test_path).with_step(step_num)];
            }
        }

        let has_step_override = step
            .get("simulation_overrides")
            .and_then(Value::as_object)
            .is_some_and(|o| !o.is_empty());
        let skip_schema =
            !has_step_override && !checked_schema_entries.insert((entry_path, has_doc_sim));
        if !skip_schema {
            let mut sim_ports = HashSet::new();
            for bag in [
                resolved_doc.get("simulation"),
                step.get("simulation_overrides"),
            ] {
                if let Some(obj) = bag.and_then(Value::as_object) {
                    for key in obj.keys() {
                        sim_ports.insert(key.clone());
                        if let Some(dot) = key.find('.') {
                            if dot > 0 {
                                sim_ports.insert(key[..dot].to_string());
                            }
                        }
                    }
                }
            }
            let sim_ports_ref = (!sim_ports.is_empty()).then_some(&sim_ports);
            match prompt_schema_refusals(
                root,
                visible_set,
                workspace,
                entry_path,
                cache,
                allow_missing_interfaces,
                sim_ports_ref,
            ) {
                Ok(issues) => {
                    let filtered: Vec<PreflightProblem> = issues
                        .into_iter()
                        .filter(|p| !local_lint || !p.code().starts_with("graph-schema-"))
                        .collect();
                    if !filtered.is_empty() {
                        return filtered;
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

        let entry = if lazy_missing {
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
        if !lazy_missing && entry.is_none() && !native {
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
        if !lazy_missing && !native && error_step {
            let exp_val = expected_error.expect("present");
            let in_errors = entry
                .and_then(|e| e.get("errors"))
                .and_then(Value::as_array)
                .is_some_and(|errs| errs.contains(exp_val));
            if !in_errors {
                let exp_disp = exp_val
                    .as_str()
                    .map(String::from)
                    .unwrap_or_else(|| exp_val.to_string());
                return vec![PreflightProblem::new(
                    test_path,
                    "pdd-unknown-error",
                    format!("{section}.expected_error"),
                    format!("\"{exp_disp}\" is not in the errors of {operation} in {entry_path}."),
                )
                .with_step(step_num)];
            }
        }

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
                        "invalid-predicate",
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
            let target = target.expect("checked");
            let op_val = check.get("op").expect("checked");
            let op_str = op_val.as_str();
            if op_str.is_none_or(|o| !is_check_op(o)) {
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
                        "invalid-contains",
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
                        "invalid-call-check",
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
                    if !exact.contains(cid) && !ordinary_inexact_check(chk) {
                        return vec![PreflightProblem::new(
                            test_path,
                            "criterion-needs-exact-check",
                            "criteria",
                            format!("The checks for {cid} do not establish valid criterion coverage."),
                        )
                        .with_hint("Fix the check operation, target and JSON pointer before checking this test.")];
                    }
                }
            }
        }
    }
    if exact.is_empty() {
        return vec![PreflightProblem::new(
            test_path,
            "unchecked-criteria",
            "criteria",
            "No criterion has an exact check.",
        )
        .with_hint("Add an exact result, world or call-count check for an observable criterion.")];
    }

    Vec::new()
}

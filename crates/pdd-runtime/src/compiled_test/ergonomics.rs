// Prompt: prompts/cli/test-ergonomics.prompt.md

//! Scenario criteria classification and authored-suite preflight helpers for `--target code`.

use serde::Serialize;
use serde_json::Value;
use std::collections::HashSet;

#[derive(Debug, Clone, Serialize)]
pub struct TargetedScenarioClassification {
    pub is_targeted_slice: bool,
    pub own_checked_count: usize,
    pub sibling_covered_ids: Vec<String>,
    pub uncovered_ids: Vec<String>,
    pub can_pass_as_targeted_slice: bool,
}

pub fn classify_targeted_scenario_criteria(
    explicit_scenario_paths: &[String],
    target_test_path: &str,
    story_criteria_ids: &[String],
    own_checked_ids: &[String],
    sibling_checked_ids: &[String],
) -> TargetedScenarioClassification {
    let explicit_set: HashSet<&str> = explicit_scenario_paths
        .iter()
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .collect();
    let is_targeted_slice = !target_test_path.is_empty() && explicit_set.contains(target_test_path);

    let mut unique_story_ids: Vec<String> = Vec::new();
    let mut story_id_set: HashSet<String> = HashSet::new();
    for id in story_criteria_ids {
        if !id.is_empty() && story_id_set.insert(id.clone()) {
            unique_story_ids.push(id.clone());
        }
    }
    let own_set: HashSet<String> = own_checked_ids
        .iter()
        .filter(|id| story_id_set.contains(*id))
        .cloned()
        .collect();
    let sibling_set: HashSet<String> = sibling_checked_ids
        .iter()
        .filter(|id| story_id_set.contains(*id))
        .cloned()
        .collect();

    let mut sibling_covered_ids = Vec::new();
    let mut uncovered_ids = Vec::new();
    for id in &unique_story_ids {
        if own_set.contains(id) {
            continue;
        }
        if sibling_set.contains(id) {
            sibling_covered_ids.push(id.clone());
        } else {
            uncovered_ids.push(id.clone());
        }
    }

    let can_pass_as_targeted_slice = is_targeted_slice
        && !unique_story_ids.is_empty()
        && !own_set.is_empty()
        && uncovered_ids.is_empty();

    TargetedScenarioClassification {
        is_targeted_slice,
        own_checked_count: own_set.len(),
        sibling_covered_ids,
        uncovered_ids,
        can_pass_as_targeted_slice,
    }
}

pub fn scenario_checked_criterion_ids(doc: &Value) -> HashSet<String> {
    doc.get("steps")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|s| s.get("checks").and_then(Value::as_array))
        .flatten()
        .filter_map(|c| {
            c.get("criterion_id")
                .and_then(Value::as_str)
                .map(String::from)
        })
        .collect()
}

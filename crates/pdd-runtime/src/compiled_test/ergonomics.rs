// Prompt: prompts/cli/test-ergonomics.prompt.md

//! Scenario criteria classification and authored-suite preflight helpers for `--target code`.

use pdd_core::discovery::preflight::{has_authored_coverage, PreflightCache, StoryCoverage};
use pdd_core::discovery::{
    preflight_test_with_cache, DiscoveredProject, MatchedTest, PreflightProblem,
};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};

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

#[derive(Default)]
pub(crate) struct AuthoredSuitePreflight {
    pub files: HashMap<String, Vec<PreflightProblem>>,
    pub stories: BTreeMap<String, PreflightProblem>,
}

pub(crate) fn preflight_authored_suites(
    found: &DiscoveredProject,
    selected: &[MatchedTest],
    explicitly_selected: impl Fn(&str) -> bool,
    check_union: bool,
    cache: &mut PreflightCache,
) -> AuthoredSuitePreflight {
    let mut by_story: BTreeMap<&str, Vec<&MatchedTest>> = BTreeMap::new();
    for test in selected {
        if let Some(story) = test.story_path() {
            by_story.entry(story).or_default().push(test);
        }
    }
    let mut result = AuthoredSuitePreflight::default();
    for (story, tests) in by_story {
        if !tests
            .iter()
            .any(|test| test.doc().is_some_and(has_authored_coverage))
        {
            continue;
        }
        let explicit_companion =
            matches!(tests.as_slice(), [test] if explicitly_selected(test.path()));
        let mut coverage: Option<StoryCoverage> = None;
        for test in tests {
            let outcome = preflight_test_with_cache(found, test, true, false, cache);
            result
                .files
                .insert(test.path().to_string(), outcome.refusals);
            if let Some(covered) = outcome.coverage {
                if let Some(union) = &mut coverage {
                    union.include(&covered);
                } else {
                    coverage = Some(covered);
                }
            }
        }
        if check_union && !explicit_companion {
            if let Some(problem) = coverage.and_then(|union| union.unchecked(story)) {
                result.stories.insert(story.to_string(), problem);
            }
        }
    }
    result
}

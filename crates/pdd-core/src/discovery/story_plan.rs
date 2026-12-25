// Prompt: prompts/cli/story-test-plan.prompt.md

use super::preflight::{PreflightCache, StoryCoverage};
use super::{DiscoveredProject, MatchedTest, PreflightProblem, StreamedTestInspection};
use crate::scenario::exact_json::{
    parse_exact_json, parse_scenario_exact_json, stringify_scenario_exact_json, ExactJson,
    ExactValue,
};
use crate::scenario::{criterion_name, extract_story_criteria};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

pub const MIGRATION_WARNING: &str = "Run pdd migrate to switch to named criteria";

#[derive(Clone, Copy, Default)]
pub struct PlanOptions {
    pub include_documents: bool,
    pub explicit_file: bool,
}

pub struct PlannedFile<'a> {
    pub test: &'a MatchedTest,
    pub selected: bool,
    pub inspection: StreamedTestInspection,
    pub authored: Option<String>,
    pub compiled: Option<String>,
    pub names_by_id: BTreeMap<String, String>,
}

impl PlannedFile<'_> {
    pub fn exact_document(&self) -> Option<ExactValue> {
        let raw = self.compiled.as_deref()?;
        parse_exact_json(raw.strip_prefix('\u{feff}').unwrap_or(raw)).ok()
    }

    pub fn exact_authored_document(&self) -> Option<ExactValue> {
        let raw = self.authored.as_deref()?;
        parse_exact_json(raw.strip_prefix('\u{feff}').unwrap_or(raw)).ok()
    }

    /// Scenario-level lint suppressions extracted from local authored metadata
    /// (`lint_suppress` / `pdd_lint_suppress`), stripped before compilation and hosted upload.
    pub fn lint_suppress(&self) -> Vec<String> {
        let Some(doc) = self.exact_authored_document() else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for key in ["lint_suppress", "pdd_lint_suppress"] {
            if let Some(items) = doc.get(key).and_then(ExactValue::as_array) {
                for item in items {
                    if let Some(code) = item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                        out.push(code.to_string());
                    }
                }
            }
        }
        out
    }

    pub fn hosted_document(&self) -> Option<String> {
        let text = self.compiled.as_deref()?;
        let path = self.test.story_path()?;
        let wire =
            crate::scenario::bind_legacy_wire_ids(text, path).unwrap_or_else(|| text.to_string());
        scope_wire_document(&wire).or(Some(wire))
    }

    pub fn legacy(&self) -> bool {
        self.inspection.legacy
    }
}

fn scope_wire_document(wire: &str) -> Option<String> {
    let mut doc = parse_scenario_exact_json(wire).ok()?;
    let doc = doc.as_object_mut()?;
    if doc
        .get("check_exemptions")
        .is_some_and(|items| items.as_array().is_none_or(|rows| !rows.is_empty()))
    {
        return None;
    }
    let referenced: BTreeSet<_> = doc
        .get("steps")?
        .as_array()?
        .iter()
        .flat_map(|step| {
            ["checks", "simulation_overrides"]
                .into_iter()
                .filter_map(|key| step.get(key).and_then(ExactJson::as_array))
                .flatten()
        })
        .filter_map(|row| {
            row.get("criterion_id")
                .and_then(ExactJson::as_str)
                .map(str::to_string)
        })
        .collect();
    // References already use wire IDs here. A legacy AC number in the
    // planner cannot be compared with the translated content hash.
    let scoped = match doc.get("criteria_scope").and_then(ExactJson::as_array) {
        Some(scope) => scope
            .iter()
            .filter_map(ExactJson::as_str)
            .map(str::to_string)
            .collect(),
        None => referenced.clone(),
    };
    if referenced.is_empty() || !referenced.is_subset(&scoped) {
        return None;
    }
    let rows = doc.get_mut("criteria")?.as_array_mut()?;
    let original_count = rows.len();
    rows.retain(|row| {
        row.get("id")
            .and_then(ExactJson::as_str)
            .is_some_and(|id| scoped.contains(id))
    });
    if rows.len() == original_count || rows.is_empty() {
        return None;
    }
    let scope = rows
        .iter()
        .filter_map(|row| row.get("id").cloned())
        .collect();
    doc.insert("criteria_scope".to_string(), ExactJson::Array(scope));
    Some(format!(
        "{}\n",
        stringify_scenario_exact_json(&ExactJson::Object(doc.clone()), Some(2))
    ))
}

pub struct PlannedStory {
    pub members: Vec<String>,
    pub coverage: Option<StoryCoverage>,
    pub hosted_text: Option<String>,
}

pub struct StoryPlan<'a> {
    pub files: BTreeMap<String, PlannedFile<'a>>,
    pub stories: BTreeMap<String, PlannedStory>,
    explicit_file: bool,
}

impl StoryPlan<'_> {
    pub fn migration_warning(&self) -> bool {
        self.files
            .values()
            .any(|file| file.legacy() && file.inspection.refusals().is_empty())
    }

    pub fn coverage_problem(&self, story: &str) -> Option<PreflightProblem> {
        let story_plan = self.stories.get(story)?;
        if self.explicit_file
            && story_plan
                .members
                .iter()
                .filter(|path| self.files[*path].selected)
                .any(|path| {
                    let file = &self.files[path];
                    file.legacy()
                        && file
                            .inspection
                            .coverage()
                            .is_some_and(|coverage| coverage.authored)
                })
        {
            return None;
        }
        story_plan.coverage.as_ref()?.unchecked(story)
    }

    pub fn migration_coverage_problem(&self, story: &str) -> Option<PreflightProblem> {
        self.stories
            .get(story)?
            .coverage
            .as_ref()?
            .missing_exact(story)
    }
}

/// Read the selected work and its local siblings using the same discovery
/// snapshot, file cache and preflight for all callers.
pub fn plan<'a>(
    snapshot: &'a DiscoveredProject,
    selection: &[&'a MatchedTest],
    options: PlanOptions,
) -> StoryPlan<'a> {
    plan_with_preflight(snapshot, selection, options, false)
}

pub fn plan_for_lint<'a>(
    snapshot: &'a DiscoveredProject,
    selection: &[&'a MatchedTest],
    options: PlanOptions,
) -> StoryPlan<'a> {
    plan_with_preflight(snapshot, selection, options, true)
}

fn plan_with_preflight<'a>(
    snapshot: &'a DiscoveredProject,
    selection: &[&'a MatchedTest],
    options: PlanOptions,
    local_lint: bool,
) -> StoryPlan<'a> {
    let selected: BTreeSet<_> = selection.iter().map(|test| test.path()).collect();
    let selected_stories: BTreeSet<_> = selection
        .iter()
        .filter_map(|test| test.story_path())
        .collect();
    let mut output = StoryPlan {
        files: BTreeMap::new(),
        stories: BTreeMap::new(),
        explicit_file: options.explicit_file && selection.len() == 1,
    };
    let mut cache: HashMap<String, Option<Arc<str>>> = snapshot
        .story_texts()
        .iter()
        .map(|(path, text)| (path.clone(), Some(Arc::clone(text))))
        .collect();
    let mut preflight = PreflightCache::default();
    let siblings = snapshot.tests().iter().filter(|test| {
        !selected.contains(test.path())
            && test
                .story_path()
                .is_some_and(|path| selected_stories.contains(path))
    });
    let mut tests: Vec<_> = selection.iter().copied().chain(siblings).collect();
    tests.sort_by(|a, b| a.path().cmp(b.path()));
    for test in tests {
        let is_selected = selected.contains(test.path());
        let story_path = test.story_path();
        let mut inspection = snapshot.inspect_test_streaming_with_cache(
            test,
            &mut cache,
            &mut preflight,
            options.include_documents,
            local_lint,
        );
        if let Some(path) = story_path {
            let story = output
                .stories
                .entry(path.to_string())
                .or_insert_with(|| PlannedStory {
                    members: Vec::new(),
                    coverage: None,
                    hosted_text: options
                        .include_documents
                        .then(|| {
                            cache
                                .get(path)
                                .and_then(Option::as_deref)
                                .and_then(crate::scenario::story_criteria::hosted_story_text)
                        })
                        .flatten(),
                });
            story.members.push(test.path().to_string());
            if let Some(coverage) = inspection.coverage() {
                match &mut story.coverage {
                    Some(union) => union.include(coverage),
                    None => story.coverage = Some(coverage.clone()),
                }
            }
        }
        let (authored, compiled) = inspection
            .documents
            .take()
            .map_or((None, None), |(raw, compiled)| (Some(raw), Some(compiled)));
        let mut file = PlannedFile {
            test,
            selected: is_selected,
            inspection,
            authored,
            compiled,
            names_by_id: BTreeMap::new(),
        };
        let source = story_path
            .and_then(|path| cache.get(path))
            .and_then(Option::as_deref);
        let items = extract_story_criteria(source);
        if !items.is_empty() {
            if let Some(doc) = file.exact_document() {
                for row in doc
                    .get("criteria")
                    .and_then(ExactValue::as_array)
                    .unwrap_or_default()
                {
                    let Some((id, text)) = row
                        .get("id")
                        .and_then(ExactValue::as_str)
                        .zip(row.get("text").and_then(ExactValue::as_str))
                    else {
                        continue;
                    };
                    if let Some((index, item)) = items
                        .iter()
                        .enumerate()
                        .find(|(_, item)| item.as_str() == text)
                    {
                        let name = criterion_name(item)
                            .map_or_else(|| format!("AC{}", index + 1), str::to_string);
                        file.names_by_id.insert(id.to_string(), name);
                    }
                }
            }
        }
        output.files.insert(test.path().to_string(), file);
    }
    output
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Passed,
    Failed,
    Partial,
}

#[derive(Serialize)]
pub struct StoryResult {
    pub path: String,
    pub state: Verdict,
    pub criteria: BTreeMap<String, Verdict>,
    pub members: Vec<String>,
    pub incomplete_files: Vec<String>,
}

/// A result belongs to one planned check location, using zero-based step and
/// check indices. File verdicts keep refusal, skip and empty runs visible.
#[derive(Default)]
pub struct RunResults {
    pub files: BTreeMap<String, Verdict>,
    pub checks: BTreeMap<(String, usize, usize), Verdict>,
}

#[derive(Default)]
pub struct ReportingPlan {
    stories: Vec<ReportingStory>,
    pub files: BTreeMap<String, Vec<PlannedCheck>>,
    pub explicit_file: bool,
}

struct ReportingStory {
    path: String,
    members: Vec<String>,
    names: Vec<String>,
    covered: bool,
}

pub struct PlannedCheck {
    pub step: usize,
    pub check: usize,
    pub name: String,
    pub wire_id: String,
    pub step_id: String,
    pub target: String,
    pub html: bool,
    pub path: String,
    exact: bool,
}

impl StoryPlan<'_> {
    pub fn reporting(&self) -> ReportingPlan {
        let mut reporting = ReportingPlan {
            explicit_file: self.explicit_file,
            ..ReportingPlan::default()
        };
        for (path, story) in &self.stories {
            if !story
                .members
                .iter()
                .any(|member| !self.files[member].names_by_id.is_empty())
            {
                continue;
            }
            let names = story
                .coverage
                .as_ref()
                .map(|coverage| coverage.names().map(|(name, _)| name.to_string()).collect())
                .unwrap_or_default();
            reporting.stories.push(ReportingStory {
                path: path.clone(),
                members: story.members.clone(),
                names,
                covered: self.coverage_problem(path).is_none(),
            });
            for member in &story.members {
                let file = &self.files[member];
                let Some(doc) = file
                    .compiled
                    .as_deref()
                    .and_then(|text| serde_json::from_str::<serde_json::Value>(text).ok())
                else {
                    continue;
                };
                let mut checks = Vec::new();
                for (step, value) in doc["steps"].as_array().into_iter().flatten().enumerate() {
                    let step_id = value["step_id"].as_str().unwrap_or_default();
                    for (check, value) in
                        value["checks"].as_array().into_iter().flatten().enumerate()
                    {
                        let Some(id) = value["criterion_id"].as_str() else {
                            continue;
                        };
                        let Some(name) = file.names_by_id.get(id) else {
                            continue;
                        };
                        let wire_id = doc["criteria"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .find(|row| row["id"].as_str() == Some(id))
                            .and_then(|row| row["text"].as_str())
                            .map_or_else(
                                || id.to_string(),
                                |text| crate::scenario::criterion_content_id(text, path),
                            );
                        checks.push(PlannedCheck {
                            step,
                            check,
                            name: name.clone(),
                            wire_id,
                            step_id: step_id.to_string(),
                            html: value.get("html").is_some(),
                            target: value["target"].as_str().unwrap_or_default().to_string(),
                            path: value["path"].as_str().unwrap_or_default().to_string(),
                            exact: value.as_object().is_some_and(super::preflight::exact_check),
                        });
                    }
                }
                reporting.files.insert(member.clone(), checks);
            }
        }
        reporting
    }
}

pub fn summarize(plan: &ReportingPlan, results: &RunResults) -> Vec<StoryResult> {
    plan.stories
        .iter()
        .map(|story| {
            let mut state = if story.covered {
                Verdict::Passed
            } else {
                Verdict::Partial
            };
            let mut criteria: BTreeMap<_, _> = story
                .names
                .iter()
                .map(|name| (name.clone(), None))
                .collect();
            let mut exact_passes = BTreeSet::new();
            for member in &story.members {
                let file_state = results
                    .files
                    .get(member)
                    .copied()
                    .unwrap_or(Verdict::Partial);
                state = merge_verdict(state, file_state);
                for check in plan.files.get(member).into_iter().flatten() {
                    let verdict = results
                        .checks
                        .get(&(member.clone(), check.step, check.check))
                        .copied()
                        .unwrap_or(Verdict::Partial);
                    if verdict == Verdict::Passed && check.exact {
                        exact_passes.insert(&check.name);
                    }
                    let entry = criteria.entry(check.name.clone()).or_default();
                    *entry = Some(entry.map_or(verdict, |current| merge_verdict(current, verdict)));
                }
            }
            let criteria = criteria
                .into_iter()
                .map(|(name, value)| {
                    let verdict = value.unwrap_or(Verdict::Partial);
                    let verdict = if verdict == Verdict::Passed && !exact_passes.contains(&name) {
                        Verdict::Partial
                    } else {
                        verdict
                    };
                    state = merge_verdict(state, verdict);
                    (name, verdict)
                })
                .collect();
            StoryResult {
                path: story.path.clone(),
                state,
                criteria,
                members: story.members.clone(),
                incomplete_files: story
                    .members
                    .iter()
                    .filter(|member| {
                        !matches!(
                            results.files.get(*member),
                            Some(Verdict::Passed | Verdict::Failed)
                        )
                    })
                    .cloned()
                    .collect(),
            }
        })
        .collect()
}

fn merge_verdict(left: Verdict, right: Verdict) -> Verdict {
    match (left, right) {
        (Verdict::Failed, _) | (_, Verdict::Failed) => Verdict::Failed,
        (Verdict::Partial, _) | (_, Verdict::Partial) => Verdict::Partial,
        _ => Verdict::Passed,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    #[test]
    fn split_wire_scope_follows_translated_long_ids_and_overrides() {
        let story = "user_stories/split.md";
        let doc = json!({"criteria":[{"id":"AC1","text":"A"},{"id":"AC2","text":"B"},{"id":"AC3","text":"C"}],
            "check_exemptions":[],"steps":[{"checks":[{"criterion_id":"AC2"}],"simulation_overrides":[{"criterion_id":"AC3"}]}]});
        let wire = crate::scenario::bind_legacy_wire_ids(&doc.to_string(), story).unwrap();
        let scoped: Value = serde_json::from_str(&scope_wire_document(&wire).unwrap()).unwrap();
        let ids = ["B", "C"].map(|item| crate::scenario::criterion_content_id(item, story));
        assert_eq!(scoped["criteria_scope"], json!(ids));
        assert_eq!(scoped["criteria"].as_array().unwrap().len(), 2);
        assert_eq!(scoped["steps"][0]["checks"][0]["criterion_id"], ids[0]);
        assert_eq!(
            scoped["steps"][0]["simulation_overrides"][0]["criterion_id"],
            ids[1]
        );
    }
}

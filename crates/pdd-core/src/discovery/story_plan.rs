// Prompt: prompts/cli/story-test-plan.prompt.md

use super::preflight::{PreflightCache, StoryCoverage};
use super::{DiscoveredProject, MatchedTest, PreflightProblem, StreamedTestInspection};
use crate::scenario::exact_json::{
    parse_exact_json, parse_scenario_exact_json, stringify_scenario_exact_json, ExactJson,
    ExactValue,
};
use crate::scenario::{
    criterion_name, extract_negative_probes, extract_story_criteria, negative_probe_criteria,
    negative_probe_steps, strip_wire_phase, NegativeProbe, ScenarioPhase,
};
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
    pub phase: ScenarioPhase,
    pub inspection: StreamedTestInspection,
    pub authored: Option<String>,
    pub compiled: Option<String>,
    pub names_by_id: BTreeMap<String, String>,
    pub negative_probes: Vec<NegativeProbe>,
}

impl PlannedFile<'_> {
    pub fn exact_document(&self) -> Option<ExactValue> {
        parse_exact_json(self.compiled.as_deref()?).ok()
    }

    pub fn hosted_document(&self) -> Option<String> {
        let text = self.compiled.as_deref()?;
        let path = self.test.story_path()?;
        let wire =
            crate::scenario::bind_legacy_wire_ids(text, path).unwrap_or_else(|| text.to_string());
        let wire = strip_wire_phase(&wire).unwrap_or(wire);
        scope_wire_document(&wire).or(Some(wire))
    }

    pub fn legacy(&self) -> bool {
        self.inspection.legacy
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DroppedNegativeProbeSource {
    pub scenario_path: String,
    pub phase: ScenarioPhase,
    pub step_ids: Vec<String>,
    pub criteria: Vec<String>,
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

    pub fn has_selected_prompt_pr(&self, story: &str) -> bool {
        self.stories.get(story).is_some_and(|planned| {
            planned.members.iter().any(|member| {
                let file = &self.files[member];
                file.selected && file.phase.is_prompt_pr()
            })
        })
    }

    /// Return unselected baseline siblings for `story` that carry negative probes
    /// not already negatively probed by any selected companion.
    pub fn dropped_negative_probes(&self, story: &str) -> Vec<DroppedNegativeProbeSource> {
        let Some(planned) = self.stories.get(story) else {
            return Vec::new();
        };
        let mut selected_probed_criteria = BTreeSet::new();
        for member in &planned.members {
            let file = &self.files[member];
            if file.selected {
                selected_probed_criteria.extend(negative_probe_criteria(&file.negative_probes));
            }
        }
        let mut dropped = Vec::new();
        for member in &planned.members {
            let file = &self.files[member];
            if file.selected || file.phase.is_prompt_pr() || file.negative_probes.is_empty() {
                continue;
            }
            let sibling_criteria = negative_probe_criteria(&file.negative_probes);
            let missing_criteria: Vec<String> = sibling_criteria
                .into_iter()
                .filter(|name| !selected_probed_criteria.contains(name))
                .collect();
            let step_ids: Vec<String> = negative_probe_steps(&file.negative_probes)
                .into_iter()
                .collect();
            if !missing_criteria.is_empty()
                || (selected_probed_criteria.is_empty() && !step_ids.is_empty())
            {
                dropped.push(DroppedNegativeProbeSource {
                    scenario_path: member.clone(),
                    phase: file.phase,
                    step_ids,
                    criteria: missing_criteria,
                });
            }
        }
        dropped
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
        let phase = inspection.phase();
        let mut file = PlannedFile {
            test,
            selected: is_selected,
            phase,
            inspection,
            authored,
            compiled,
            names_by_id: BTreeMap::new(),
            negative_probes: Vec::new(),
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
        if let Some(doc_val) = file
            .compiled
            .as_deref()
            .and_then(|text| serde_json::from_str::<serde_json::Value>(text).ok())
        {
            file.negative_probes = extract_negative_probes(&doc_val, &file.names_by_id);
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

    #[test]
    fn phase_prompt_pr_validates_strips_from_wire_and_detects_dropped_negative_probes() {
        use crate::discovery::discover_project_with_files;
        use crate::discovery::markdown_refs::story_complexity_warning_line;
        use crate::scenario::{compile_scenario_text, ScenarioPhase};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("prompts")).unwrap();
        std::fs::create_dir_all(root.join("user_stories")).unwrap();
        std::fs::create_dir_all(root.join("tests")).unwrap();

        let prompt = "# Vault\n\n### `read`\n\nReads a file or returns `path_traversal`.\n\n### `preview`\n\nReturns v2 preview.\n";
        let story = "# Vault access\n\nAs an operator, I want safe previews, so that secret paths stay blocked.\n\n## Acceptance criteria\n\n1. **read-file** Reading a normal file returns hello.\n2. **reject-traversal** Reading a traversal path returns path_traversal and performs zero writes.\n3. **preview-v2** Requesting a v2 preview returns v2.\n";
        let baseline = r#"{
  "entry_path": "prompts/vault.prompt.md",
  "steps": [
    {
      "id": "read-ok",
      "op": "read",
      "input": {"path": "notes.md"},
      "checks": {"read-file": [["result", "/text", "=", "hello"]]}
    },
    {
      "id": "deny-traversal",
      "op": "read",
      "input": {"path": "../secret"},
      "error": "path_traversal",
      "checks": {
        "reject-traversal": [
          ["error", "/code", "=", "path_traversal"],
          ["calls", "fs.write", "=", 0]
        ]
      }
    }
  ]
}"#;
        let delta = r#"{
  "phase": "prompt-pr",
  "entry_path": "prompts/vault.prompt.md",
  "steps": [
    {
      "id": "preview-v2-step",
      "op": "preview",
      "input": {"path": "notes.md", "version": 2},
      "checks": {"preview-v2": [["result", "/version", "=", "v2"]]}
    }
  ]
}"#;
        std::fs::write(root.join("prompts/vault.prompt.md"), prompt).unwrap();
        std::fs::write(root.join("user_stories/vault.md"), story).unwrap();
        std::fs::write(root.join("tests/vault.json"), baseline).unwrap();
        std::fs::write(root.join("tests/vault.delta.json"), delta).unwrap();

        // Invalid phase is refused offline.
        let bad = compile_scenario_text(
            r#"{"phase":"staging","entry_path":"prompts/vault.prompt.md","steps":[{"id":"s1","op":"read","input":{},"checks":{"read-file":[["result","/ok","=",true]]}}]}"#,
            "tests/vault.bad.json",
            Some("user_stories/vault.md"),
            Some(story),
        )
        .unwrap();
        assert_eq!(bad.refusal().unwrap().code(), "invalid-document");
        assert_eq!(bad.refusal().unwrap().section(), "phase");

        let files = vec![
            "prompts/vault.prompt.md".to_string(),
            "user_stories/vault.md".to_string(),
            "tests/vault.json".to_string(),
            "tests/vault.delta.json".to_string(),
        ];
        let found = discover_project_with_files(root, Some(&files), true).unwrap();

        // Full Story union has zero dropped negative probes and strips "phase" from wire payload.
        let all_selected: Vec<_> = found.tests().iter().collect();
        let union_plan = plan(
            &found,
            &all_selected,
            PlanOptions {
                include_documents: true,
                explicit_file: false,
            },
        );
        assert!(union_plan
            .coverage_problem("user_stories/vault.md")
            .is_none());
        assert!(union_plan
            .dropped_negative_probes("user_stories/vault.md")
            .is_empty());
        let delta_file = &union_plan.files["tests/vault.delta.json"];
        assert_eq!(delta_file.phase, ScenarioPhase::PromptPr);
        let wire: Value = serde_json::from_str(&delta_file.hosted_document().unwrap()).unwrap();
        assert!(
            wire.get("phase").is_none(),
            "hosted wire payload must strip local-only phase key: {wire}"
        );

        // Selecting ONLY the prompt-pr delta surfaces the omitted baseline negative probes.
        let delta_only: Vec<_> = found
            .tests()
            .iter()
            .filter(|t| t.path() == "tests/vault.delta.json")
            .collect();
        let narrow_plan = plan(
            &found,
            &delta_only,
            PlanOptions {
                include_documents: true,
                explicit_file: true,
            },
        );
        assert!(narrow_plan.has_selected_prompt_pr("user_stories/vault.md"));
        let dropped = narrow_plan.dropped_negative_probes("user_stories/vault.md");
        assert_eq!(dropped.len(), 1);
        assert_eq!(dropped[0].scenario_path, "tests/vault.json");
        assert_eq!(dropped[0].criteria, vec!["reject-traversal"]);
        assert_eq!(dropped[0].step_ids, vec!["deny-traversal"]);

        // Oversized Story warning teaches companion-split anti-deferral guidance.
        let big_steps: Vec<Value> = (1..=16)
            .map(|i| json!({"step_id": format!("s{i}")}))
            .collect();
        let warn = story_complexity_warning_line(
            "tests/vault.json",
            Some("user_stories/vault.md"),
            &json!({"steps": big_steps}),
            50,
        )
        .unwrap();
        assert!(
            warn.contains("companion scenario files") && warn.contains("rather than dropping"),
            "oversized warning must teach companion split instead of deferral: {warn}"
        );
    }
}

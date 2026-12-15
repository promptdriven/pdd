// Prompt: prompts/cli/owner-migrate.prompt.md

use super::preflight::PreflightCache;
use super::story_plan::{plan, PlanOptions, PlannedFile};
use super::{discover_project, ClosureMemo};
use crate::ownership::migrate::MigrationError;
use crate::scenario::exact_json::{
    parse_scenario_exact_json, stringify_scenario_exact_json, ExactJson, ExactObj,
};
use crate::scenario::story_criteria::name_story_criteria;
use crate::scenario::{
    compile_scenario_text, criterion_content_id, criterion_name, extract_story_criteria,
};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use tempfile::NamedTempFile;

struct Edit {
    path: String,
    original: String,
    updated: String,
}

pub struct StoryMigration {
    groups: Vec<Result<Vec<Edit>, MigrationError>>,
}

pub fn prepare(root: &Path) -> Result<StoryMigration, MigrationError> {
    let found = discover_project(root, true)
        .map_err(|err| MigrationError::Invalid(err.message().to_string()))?;
    let selection: Vec<_> = found.tests().iter().collect();
    let plan = plan(
        &found,
        &selection,
        PlanOptions {
            include_documents: true,
            explicit_file: false,
        },
    );
    let mut groups = Vec::new();
    let mut ambiguous = BTreeSet::new();
    for file in plan.files.values() {
        if let Some(problem) = file.test.problem() {
            ambiguous.extend(file.test.story_paths());
            groups.push(Err(invalid(file.test.path(), problem)));
        }
    }
    let ordered_stories: BTreeMap<_, _> = found.story_texts().iter().collect();
    for (path, source) in ordered_stories {
        if !ambiguous.contains(path) {
            groups.push(prepare_group(&found, &plan, path, source));
        }
    }
    Ok(StoryMigration { groups })
}

fn prepare_group(
    found: &super::DiscoveredProject,
    plan: &super::story_plan::StoryPlan<'_>,
    path: &str,
    source: &str,
) -> Result<Vec<Edit>, MigrationError> {
    let story = plan.stories.get(path);
    let updated = match name_story_criteria(source) {
        Ok(updated) => updated,
        Err(_) if story.is_none() => return Ok(Vec::new()),
        Err(message) => return Err(invalid(path, &message)),
    };
    let mut edits = Vec::new();
    if let Some(story) = story {
        let old_items = extract_story_criteria(Some(source));
        let new_items = extract_story_criteria(Some(&updated));
        let story_changed = updated != source;
        let needs_migration = story_changed
            || story
                .members
                .iter()
                .any(|member| plan.files[member].legacy());
        if needs_migration {
            let mut coverage = story.coverage.clone();
            for member in &story.members {
                let file = &plan.files[member];
                // An already named companion can compile once all Story items have names.
                let rechecked = (story_changed
                    && !file.legacy()
                    && !file.inspection.refusals().is_empty())
                .then(|| {
                    found.inspect_test_streaming_with_cache(
                        file.test,
                        &mut HashMap::from([(path.to_string(), Some(Arc::from(updated.as_str())))]),
                        &mut ClosureMemo::default(),
                        &mut PreflightCache::default(),
                        true,
                    )
                });
                let inspection = rechecked.as_ref().unwrap_or(&file.inspection);
                if let Some(problem) = inspection.refusals().first() {
                    return Err(invalid(member, problem.message()));
                }
                if let Some(rechecked) = rechecked {
                    if let Some((_, compiled)) = &rechecked.documents {
                        validate_existing_links(member, path, compiled, &old_items)?;
                    }
                    if let Some(additional) = rechecked.coverage() {
                        match &mut coverage {
                            Some(coverage) => coverage.include(additional),
                            None => coverage = Some(additional.clone()),
                        }
                    }
                }
                if file.legacy() {
                    edits.push(convert(file, path, &updated, &old_items, &new_items)?);
                }
            }
            if let Some(problem) =
                coverage.and_then(|coverage| coverage.lost_exemption_coverage(path))
            {
                return Err(invalid(path, problem.message()));
            }
        }
    }
    if updated != source {
        edits.push(Edit {
            path: path.to_string(),
            original: source.to_string(),
            updated,
        });
    }
    Ok(edits)
}

fn invalid(path: &str, message: &str) -> MigrationError {
    MigrationError::Invalid(format!("Cannot migrate {path}: {message}"))
}

fn validate_existing_links(
    test: &str,
    story: &str,
    compiled: &str,
    old_items: &[String],
) -> Result<(), MigrationError> {
    let ids: BTreeSet<_> = old_items
        .iter()
        .filter(|item| criterion_name(item).is_some())
        .map(|item| criterion_content_id(item, story))
        .collect();
    let doc = parse_scenario_exact_json(compiled).map_err(|message| invalid(test, &message))?;
    for step in doc
        .get("steps")
        .and_then(ExactJson::as_array)
        .into_iter()
        .flatten()
    {
        for key in ["checks", "simulation_overrides"] {
            for row in step
                .get(key)
                .and_then(ExactJson::as_array)
                .into_iter()
                .flatten()
            {
                let id = row.get("criterion_id").and_then(ExactJson::as_str);
                if !id.is_some_and(|id| ids.contains(id)) {
                    return Err(invalid(
                        test,
                        "a check or override refers to a name the Story did not declare.",
                    ));
                }
            }
        }
    }
    Ok(())
}

fn convert(
    file: &PlannedFile<'_>,
    path: &str,
    updated_story: &str,
    old_items: &[String],
    new_items: &[String],
) -> Result<Edit, MigrationError> {
    let test = file.test.path();
    let original = file
        .authored
        .as_deref()
        .ok_or_else(|| invalid(test, "test file is unreadable."))?;
    let normalized = file
        .compiled
        .as_deref()
        .ok_or_else(|| invalid(test, "test file cannot be compiled."))?;
    let mut raw = parse_scenario_exact_json(original).map_err(|message| invalid(test, &message))?;
    let compiled =
        parse_scenario_exact_json(normalized).map_err(|message| invalid(test, &message))?;
    let names = match_names(&compiled, path, old_items, new_items)
        .map_err(|message| invalid(test, &message))?;
    if raw
        .get("story_path")
        .and_then(ExactJson::as_str)
        .is_some_and(|declared| declared != path)
    {
        return Err(invalid(
            test,
            "the declared Story conflicts with the filename.",
        ));
    }
    let raw = raw
        .as_object_mut()
        .ok_or_else(|| invalid(test, "expected a scenario object."))?;
    let steps = raw
        .get_mut("steps")
        .and_then(ExactJson::as_array_mut)
        .ok_or_else(|| invalid(test, "expected scenario steps."))?;
    let compiled_steps = compiled
        .get("steps")
        .and_then(ExactJson::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default();
    if steps.len() != compiled_steps.len() {
        return Err(invalid(test, "the step counts differ."));
    }
    for (step, compiled_step) in steps.iter_mut().zip(compiled_steps) {
        convert_step(step, compiled_step, &names).map_err(|message| invalid(test, &message))?;
    }
    for key in [
        "schema_version",
        "story_path",
        "criteria",
        "criteria_scope",
        "check_exemptions",
    ] {
        raw.remove(key);
    }
    let updated = format_named_scenario(&ExactJson::Object(raw.clone()));
    let new_doc = compile_scenario_text(&updated, test, Some(path), Some(updated_story))
        .map_err(|message| invalid(test, &message))?;
    if let Some(refusal) = new_doc.refusal() {
        return Err(invalid(test, refusal.message()));
    }
    let new_exact =
        parse_scenario_exact_json(new_doc.text()).map_err(|message| invalid(test, &message))?;
    let new_ids = new_items
        .iter()
        .filter_map(|item| {
            criterion_name(item).map(|name| (criterion_content_id(item, path), name.to_string()))
        })
        .collect();
    if comparable(compiled, &names)
        .is_none_or(|original| Some(original) != comparable(new_exact, &new_ids))
    {
        return Err(invalid(
            test,
            "conversion would change the expanded scenario.",
        ));
    }
    Ok(Edit {
        path: test.to_string(),
        original: original.to_string(),
        updated,
    })
}

fn format_named_scenario(doc: &ExactJson) -> String {
    let mut text = stringify_scenario_exact_json(doc, Some(2));
    let indentation = "\n          ";
    let mut replacements = BTreeMap::new();
    for step in doc
        .get("steps")
        .and_then(ExactJson::as_array)
        .into_iter()
        .flatten()
    {
        let Some(groups) = step.get("checks").and_then(ExactJson::as_object) else {
            continue;
        };
        for group in groups.values().filter_map(ExactJson::as_array) {
            for (tuple, items) in group
                .iter()
                .filter_map(|item| item.as_array().map(|items| (item, items)))
            {
                let elements: Vec<_> = items
                    .iter()
                    .map(|item| stringify_scenario_exact_json(item, None))
                    .collect();
                let short = format!("[{}]", elements.join(", "));
                if short.len() <= 160 {
                    let pretty =
                        stringify_scenario_exact_json(tuple, Some(2)).replace('\n', indentation);
                    replacements.insert(
                        format!("{indentation}{pretty}"),
                        format!("{indentation}{short}"),
                    );
                }
            }
        }
    }
    for (expanded, compact) in replacements {
        text = text.replace(&expanded, &compact);
    }
    text.push('\n');
    text
}

fn match_names(
    compiled: &ExactJson,
    path: &str,
    old_items: &[String],
    new_items: &[String],
) -> Result<BTreeMap<String, String>, String> {
    let rows = compiled
        .get("criteria")
        .and_then(ExactJson::as_array)
        .ok_or("the criteria could not be resolved.")?;
    let mut names = BTreeMap::new();
    for row in rows {
        let id = row
            .get("id")
            .and_then(ExactJson::as_str)
            .ok_or("a criterion ID is missing.")?;
        let text = row
            .get("text")
            .and_then(ExactJson::as_str)
            .ok_or("criterion text is missing.")?;
        let positional = crate::scenario::checks::positional_index(&ExactJson::Str(id.to_string()));
        let mut matching = old_items
            .iter()
            .enumerate()
            .filter_map(|(index, item)| (item == text).then_some(index));
        let first = matching.next();
        let index = if id.starts_with("ac-sha256-") && criterion_content_id(text, path) != id {
            None
        } else if positional > 0
            && old_items
                .get(positional - 1)
                .is_some_and(|item| item == text)
        {
            Some(positional - 1)
        } else if matching.next().is_none() {
            first
        } else {
            None
        };
        let name = index
            .and_then(|index| new_items.get(index))
            .and_then(|item| criterion_name(item))
            .ok_or_else(|| format!("criterion {id:?} does not identify a unique Story item."))?;
        names.insert(id.to_string(), name.to_string());
    }
    Ok(names)
}

fn convert_step(
    step: &mut ExactJson,
    compiled: &ExactJson,
    names: &BTreeMap<String, String>,
) -> Result<(), String> {
    let step = step.as_object_mut().ok_or("step must be an object.")?;
    let mut checks = ExactObj::new();
    for check in compiled
        .get("checks")
        .and_then(ExactJson::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default()
    {
        let mut check = check
            .as_object()
            .cloned()
            .ok_or("check must be an object.")?;
        let name = take_name(&mut check, names)?;
        let value = compact_check(check);
        match checks.get_mut(&name) {
            Some(ExactJson::Array(group)) => group.push(value),
            _ => {
                checks.insert(name, ExactJson::Array(vec![value]));
            }
        }
    }
    step.remove("checks");
    if checks.keys().next().is_some() {
        step.insert("checks".into(), ExactJson::Object(checks));
    }
    if let Some(overrides) = compiled
        .get("simulation_overrides")
        .and_then(ExactJson::as_array)
    {
        let mut named = Vec::with_capacity(overrides.len());
        for binding in overrides {
            let mut binding = binding
                .as_object()
                .cloned()
                .ok_or("override must be an object.")?;
            let name = take_name(&mut binding, names)?;
            binding.insert("criterion_id".into(), ExactJson::Str(name));
            named.push(ExactJson::Object(binding));
        }
        step.insert("simulation_overrides".into(), ExactJson::Array(named));
    }
    Ok(())
}

fn compact_check(mut check: ExactObj) -> ExactJson {
    if check.keys().count() != 4
        || !["target", "path", "op", "value"]
            .iter()
            .all(|key| check.contains_key(key))
    {
        return ExactJson::Object(check);
    }
    let op = check
        .get("op")
        .and_then(ExactJson::as_str)
        .unwrap_or_default();
    let target = check
        .get("target")
        .and_then(ExactJson::as_str)
        .unwrap_or_default();
    if !matches!(target, "result" | "world" | "error") || op != "equals" {
        return ExactJson::Object(check);
    }
    ExactJson::Array(vec![
        check.remove("target").expect("target"),
        check.remove("path").expect("path"),
        ExactJson::Str("=".to_string()),
        check.remove("value").expect("value"),
    ])
}

fn take_name(object: &mut ExactObj, names: &BTreeMap<String, String>) -> Result<String, String> {
    let id = object
        .remove("criterion_id")
        .ok_or("criterion_id is missing.")?;
    id.as_str()
        .and_then(|id| names.get(id))
        .cloned()
        .ok_or_else(|| {
            format!(
                "unresolved criterion {}",
                stringify_scenario_exact_json(&id, None)
            )
        })
}

fn comparable(mut document: ExactJson, names: &BTreeMap<String, String>) -> Option<ExactJson> {
    let fields = document.as_object_mut()?;
    for key in ["criteria", "criteria_scope", "check_exemptions"] {
        fields.remove(key);
    }
    let steps = fields.get_mut("steps")?.as_array_mut()?;
    for step in steps {
        let step = step.as_object_mut()?;
        for key in ["checks", "simulation_overrides"] {
            if let Some(items) = step.get_mut(key).and_then(ExactJson::as_array_mut) {
                for item in items.iter_mut() {
                    let object = item.as_object_mut()?;
                    let name = take_name(object, names).ok()?;
                    object.insert("criterion_id".into(), ExactJson::Str(name));
                }
                if key == "checks" {
                    // Named groups can reorder interleaved checks across criteria.
                    // Stable sorting keeps the order of checks within each criterion.
                    items.sort_by(|left, right| {
                        left.get("criterion_id")
                            .and_then(ExactJson::as_str)
                            .cmp(&right.get("criterion_id").and_then(ExactJson::as_str))
                    });
                }
            }
        }
    }
    Some(document)
}

impl StoryMigration {
    pub fn apply(self, root: &Path) -> Result<usize, MigrationError> {
        let mut count = 0;
        let mut errors = Vec::new();
        let mut write_failed = false;
        for group in self.groups {
            match group.and_then(|edits| apply_group(root, &edits).map(|()| edits.len())) {
                Ok(n) => count += n,
                Err(MigrationError::Invalid(reason)) => errors.push(reason),
                Err(MigrationError::Write(reason)) => {
                    write_failed = true;
                    errors.push(reason);
                }
            }
        }
        if write_failed {
            Err(MigrationError::Write(errors.join("\n")))
        } else if !errors.is_empty() {
            Err(MigrationError::Invalid(errors.join("\n")))
        } else {
            Ok(count)
        }
    }
}

struct Staged {
    path: PathBuf,
    original: NamedTempFile,
    revised: NamedTempFile,
}

fn apply_group(root: &Path, edits: &[Edit]) -> Result<(), MigrationError> {
    let unchanged = |edit: &Edit| {
        matches!(
            read_regular_bytes(root, &edit.path, DEFAULT_MAX_FILE_BYTES, false),
            ReadStatus::Ok(bytes) if bytes == edit.original.as_bytes()
        )
    };
    let write_error =
        |path: &str| MigrationError::Write(format!("Cannot save named criteria in {path}."));
    let mut staged = Vec::new();
    for edit in edits {
        if !unchanged(edit) {
            return Err(write_error(&edit.path));
        }
        let path = root.join(&edit.path);
        let parent = path.parent().ok_or_else(|| write_error(&edit.path))?;
        let permissions = fs::metadata(&path)
            .map_err(|_| write_error(&edit.path))?
            .permissions();
        let stage = |text: &str| -> std::io::Result<NamedTempFile> {
            let mut file = NamedTempFile::new_in(parent)?;
            file.as_file().set_permissions(permissions.clone())?;
            file.write_all(text.as_bytes())?;
            file.as_file().sync_all()?;
            Ok(file)
        };
        staged.push(Staged {
            original: stage(&edit.original).map_err(|_| write_error(&edit.path))?,
            revised: stage(&edit.updated).map_err(|_| write_error(&edit.path))?,
            path,
        });
    }
    let mut backups: Vec<(PathBuf, NamedTempFile, &Edit)> = Vec::new();
    for (edit, staged) in edits.iter().zip(staged) {
        if !unchanged(edit) || staged.revised.persist(&staged.path).is_err() {
            let mut lost = Vec::new();
            for (path, backup, previous) in backups.into_iter().rev() {
                if !matches!(read_regular_bytes(root, &previous.path, DEFAULT_MAX_FILE_BYTES, false),
                    ReadStatus::Ok(bytes) if bytes == previous.updated.as_bytes())
                    || backup.persist(path).is_err()
                {
                    lost.push(previous.path.as_str());
                }
            }
            if !lost.is_empty() {
                return Err(MigrationError::Write(format!(
                    "Cannot save named criteria in {}. Could not restore {}.",
                    edit.path,
                    lost.join(", ")
                )));
            }
            return Err(write_error(&edit.path));
        }
        backups.push((staged.path, staged.original, edit));
    }
    Ok(())
}

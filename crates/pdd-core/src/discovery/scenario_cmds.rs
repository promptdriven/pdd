// Prompt: prompts/cli/test-selection.prompt.md

use crate::discovery::{discover_project, select_tests, DiscoveredProject, MatchedTest};
use crate::ownership::normalize_candidate_rel;
use crate::scenario::criteria::{
    classify_explicit_criteria_binding, CriteriaBindingClassification,
};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use serde_json::Value;
use std::collections::HashSet;
use std::fs;
use std::path::Path;

const STORY_STEP_LIMIT: usize = 15;
const STORY_LINE_LIMIT: usize = 1000;

pub fn normalize_selection_words(
    raw_words: &[String],
    cwd: &Path,
    root: &Path,
    found: &DiscoveredProject,
) -> Vec<String> {
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    raw_words
        .iter()
        .map(|word| {
            if word.is_empty() {
                return word.clone();
            }
            let abs = real_cwd.join(word);
            let rel_opt = normalize_candidate_rel(&real_root, &abs);
            let is_dir = rel_opt.is_some() && abs.is_dir();
            if let Some(rel) = rel_opt {
                if word.contains('/') || found.visible_set().contains(&rel) || is_dir {
                    return if rel.is_empty() { ".".to_string() } else { rel };
                }
            }
            word.clone()
        })
        .collect()
}

fn raw_short_story_complexity_warning(test: &MatchedTest) -> Option<String> {
    let doc = test.doc()?.as_object()?;
    let steps = doc
        .get("steps")
        .and_then(Value::as_array)
        .map(Vec::len)
        .unwrap_or(0);
    let lines = test.raw_line_count();
    let mut reasons = Vec::new();
    if steps > STORY_STEP_LIMIT {
        reasons.push(format!(
            "{steps} scenario steps (limit: {STORY_STEP_LIMIT})"
        ));
    }
    if lines > STORY_LINE_LIMIT {
        reasons.push(format!("{lines} lines (limit: {STORY_LINE_LIMIT})"));
    }
    if reasons.is_empty() {
        return None;
    }
    let story_label = test
        .story_path()
        .or_else(|| {
            doc.get("story_path")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
        })
        .unwrap_or(test.path());
    Some(format!(
        "Warning: oversized Story: {story_label} ({}) has {}. Split into companion scenario files (<slug>.<variant>.json) that stay in the Story union rather than dropping Prompt-Space assertions or negative probes to Code Space; move only low-level wire-protocol or stress loops to native tests (see the pdd skill references stories.md and verification.md, or run pdd help prompting).",
        test.path(),
        reasons.join(" and ")
    ))
}

fn format_local_criteria_warning(
    test_path: &str,
    story_path: &str,
    classification: &CriteriaBindingClassification,
) -> Option<String> {
    match classification {
        CriteriaBindingClassification::StaleContentId { criterion_id, .. } => {
            let id_json = serde_json::to_string(criterion_id)
                .unwrap_or_else(|_| format!("\"{criterion_id}\""));
            Some(format!(
                "{test_path}: story-criterion-mismatch: criterion {id_json} has a stale content-bound ID after {story_path} changed. Review {story_path} and update {test_path} before rebinding."
            ))
        }
        CriteriaBindingClassification::TextMismatch { difference, .. } => Some(format!(
            "{test_path}: story-criterion-mismatch: {difference}"
        )),
        CriteriaBindingClassification::DuplicateCriterion { criterion_id } => {
            let id_json = serde_json::to_string(criterion_id)
                .unwrap_or_else(|_| format!("\"{criterion_id}\""));
            Some(format!(
                "{test_path}: story-criterion-mismatch: duplicate criterion {id_json} in {test_path}."
            ))
        }
        _ => None,
    }
}

pub fn lint_short_scenario_files(
    root: &Path,
    cwd: Option<&Path>,
    words: &[String],
    check_criteria_bindings: bool,
    include_raw_complexity: bool,
) -> Vec<String> {
    let Ok(found) = discover_project(root, words.is_empty()) else {
        return Vec::new();
    };
    let scoped_tests: Vec<MatchedTest> = if !words.is_empty() {
        let normalized = normalize_selection_words(words, cwd.unwrap_or(root), root, &found);
        if normalized
            .iter()
            .all(|w| w.ends_with(".prompt.md") && found.visible_set().contains(w))
        {
            Vec::new()
        } else {
            select_tests(&found, &normalized).selected().to_vec()
        }
    } else {
        found.tests().to_vec()
    };

    let mut warnings = Vec::new();
    for test in &scoped_tests {
        if test.short_refusal().is_some() {
            if let Some(err) = test.error().filter(|s| !s.is_empty()) {
                warnings.push(err.to_string());
            }
        }
        if include_raw_complexity && test.short_refusal().is_none() && test.raw_had_non_v1_schema()
        {
            if let Some(cw) = raw_short_story_complexity_warning(test) {
                warnings.push(cw);
            }
        }
        for w in test.short_warnings() {
            if !w.message().is_empty() {
                warnings.push(w.message().to_string());
            }
        }
    }

    if !check_criteria_bindings {
        return warnings;
    }

    let Ok(real_root) = fs::canonicalize(root) else {
        return warnings;
    };
    let mut seen = HashSet::new();
    for test in &scoped_tests {
        if test.short_refusal().is_some() {
            continue;
        }
        let file_list: Vec<&str> = if test.files().is_empty() {
            vec![test.path()]
        } else {
            test.files().iter().map(String::as_str).collect()
        };
        for test_path in file_list {
            if test_path.is_empty() || !seen.insert(test_path.to_string()) {
                continue;
            }
            let raw_text =
                match read_regular_bytes(&real_root, test_path, DEFAULT_MAX_FILE_BYTES, false) {
                    ReadStatus::Ok(bytes) => String::from_utf8_lossy(&bytes).into_owned(),
                    _ => continue,
                };
            let Ok(parsed) = serde_json::from_str::<Value>(&raw_text) else {
                continue;
            };
            let effective_story_path = parsed
                .as_object()
                .and_then(|o| o.get("story_path"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .or_else(|| test.story_path());
            let Some(sp) = effective_story_path else {
                continue;
            };
            let story_source =
                match read_regular_bytes(&real_root, sp, DEFAULT_MAX_FILE_BYTES, false) {
                    ReadStatus::Ok(bytes) => String::from_utf8_lossy(&bytes).into_owned(),
                    _ => continue,
                };
            let classification =
                classify_explicit_criteria_binding(&parsed, Some(sp), Some(&story_source), true);
            if let Some(msg) = format_local_criteria_warning(test_path, sp, &classification) {
                warnings.push(msg);
            }
        }
    }
    warnings
}

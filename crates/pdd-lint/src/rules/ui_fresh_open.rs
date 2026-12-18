// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Advisory check (`ui-missing-fresh-open`) ensuring root/entry UI screen prompts have at least
//! one Story test step exercising a fresh empty open (`render` with empty state).

use crate::rules::scope::is_fixture_dir;
use crate::rules::RawFinding;
use crate::story::is_candidate_scenario_json;
use pdd_core::discovery::markdown_refs::appearance_references;
use pdd_core::markdown::find_section_lines;
use pdd_core::prompt_meta::{extract_dependency_links, is_native_only_prompt};
use pdd_infra::path::normalize_posix_path;
use pdd_infra::redact::format_teaching_detail;
use pdd_infra::test_paths::is_pdd_scenario_document;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub const UI_MISSING_FRESH_OPEN: &str = "ui-missing-fresh-open";

fn is_excluded_ui_path(path: &str) -> bool {
    is_fixture_dir(path) || path.split('/').any(|part| part == ".pdd")
}

fn references_ui_svg_under_appearance(text: &str) -> bool {
    let Some(block) = find_section_lines(text, "Appearance", true) else {
        return false;
    };
    let mut section_lines = Vec::new();
    for line in block.lines() {
        let trimmed = line.text().trim_start();
        let lower = trimmed.to_ascii_lowercase();
        if lower.starts_with("<details") || lower.starts_with("</details") {
            break;
        }
        section_lines.push(line.text());
    }
    if section_lines.is_empty() {
        return false;
    }
    let mut section_text = section_lines.join("\n");
    if !section_text.to_ascii_lowercase().contains(".ui.svg") && section_text.contains('[') {
        for line in text.lines() {
            let trimmed = line.trim_start();
            if trimmed.starts_with('[') && trimmed.contains("]:") {
                section_text.push('\n');
                section_text.push_str(line);
            }
        }
    }
    appearance_references(&section_text)
        .into_keys()
        .any(|path| path.to_ascii_lowercase().ends_with(".ui.svg"))
}

pub fn is_ui_screen_prompt(text: &str) -> bool {
    if is_native_only_prompt(text) {
        return false;
    }
    find_section_lines(text, "Controls", true).is_some() || references_ui_svg_under_appearance(text)
}

fn normalize_entry_path(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let norm = normalize_posix_path(trimmed);
    let clean = norm.strip_prefix("./").unwrap_or(&norm);
    if clean.is_empty() || !clean.ends_with(".prompt.md") {
        return None;
    }
    Some(clean.to_string())
}

fn top_level_entry_path(doc: &Value) -> Option<String> {
    if let Some(ep) = doc.get("entry_path").and_then(Value::as_str) {
        return normalize_entry_path(ep);
    }
    if let Some(eps) = doc.get("entry_paths") {
        if let Some(s) = eps.as_str() {
            return normalize_entry_path(s);
        }
        if let Some(arr) = eps.as_array() {
            if arr.len() == 1 {
                if let Some(s) = arr[0].as_str() {
                    return normalize_entry_path(s);
                }
            }
        }
    }
    None
}

fn is_fresh_open_render_step(step: &Value) -> bool {
    let op = step
        .get("op")
        .or_else(|| step.get("operation"))
        .and_then(Value::as_str)
        .map(str::trim);
    if op != Some("render") {
        return false;
    }
    match step.get("input") {
        None | Some(Value::Null) => true,
        Some(Value::Object(map)) => match map.get("state") {
            None | Some(Value::Null) => true,
            Some(Value::Object(state)) => state.is_empty(),
            Some(_) => false,
        },
        Some(_) => false,
    }
}

pub fn collect_ui_fresh_open_findings<FP, FS>(
    all_repo_files: &[String],
    report_prompts: &HashSet<String>,
    mut read_prompt: FP,
    mut read_scenario: FS,
) -> Vec<RawFinding>
where
    FP: FnMut(&str) -> Option<String>,
    FS: FnMut(&str) -> Option<String>,
{
    let mut ui_screens: BTreeMap<String, String> = BTreeMap::new();
    for path in all_repo_files {
        if !path.ends_with(".prompt.md") || is_excluded_ui_path(path) {
            continue;
        }
        let Some(text) = read_prompt(path) else {
            continue;
        };
        if is_ui_screen_prompt(&text) {
            ui_screens.insert(path.clone(), text);
        }
    }
    if ui_screens.is_empty() {
        return Vec::new();
    }

    let mut child_ui_screens: HashSet<String> = HashSet::new();
    for (parent_path, parent_text) in &ui_screens {
        for link in extract_dependency_links(parent_text, parent_path) {
            if !link.is_canonical() {
                continue;
            }
            let target = link.target().trim_end_matches('/');
            if target != parent_path.as_str() && ui_screens.contains_key(target) {
                child_ui_screens.insert(target.to_string());
            }
        }
    }

    let root_ui_screens: BTreeSet<String> = ui_screens
        .keys()
        .filter(|path| !child_ui_screens.contains(path.as_str()))
        .cloned()
        .collect();
    let scoped_roots: Vec<&String> = root_ui_screens
        .iter()
        .filter(|path| report_prompts.contains(path.as_str()))
        .collect();
    if scoped_roots.is_empty() {
        return Vec::new();
    }

    let mut targeting_tests: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut has_fresh_open: HashSet<String> = HashSet::new();
    for path in all_repo_files {
        if is_excluded_ui_path(path) || !is_candidate_scenario_json(path) {
            continue;
        }
        let Some(raw) = read_scenario(path) else {
            continue;
        };
        let Ok(doc) = serde_json::from_str::<Value>(&raw) else {
            continue;
        };
        if !is_pdd_scenario_document(&doc) {
            continue;
        }
        let top_entry = top_level_entry_path(&doc);
        if let Some(ref top) = top_entry {
            if root_ui_screens.contains(top) {
                targeting_tests
                    .entry(top.clone())
                    .or_default()
                    .insert(path.clone());
            }
        }
        if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
            for step in steps {
                let step_entry = step
                    .get("entry_path")
                    .and_then(Value::as_str)
                    .and_then(normalize_entry_path)
                    .or_else(|| top_entry.clone());
                let Some(target) = step_entry else {
                    continue;
                };
                if !root_ui_screens.contains(&target) {
                    continue;
                }
                targeting_tests
                    .entry(target.clone())
                    .or_default()
                    .insert(path.clone());
                if is_fresh_open_render_step(step) {
                    has_fresh_open.insert(target);
                }
            }
        }
    }

    let mut findings = Vec::new();
    for root_prompt in scoped_roots {
        let Some(tests) = targeting_tests.get(root_prompt) else {
            continue;
        };
        if tests.is_empty() || has_fresh_open.contains(root_prompt) {
            continue;
        }
        let test_count = tests.len();
        let test_word = if test_count == 1 { "test" } else { "tests" };
        findings.push(RawFinding::new(
            root_prompt,
            1,
            6,
            UI_MISSING_FRESH_OPEN,
            "ui screen",
            "warn",
            format_teaching_detail(
                &format!(
                    "Root UI screen \"{root_prompt}\" is tested only with pre-seeded state ({test_count} Story {test_word}); no step checks a fresh open (render with empty state)"
                ),
                &format!(
                    "Add a fresh-open render step (op: \"render\", input: {{\"state\": {{}}}}) asserting an actionable opening control in a Story test targeting {root_prompt} so dead-end opening screens are caught"
                ),
                "pdd lint",
            ),
            None,
        ));
    }
    findings
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn ui_screen_detection_matches_controls_and_appearance_svg_only() {
        assert!(is_ui_screen_prompt(
            "# Home\n\n## Appearance\n\n![Home](views/home.ui.svg)\n"
        ));
        assert!(is_ui_screen_prompt(
            "# Home\n\nMentions `views/home.ui.svg` early.\n\n## Appearance\n\n![Home](views/home.ui.svg)\n"
        ));
        assert!(is_ui_screen_prompt(
            "# Home\n\n## Appearance\n\n![Home][m]\n\n[m]: views/home.ui.svg\n"
        ));
        assert!(is_ui_screen_prompt(
            "# Home\n\n<details>\n<summary>Inputs</summary>\n\n## Controls\n\n| Control | Tag#id |\n|---|---|\n| Start | `button#start` |\n\n</details>\n"
        ));
        assert!(!is_ui_screen_prompt(
            "# Backend\n\nMentions views/home.ui.svg in prose.\n\n## Interface\n\n| Operation | Takes |\n|---|---|\n| `run` | `{}` |\n"
        ));
        assert!(!is_ui_screen_prompt(
            "---\nkind: native-only\nreason: Browser shell.\n---\n# Shell\n\n## Controls\n\n| Control | Tag#id |\n|---|---|\n| Start | `button#start` |\n"
        ));
        assert!(!is_ui_screen_prompt(
            "# Docs\n\n```markdown\n## Controls\n```\n"
        ));
    }

    #[test]
    fn fresh_open_render_step_accepts_empty_forms_and_rejects_seeded() {
        for ok_step in [
            json!({"id": "s1", "op": "render"}),
            json!({"id": "s1", "op": "render", "input": null}),
            json!({"id": "s1", "op": "render", "input": {}}),
            json!({"id": "s1", "op": "render", "input": {"state": {}}}),
            json!({"id": "s1", "op": "render", "input": {"state": null}}),
            json!({"id": "s1", "op": "render", "input": {"viewport": "mobile"}}),
            json!({"step_id": "s1", "operation": "render", "input": {"state": {}}}),
        ] {
            assert!(
                is_fresh_open_render_step(&ok_step),
                "expected fresh open for {ok_step}"
            );
        }
        for bad_step in [
            json!({"id": "s1", "op": "render", "input": {"state": {"session_id": "sess-1"}}}),
            json!({"id": "s1", "op": "render", "input": {"state": {"$step": "prev#/state"}}}),
            json!({"id": "s1", "op": "handle_event", "input": {"state": {}}}),
            json!({"id": "s1", "op": "main", "input": {}}),
        ] {
            assert!(
                !is_fresh_open_render_step(&bad_step),
                "expected non-fresh-open for {bad_step}"
            );
        }
    }
}

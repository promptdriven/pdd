// Prompt: prompts/cli/test-selection.prompt.md

use crate::discovery::{discover_project, select_tests, DiscoveredProject, MatchedTest};
use crate::ownership::normalize_candidate_rel;
use crate::scenario::criteria::{
    bind_scenario_criteria_text, classify_explicit_criteria_binding, BoundIdPair,
    CriteriaBindingClassification,
};
use crate::scenario::{compile_scenario_text, extract_story_criteria, numbered_story_criteria};
use pdd_infra::fs_safe::{
    open_options_nofollow, read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES,
};
use pdd_infra::git::git_root;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use serde_json::Value;
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

const STORY_STEP_LIMIT: usize = 15;
const STORY_LINE_LIMIT: usize = 1000;

fn write_atomic(path: &Path, content: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .ok_or_else(|| format!("missing parent directory for {}", path.display()))?;
    fs::create_dir_all(parent).map_err(|e| format!("create_dir_all {}: {e}", parent.display()))?;
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("pdd-tmp");
    let tmp = parent.join(format!(".{name}.pdd-tmp-{}", std::process::id()));
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    open_options_nofollow(&mut opts);
    let mut file = opts
        .open(&tmp)
        .map_err(|e| format!("open temp {}: {e}", tmp.display()))?;
    std::io::Write::write_all(&mut file, content)
        .map_err(|e| format!("write temp {}: {e}", tmp.display()))?;
    drop(file);
    fs::rename(&tmp, path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("rename {} -> {}: {e}", tmp.display(), path.display())
    })
}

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
        "Warning: oversized Story: {story_label} ({}) has {}. Keep prompt scenarios focused on policy and authority boundaries and move multi-step state-machine or wire-protocol sequences to native tests (see the pdd skill references stories.md and verification.md, or run pdd help prompting).",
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

fn resolve_writable_repo_file(real_root: &Path, rel_path: &str) -> Result<PathBuf, String> {
    if rel_path.is_empty() || rel_path.starts_with('/') || rel_path.contains('\0') {
        return Err("Test file path must be a safe repository-relative path.".to_string());
    }
    let parts: Vec<&str> = rel_path
        .split(['/', '\\'])
        .filter(|p| !p.is_empty())
        .collect();
    if parts.is_empty() || parts.iter().any(|&p| p == "." || p == "..") {
        return Err("Test file resolves outside repository root.".to_string());
    }
    let mut cur = real_root.to_path_buf();
    for part in parts {
        cur.push(part);
        let meta = fs::symlink_metadata(&cur).map_err(|e| e.to_string())?;
        if meta.file_type().is_symlink() {
            return Err("Symlink test file cannot be overwritten in place.".to_string());
        }
    }
    let final_meta = fs::symlink_metadata(&cur).map_err(|e| e.to_string())?;
    if !final_meta.file_type().is_file() {
        return Err("Test file is not a regular file.".to_string());
    }
    let resolved = fs::canonicalize(&cur).map_err(|e| e.to_string())?;
    if resolved != cur || !resolved.starts_with(real_root) {
        return Err("Test file resolves outside repository root.".to_string());
    }
    Ok(resolved)
}

#[derive(Debug, Serialize)]
struct ScenarioErrorRow {
    path: String,
    story_path: Option<String>,
    code: String,
    section: String,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    hint: Option<String>,
}

struct EmittedItem {
    path: String,
    full_path: Option<PathBuf>,
    story_path: Option<String>,
    changed: bool,
    written: bool,
    text: String,
    scenario: Value,
    warnings: Vec<String>,
}

pub fn run_emit_v1(cwd: &Path, words: &[String], write_mode: bool, json_mode: bool) -> i32 {
    let Some(root) = git_root(cwd) else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let real_root = match fs::canonicalize(&root) {
        Ok(r) => r,
        Err(_) => {
            write_stderr_safe("No Git project root is available.\n");
            return 2;
        }
    };
    let found = match discover_project(&root, words.is_empty()) {
        Ok(f) => f,
        Err(err) => {
            write_stderr_safe(&format!("{}\n", err.message()));
            return err.exit_code();
        }
    };
    let normalized_words = normalize_selection_words(words, cwd, &root, &found);
    let selection = select_tests(&found, &normalized_words);
    if !selection.unknown().is_empty()
        || !selection.untested().is_empty()
        || selection.selected().is_empty()
    {
        let mut missing = Vec::new();
        missing.extend_from_slice(selection.unknown());
        missing.extend_from_slice(selection.untested());
        if !missing.is_empty() {
            write_stderr_safe(&format!(
                "No selected Story tests: {}\n",
                missing.join(", ")
            ));
        } else {
            write_stderr_safe("No selected Story tests.\n");
        }
        return 2;
    }

    let mut errors: Vec<ScenarioErrorRow> = Vec::new();
    let mut emitted: Vec<EmittedItem> = Vec::new();
    let mut seen_paths = HashSet::new();

    for test in selection.selected() {
        if let Some(err) = test.error() {
            let (code, section) = match test.short_refusal() {
                Some(sr) => (sr.code().to_string(), sr.section().to_string()),
                None => ("invalid-scenario".to_string(), "document".to_string()),
            };
            errors.push(ScenarioErrorRow {
                path: test.path().to_string(),
                story_path: test.story_path().map(String::from),
                code,
                section,
                message: err.to_string(),
                hint: None,
            });
            continue;
        }
        let file_list: Vec<&str> = if test.files().is_empty() {
            vec![test.path()]
        } else {
            test.files().iter().map(String::as_str).collect()
        };
        for test_path in file_list {
            if test_path.is_empty() || !seen_paths.insert(test_path.to_string()) {
                continue;
            }
            if !found.workspace().allows(test_path) {
                errors.push(ScenarioErrorRow {
                    path: test_path.to_string(),
                    story_path: test.story_path().map(String::from),
                    code: "workspace-excluded".to_string(),
                    section: "document".to_string(),
                    message: format!("{test_path}: excluded by workspace policy."),
                    hint: None,
                });
                continue;
            }
            let full_test_path = if write_mode {
                match resolve_writable_repo_file(&real_root, test_path) {
                    Ok(p) => Some(p),
                    Err(msg) => {
                        errors.push(ScenarioErrorRow {
                            path: test_path.to_string(),
                            story_path: test.story_path().map(String::from),
                            code: "unreadable-scenario".to_string(),
                            section: "document".to_string(),
                            message: format!("{test_path}: {msg}"),
                            hint: None,
                        });
                        continue;
                    }
                }
            } else {
                None
            };
            let raw_text =
                match read_regular_bytes(&real_root, test_path, DEFAULT_MAX_FILE_BYTES, false) {
                    ReadStatus::Ok(b) => match String::from_utf8(b) {
                        Ok(s) => s,
                        Err(e) => {
                            errors.push(ScenarioErrorRow {
                                path: test_path.to_string(),
                                story_path: test.story_path().map(String::from),
                                code: "unreadable-scenario".to_string(),
                                section: "document".to_string(),
                                message: format!("{test_path}: {e}"),
                                hint: None,
                            });
                            continue;
                        }
                    },
                    _ => {
                        errors.push(ScenarioErrorRow {
                            path: test_path.to_string(),
                            story_path: test.story_path().map(String::from),
                            code: "unreadable-scenario".to_string(),
                            section: "document".to_string(),
                            message: format!("{test_path}: cannot read scenario file."),
                            hint: None,
                        });
                        continue;
                    }
                };

            let mut raw_story_path = test.story_path().map(String::from);
            let mut explicit_story_path = None;
            if let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(&raw_text) {
                if let Some(sp) = obj
                    .get("story_path")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    explicit_story_path = Some(sp.to_string());
                    raw_story_path = Some(sp.to_string());
                }
            }
            let mut story_source = if explicit_story_path.as_deref() != test.story_path()
                && explicit_story_path.is_some()
            {
                None
            } else {
                test.story_source().map(String::from)
            };
            if story_source.is_none() {
                if let Some(ref sp) = raw_story_path {
                    if found.visible_set().contains(sp) {
                        if let ReadStatus::Ok(b) =
                            read_regular_bytes(&real_root, sp, DEFAULT_MAX_FILE_BYTES, false)
                        {
                            story_source = String::from_utf8(b).ok();
                        }
                    }
                }
            }

            let compiled = match compile_scenario_text(
                &raw_text,
                test_path,
                raw_story_path.as_deref(),
                story_source.as_deref(),
            ) {
                Ok(c) => c,
                Err(msg) => {
                    errors.push(ScenarioErrorRow {
                        path: test_path.to_string(),
                        story_path: raw_story_path,
                        code: "invalid-json".to_string(),
                        section: "document".to_string(),
                        message: format!("{test_path}: {msg}"),
                        hint: None,
                    });
                    continue;
                }
            };
            if let Some(refusal) = compiled.refusal() {
                errors.push(ScenarioErrorRow {
                    path: test_path.to_string(),
                    story_path: raw_story_path,
                    code: refusal.code().to_string(),
                    section: refusal.section().to_string(),
                    message: format!("{test_path}: {}: {}", refusal.section(), refusal.message()),
                    hint: None,
                });
                continue;
            }

            let mut final_doc = compiled.doc().clone();
            let mut text = compiled.text().to_string();
            let mut changed = compiled.changed();
            let effective_story_path = raw_story_path.or_else(|| {
                final_doc
                    .as_object()
                    .and_then(|o| o.get("story_path"))
                    .and_then(Value::as_str)
                    .map(String::from)
            });
            if story_source.is_none() {
                if let Some(ref sp) = effective_story_path {
                    if found.visible_set().contains(sp) {
                        if let ReadStatus::Ok(b) =
                            read_regular_bytes(&real_root, sp, DEFAULT_MAX_FILE_BYTES, false)
                        {
                            story_source = String::from_utf8(b).ok();
                        }
                    }
                }
            }
            if write_mode {
                if let Some(ref sp) = effective_story_path {
                    let Some(ref src) = story_source else {
                        errors.push(ScenarioErrorRow {
                            path: test_path.to_string(),
                            story_path: Some(sp.clone()),
                            code: "story-missing".to_string(),
                            section: "story_path".to_string(),
                            message: format!(
                                "{test_path}: story_path: {sp} is not a Git-visible file."
                            ),
                            hint: None,
                        });
                        continue;
                    };
                    if !numbered_story_criteria(Some(src), true).is_empty() {
                        let bound =
                            bind_scenario_criteria_text(&text, test_path, Some(sp), Some(src));
                        if let Some(refusal) = bound.refusal() {
                            errors.push(ScenarioErrorRow {
                                path: test_path.to_string(),
                                story_path: Some(sp.clone()),
                                code: refusal.code().to_string(),
                                section: refusal.section().to_string(),
                                message: format!(
                                    "{test_path}: {}: {}",
                                    refusal.section(),
                                    refusal.message()
                                ),
                                hint: None,
                            });
                            continue;
                        }
                        if bound.changed() {
                            text = bound.text().to_string();
                            if let Ok(v) = serde_json::from_str::<Value>(&text) {
                                final_doc = v;
                            }
                            changed = true;
                        }
                    } else if extract_story_criteria(Some(src)).is_empty() {
                        errors.push(ScenarioErrorRow {
                            path: test_path.to_string(),
                            story_path: Some(sp.clone()),
                            code: "story-criteria-missing".to_string(),
                            section: "story_path".to_string(),
                            message: format!(
                                "{test_path}: story_path: {sp} has no numbered \"## Acceptance criteria\" list."
                            ),
                            hint: None,
                        });
                        continue;
                    }
                }
            }

            let written = write_mode && changed && text != raw_text;
            emitted.push(EmittedItem {
                path: test_path.to_string(),
                full_path: full_test_path,
                story_path: effective_story_path,
                changed,
                written,
                text,
                scenario: final_doc,
                warnings: compiled
                    .warnings()
                    .iter()
                    .map(|w| w.message().to_string())
                    .collect(),
            });
        }
    }

    if !errors.is_empty() {
        if json_mode {
            let payload = if write_mode {
                serde_json::json!({ "ok": false, "exit_code": 4, "errors": errors })
            } else {
                serde_json::json!({ "ok": false, "errors": errors })
            };
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            ));
        } else {
            for err in &errors {
                write_stderr_safe(&format!("{}\n", err.message));
            }
        }
        return 4;
    }

    let all_warnings: Vec<String> = emitted
        .iter()
        .flat_map(|item| item.warnings.iter().cloned())
        .collect();

    if write_mode {
        for item in &emitted {
            if item.written {
                if let Some(ref fp) = item.full_path {
                    if let Err(err) = write_atomic(fp, item.text.as_bytes()) {
                        write_stderr_safe(&format!("{}: {err}\n", item.path));
                        return 4;
                    }
                }
            }
        }
        if json_mode {
            let updated: Vec<&str> = emitted
                .iter()
                .filter(|i| i.written)
                .map(|i| i.path.as_str())
                .collect();
            let unchanged: Vec<&str> = emitted
                .iter()
                .filter(|i| !i.written)
                .map(|i| i.path.as_str())
                .collect();
            let files: Vec<Value> = emitted
                .iter()
                .map(|i| {
                    serde_json::json!({
                        "path": i.path,
                        "story_path": i.story_path,
                        "changed": i.changed,
                        "written": i.written,
                        "warnings": i.warnings,
                    })
                })
                .collect();
            let payload = serde_json::json!({
                "ok": true,
                "exit_code": 0,
                "wrote": true,
                "updated": updated,
                "unchanged": unchanged,
                "warnings": all_warnings,
                "files": files,
            });
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            ));
            return 0;
        }
        for msg in &all_warnings {
            write_stderr_safe(&format!("{msg}\n"));
        }
        for item in &emitted {
            if item.written {
                let _ = write_stdout_epipe_safe(&format!(
                    "Wrote {} (prompt-runtime.program-scenario.v1).\n",
                    item.path
                ));
            } else {
                let _ = write_stdout_epipe_safe(&format!(
                    "{}: already canonical prompt-runtime.program-scenario.v1.\n",
                    item.path
                ));
            }
        }
        return 0;
    }

    if json_mode {
        let scenarios: Vec<Value> = emitted
            .iter()
            .map(|i| {
                serde_json::json!({
                    "path": i.path,
                    "story_path": i.story_path,
                    "changed": i.changed,
                    "warnings": i.warnings,
                    "scenario": i.scenario,
                })
            })
            .collect();
        let payload = serde_json::json!({
            "ok": true,
            "warnings": all_warnings,
            "scenarios": scenarios,
        });
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        ));
        return 0;
    }

    for msg in &all_warnings {
        write_stderr_safe(&format!("{msg}\n"));
    }
    if emitted.len() == 1 {
        let _ = write_stdout_epipe_safe(&emitted[0].text);
    } else {
        let docs: Vec<&Value> = emitted.iter().map(|i| &i.scenario).collect();
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&docs).unwrap_or_default()
        ));
    }
    0
}

struct PlannedBind {
    path: String,
    full_path: PathBuf,
    story_path: Option<String>,
    changed: bool,
    next_text: String,
    bound_ids: Vec<BoundIdPair>,
}

pub fn run_bind_criteria(cwd: &Path, words: &[String], json_mode: bool) -> i32 {
    let Some(root) = git_root(cwd) else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let Ok(real_root) = fs::canonicalize(&root) else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let found = match discover_project(&root, words.is_empty()) {
        Ok(f) => f,
        Err(err) => {
            write_stderr_safe(&format!("{}\n", err.message()));
            return err.exit_code();
        }
    };
    let normalized_words = normalize_selection_words(words, cwd, &root, &found);
    let selection = select_tests(&found, &normalized_words);
    if !selection.unknown().is_empty()
        || !selection.untested().is_empty()
        || selection.selected().is_empty()
    {
        let mut missing = Vec::new();
        missing.extend_from_slice(selection.unknown());
        missing.extend_from_slice(selection.untested());
        if !missing.is_empty() {
            write_stderr_safe(&format!(
                "No selected Story tests: {}\n",
                missing.join(", ")
            ));
        } else {
            write_stderr_safe("No selected Story tests.\n");
        }
        return 2;
    }

    let mut errors: Vec<ScenarioErrorRow> = Vec::new();
    let mut planned: Vec<PlannedBind> = Vec::new();
    let mut seen_paths = HashSet::new();

    for test in selection.selected() {
        let file_list: Vec<&str> = if test.files().is_empty() {
            vec![test.path()]
        } else {
            test.files().iter().map(String::as_str).collect()
        };
        for test_path in file_list {
            if !seen_paths.insert(test_path.to_string()) {
                continue;
            }
            if !found.workspace().allows(test_path) {
                errors.push(ScenarioErrorRow {
                    path: test_path.to_string(),
                    story_path: test.story_path().map(String::from),
                    code: "workspace-excluded".to_string(),
                    section: "document".to_string(),
                    message: format!("{test_path}: excluded by workspace policy."),
                    hint: None,
                });
                continue;
            }
            let full_test_path = match resolve_writable_repo_file(&real_root, test_path) {
                Ok(p) => p,
                Err(msg) => {
                    errors.push(ScenarioErrorRow {
                        path: test_path.to_string(),
                        story_path: test.story_path().map(String::from),
                        code: "unreadable-scenario".to_string(),
                        section: "document".to_string(),
                        message: format!("{test_path}: {msg}"),
                        hint: None,
                    });
                    continue;
                }
            };
            let raw_text = match fs::read_to_string(&full_test_path) {
                Ok(t) => t,
                Err(err) => {
                    errors.push(ScenarioErrorRow {
                        path: test_path.to_string(),
                        story_path: test.story_path().map(String::from),
                        code: "unreadable-scenario".to_string(),
                        section: "document".to_string(),
                        message: format!("{test_path}: {err}"),
                        hint: None,
                    });
                    continue;
                }
            };

            let mut target_story_path = test.story_path().map(String::from);
            if let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(&raw_text) {
                if let Some(sp) = obj
                    .get("story_path")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    target_story_path = Some(sp.to_string());
                }
            }
            let story_source =
                target_story_path.as_deref().and_then(|sp| {
                    match read_regular_bytes(&real_root, sp, DEFAULT_MAX_FILE_BYTES, false) {
                        ReadStatus::Ok(b) => String::from_utf8(b).ok(),
                        _ => None,
                    }
                });

            let bound = bind_scenario_criteria_text(
                &raw_text,
                test_path,
                target_story_path.as_deref(),
                story_source.as_deref(),
            );
            if let Some(refusal) = bound.refusal() {
                errors.push(ScenarioErrorRow {
                    path: test_path.to_string(),
                    story_path: target_story_path,
                    code: refusal.code().to_string(),
                    section: refusal.section().to_string(),
                    message: refusal.message().to_string(),
                    hint: Some(refusal.hint().to_string()),
                });
                continue;
            }
            planned.push(PlannedBind {
                path: test_path.to_string(),
                full_path: full_test_path,
                story_path: target_story_path,
                changed: bound.changed(),
                next_text: bound.text().to_string(),
                bound_ids: bound.bound_ids().to_vec(),
            });
        }
    }

    if !errors.is_empty() {
        if json_mode {
            let payload = serde_json::json!({ "ok": false, "exit_code": 4, "refusals": errors });
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            ));
        } else {
            for err in &errors {
                write_stderr_safe(&format!("{}\n", err.message));
                if let Some(ref hint) = err.hint {
                    write_stderr_safe(&format!("{hint}\n"));
                }
            }
        }
        return 4;
    }

    for item in &planned {
        if item.changed {
            if let Err(err) = write_atomic(&item.full_path, item.next_text.as_bytes()) {
                write_stderr_safe(&format!("{}: {err}\n", item.path));
                return 4;
            }
        }
    }

    if json_mode {
        let updated: Vec<&str> = planned
            .iter()
            .filter(|r| r.changed)
            .map(|r| r.path.as_str())
            .collect();
        let unchanged: Vec<&str> = planned
            .iter()
            .filter(|r| !r.changed)
            .map(|r| r.path.as_str())
            .collect();
        let files: Vec<Value> = planned
            .iter()
            .map(|r| {
                serde_json::json!({
                    "path": r.path,
                    "story_path": r.story_path,
                    "changed": r.changed,
                    "bound_ids": r.bound_ids,
                })
            })
            .collect();
        let payload = serde_json::json!({
            "ok": true,
            "exit_code": 0,
            "updated": updated,
            "unchanged": unchanged,
            "files": files,
        });
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        ));
        return 0;
    }

    for item in &planned {
        let sp = item.story_path.as_deref().unwrap_or("");
        if item.changed {
            let n = item.bound_ids.len();
            let plural = if n == 1 { "" } else { "s" };
            let _ = write_stdout_epipe_safe(&format!(
                "Bound {n} criterion ID{plural} in {} ({sp}). Review with git diff.\n",
                item.path
            ));
        } else {
            let _ = write_stdout_epipe_safe(&format!(
                "{}: criteria already bound to {sp}.\n",
                item.path
            ));
        }
    }
    0
}

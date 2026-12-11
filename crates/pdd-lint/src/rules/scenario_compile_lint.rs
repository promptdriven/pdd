// Prompt: prompts/cli/scenario-hygiene.prompt.md

use crate::rules::scope::is_fixture_dir;
use crate::rules::RawFinding;
use crate::story::is_lintable_story_path;
use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::scenario::criteria::{
    classify_explicit_criteria_binding, CriteriaBindingClassification,
};
use pdd_core::scenario::simulation::validate_scenario_simulation_with_context;
use pdd_core::scenario::{
    compile_scenario, criterion_content_id, needs_scenario_compile, numbered_story_criteria,
    validate_scenario_integer_relations, SHORT_SCENARIO_SCHEMA, V1_SCENARIO_SCHEMA,
};
use pdd_infra::path::posix_basename;
use pdd_infra::test_paths::is_candidate_scenario_json_path;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

fn push_entry_seed(seeds: &mut Vec<String>, raw: &str) {
    let trimmed = raw.trim();
    let norm = trimmed.strip_prefix("./").unwrap_or(trimmed);
    if norm.ends_with(".prompt.md") {
        seeds.push(norm.to_string());
    }
}

fn push_adapter_target_seed(seeds: &mut Vec<String>, raw: &str) {
    if raw.ends_with(".prompt.md") && !raw.starts_with("./") {
        seeds.push(raw.to_string());
    }
}

fn collect_scenario_seed_prompts(doc: &Value) -> Vec<String> {
    let mut seeds = Vec::new();
    if let Some(ep) = doc.get("entry_path").and_then(Value::as_str) {
        push_entry_seed(&mut seeds, ep);
    }
    if let Some(eps) = doc.get("entry_paths") {
        if let Some(s) = eps.as_str() {
            push_entry_seed(&mut seeds, s);
        } else if let Some(arr) = eps.as_array() {
            for item in arr {
                if let Some(s) = item.as_str() {
                    push_entry_seed(&mut seeds, s);
                }
            }
        }
    }
    if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
        for step in steps {
            if let Some(ep) = step.get("entry_path").and_then(Value::as_str) {
                push_entry_seed(&mut seeds, ep);
            }
            if let Some(ovs) = step.get("simulation_overrides").and_then(Value::as_array) {
                for ov in ovs {
                    if let Some(target) = ov
                        .get("binding")
                        .and_then(|b| b.get("target"))
                        .and_then(Value::as_str)
                    {
                        push_adapter_target_seed(&mut seeds, target);
                    }
                }
            }
        }
    }
    if let Some(sim) = doc.get("simulation").and_then(Value::as_object) {
        for binding in sim.values() {
            if let Some(target) = binding.get("target").and_then(Value::as_str) {
                push_adapter_target_seed(&mut seeds, target);
            }
        }
    }
    seeds
}

fn collect_declared_dependencies<F>(
    doc: &Value,
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> BTreeSet<String>
where
    F: FnMut(&str) -> Option<String>,
{
    let mut declared = BTreeSet::new();
    let mut visited_prompts = HashSet::new();
    let mut queue = VecDeque::new();
    for seed in collect_scenario_seed_prompts(doc) {
        if visible_set.contains(&seed) && visited_prompts.insert(seed.clone()) {
            queue.push_back(seed);
        }
    }
    while let Some(prompt_path) = queue.pop_front() {
        let Some(text) = read_file(&prompt_path) else {
            continue;
        };
        for dep in markdown_context_paths(&text, &prompt_path, visible_set) {
            declared.insert(dep.clone());
            if dep.ends_with(".prompt.md") && visited_prompts.insert(dep.clone()) {
                queue.push_back(dep);
            }
        }
    }
    declared
}

fn push_simulation_findings<F>(
    doc: &Value,
    rel_path: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let declared_deps = if visible_set.is_empty() {
        None
    } else {
        Some(collect_declared_dependencies(doc, visible_set, read_file))
    };
    for r in validate_scenario_simulation_with_context(
        doc,
        |p| {
            if visible_set.is_empty() || visible_set.contains(p) {
                read_file(p)
            } else {
                None
            }
        },
        extract_prose_operations,
        declared_deps.as_ref(),
    ) {
        let loc = if r.section().is_empty() {
            String::new()
        } else {
            format!("({}) ", r.section())
        };
        let fix = (!r.hint().is_empty()).then(|| r.hint().to_string());
        findings.push(
            RawFinding::new(
                rel_path,
                1,
                10,
                r.code(),
                "scenario",
                "error",
                format!("{loc}{}", r.message()),
                fix,
            )
            .with_rerun("pdd lint"),
        );
    }
}

fn has_explicit_criteria_objects(doc: &Value) -> bool {
    doc.get("criteria")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            !arr.is_empty()
                && arr.iter().any(|item| {
                    item.as_object().is_some_and(|o| {
                        o.get("id").is_some_and(Value::is_string)
                            && o.get("text").is_some_and(Value::is_string)
                    })
                })
        })
}

fn find_unbound_step_check_ids(
    doc: &Value,
    valid_story_ids: &HashSet<String>,
) -> Vec<(String, String)> {
    let mut unbound = Vec::new();
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return unbound;
    };
    for (step_idx, step) in steps.iter().enumerate() {
        let Some(checks) = step.get("checks").and_then(Value::as_array) else {
            continue;
        };
        for (chk_idx, chk) in checks.iter().enumerate() {
            let Some(c_obj) = chk.as_object() else {
                continue;
            };
            for field in ["criterion_id", "criterion"] {
                let Some(val) = c_obj.get(field) else {
                    continue;
                };
                let is_bound = val.as_str().is_some_and(|s| valid_story_ids.contains(s));
                if !is_bound {
                    let display = val
                        .as_str()
                        .map(|s| serde_json::to_string(s).unwrap_or_else(|_| format!("\"{s}\"")))
                        .unwrap_or_else(|| val.to_string());
                    unbound.push((
                        format!("steps[{step_idx}].checks[{chk_idx}].{field}"),
                        display,
                    ));
                }
            }
        }
    }
    unbound
}

fn push_compiled_criteria_binding_findings(
    raw_doc: &Value,
    effective_doc: &Value,
    rel_path: &str,
    explicit_story: Option<&str>,
    paired_story: Option<&str>,
    story_source: Option<&str>,
    findings: &mut Vec<RawFinding>,
) {
    let raw_is_v1 =
        raw_doc.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA);
    let raw_has_explicit_criteria = has_explicit_criteria_objects(raw_doc);
    let raw_needs_compile = needs_scenario_compile(raw_doc);

    // Let runtime preflight report canonical `pdd-no-story` / `pdd-story-mismatch`.
    if raw_is_v1 && explicit_story.is_none() {
        return;
    }
    if let (Some(exp), Some(paired)) = (explicit_story, paired_story) {
        if exp != paired {
            return;
        }
    }
    let story_path = if !raw_needs_compile {
        let Some(sp) = explicit_story else {
            return;
        };
        sp
    } else {
        let Some(sp) = effective_doc
            .get("story_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .or(explicit_story)
            .or(paired_story)
        else {
            return;
        };
        sp
    };
    let Some(story_src) = story_source else {
        return;
    };
    let story_items = numbered_story_criteria(Some(story_src), true);
    if story_items.is_empty() {
        return;
    }
    let valid_story_ids: HashSet<String> = story_items
        .iter()
        .map(|text| criterion_content_id(text, story_path))
        .collect();

    match classify_explicit_criteria_binding(effective_doc, Some(story_path), Some(story_src), true)
    {
        CriteriaBindingClassification::LegacyUnbound {
            story_path: sp,
            legacy_ids,
            ..
        } => {
            let ids = legacy_ids
                .iter()
                .map(|id| serde_json::to_string(id).unwrap_or_else(|_| format!("\"{id}\"")))
                .collect::<Vec<_>>()
                .join(", ");
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    "story-criterion-mismatch",
                    "scenario",
                    "error",
                    format!(
                        "(criteria) Compiled scenario uses unbound legacy criterion ID(s) {ids} instead of content-bound ac-sha256-* IDs for {sp}."
                    ),
                    Some(format!(
                        "Run `pdd test --bind-criteria {rel_path}` to bind content-hashed ac-sha256-* IDs, or rewrite {rel_path} as compact Short JSON (omitting schema_version and criteria)."
                    )),
                )
                .with_rerun("pdd lint"),
            );
            return;
        }
        CriteriaBindingClassification::StaleContentId {
            criterion_id,
            story_path: sp,
            ..
        } => {
            let id_json = serde_json::to_string(&criterion_id)
                .unwrap_or_else(|_| format!("\"{criterion_id}\""));
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    "story-criterion-mismatch",
                    "scenario",
                    "error",
                    format!(
                        "(criteria) Criterion {id_json} has a stale content-bound ID after {sp} changed."
                    ),
                    Some(format!(
                        "Review {sp} and update {rel_path}'s criteria and checks, then run `pdd test --bind-criteria {rel_path}`."
                    )),
                )
                .with_rerun("pdd lint"),
            );
            return;
        }
        CriteriaBindingClassification::TextMismatch { .. }
        | CriteriaBindingClassification::DuplicateCriterion { .. }
        | CriteriaBindingClassification::NoStoryCriteria { .. } => {
            return;
        }
        CriteriaBindingClassification::AlreadyBound { .. }
        | CriteriaBindingClassification::NotExplicit => {}
    }

    let check_doc = if raw_is_v1 && raw_has_explicit_criteria {
        raw_doc
    } else {
        effective_doc
    };
    let unbound = find_unbound_step_check_ids(check_doc, &valid_story_ids);
    if !unbound.is_empty() {
        let preview = unbound
            .iter()
            .take(4)
            .map(|(sec, id)| format!("{sec}={id}"))
            .collect::<Vec<_>>()
            .join(", ");
        let suffix = if unbound.len() > 4 {
            format!(" (+{} more)", unbound.len() - 4)
        } else {
            String::new()
        };
        findings.push(
            RawFinding::new(
                rel_path,
                1,
                10,
                "story-criterion-mismatch",
                "scenario",
                "error",
                format!(
                    "Step check references unbound criterion ID(s) ({preview}{suffix}) that do not match any content-bound ac-sha256-* ID in {story_path}."
                ),
                Some(format!(
                    "Run `pdd test --bind-criteria {rel_path}` to bind content-hashed ac-sha256-* IDs, or rewrite {rel_path} as compact Short JSON."
                )),
            )
            .with_rerun("pdd lint"),
        );
    }
}

pub fn collect_scenario_compile_findings<F>(
    scenario_paths: &[String],
    scoped_files: &[String],
    mut read_file: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    if scenario_paths.is_empty() {
        return Vec::new();
    }
    let visible_set: HashSet<String> = scoped_files.iter().cloned().collect();
    let mut story_by_stem: HashMap<String, String> = HashMap::new();
    for rel in scoped_files {
        if !is_lintable_story_path(rel) {
            continue;
        }
        let base = posix_basename(rel);
        let stem = if base.len() >= 3 && base[base.len() - 3..].eq_ignore_ascii_case(".md") {
            &base[..base.len() - 3]
        } else {
            base
        };
        story_by_stem
            .entry(stem.to_string())
            .or_insert_with(|| rel.clone());
    }

    let unique_paths: BTreeSet<&String> = scenario_paths.iter().collect();
    let mut findings = Vec::new();

    for rel_path in unique_paths {
        if is_fixture_dir(rel_path) || !is_candidate_scenario_json_path(rel_path, true) {
            continue;
        }
        let Some(raw) = read_file(rel_path) else {
            continue;
        };
        if raw.trim().is_empty() {
            continue;
        }
        let Ok(doc) = serde_json::from_str::<Value>(&raw) else {
            // Syntax errors are reported once under unified `invalid-json`.
            continue;
        };
        let Some(obj) = doc.as_object() else {
            continue;
        };
        let base = posix_basename(rel_path);
        let base_stem = base.strip_suffix(".json").unwrap_or(base);
        let primary_stem = base_stem.split('.').next().unwrap_or(base_stem);
        let is_native_cases = base_stem == "cases"
            || base_stem.ends_with("-cases")
            || obj.get("cases").is_some_and(Value::is_array)
            || obj
                .get("schema_version")
                .and_then(Value::as_str)
                .is_some_and(|s| s.starts_with("pdd.native-cases."));
        if is_native_cases {
            continue;
        }

        let parent_tests_prefix: Option<String> = rel_path
            .find("/tests/")
            .or_else(|| rel_path.find("/test/"))
            .map(|idx| format!("{}/", &rel_path[..idx]));
        let sibling_story_owned: Option<String> = parent_tests_prefix.as_ref().and_then(|pfx| {
            [base_stem, primary_stem]
                .into_iter()
                .flat_map(|s| {
                    [
                        format!("{pfx}user_stories/journeys/{s}.md"),
                        format!("{pfx}user_stories/{s}.md"),
                    ]
                })
                .find(|cand| visible_set.contains(cand.as_str()))
        });
        let paired_story = sibling_story_owned.as_deref().or_else(|| {
            story_by_stem
                .get(base_stem)
                .or_else(|| story_by_stem.get(primary_stem))
                .map(String::as_str)
        });
        let is_candidate_short = paired_story.is_some()
            || obj.get("story_path").is_some_and(Value::is_string)
            || obj.get("schema_version").and_then(Value::as_str) == Some(SHORT_SCENARIO_SCHEMA)
            || obj.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA)
            || obj.get("entry_path").is_some_and(Value::is_string)
            || obj.get("entry_paths").is_some_and(|v| {
                v.is_string()
                    || v.as_array().is_some_and(|arr| {
                        arr.iter()
                            .any(|item| item.as_str().is_some_and(|s| !s.is_empty()))
                    })
            })
            || obj
                .get("steps")
                .and_then(Value::as_array)
                .is_some_and(|steps| {
                    steps.iter().any(|s| {
                        s.as_object().is_some_and(|so| {
                            so.get("entry_path").is_some_and(Value::is_string)
                                || so.get("op").is_some_and(Value::is_string)
                                || so.get("operation").is_some_and(Value::is_string)
                                || so.get("call").is_some_and(Value::is_string)
                                || so.get("checks").is_some_and(|c| !c.is_null())
                        })
                    })
                });
        if !is_candidate_short {
            continue;
        }
        let explicit_story = obj
            .get("story_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| s.strip_prefix("./").unwrap_or(s));
        let target_story = explicit_story.or(paired_story);
        let story_source = target_story.and_then(|sp| {
            if visible_set.is_empty() || visible_set.contains(sp) {
                read_file(sp)
            } else {
                None
            }
        });

        let raw_is_full_v1 = obj.get("schema_version").and_then(Value::as_str)
            == Some(V1_SCENARIO_SCHEMA)
            && has_explicit_criteria_objects(&doc);

        if !needs_scenario_compile(&doc) {
            if let Some(r) = validate_scenario_integer_relations(&doc) {
                let loc = if r.section().is_empty() {
                    String::new()
                } else {
                    format!("({}) ", r.section())
                };
                let fix = if !r.hint().is_empty() {
                    r.hint().to_string()
                } else {
                    format!("Fix the integer_relation expression in {rel_path} (use {{\"field\": \"/ptr\"}} with leading \"/\" and string {{\"integer\": \"123\"}})")
                };
                findings.push(
                    RawFinding::new(
                        rel_path,
                        1,
                        10,
                        "compact-scenario-compile",
                        "scenario",
                        "error",
                        format!(
                            "{loc}compact scenario compile failed [{}]: {}",
                            r.code(),
                            r.message()
                        ),
                        Some(fix),
                    )
                    .with_rerun("pdd lint"),
                );
            }
            push_compiled_criteria_binding_findings(
                &doc,
                &doc,
                rel_path,
                explicit_story,
                paired_story,
                story_source.as_deref(),
                &mut findings,
            );
            push_simulation_findings(&doc, rel_path, &visible_set, &mut read_file, &mut findings);
            continue;
        }

        if raw_is_full_v1 {
            push_compiled_criteria_binding_findings(
                &doc,
                &doc,
                rel_path,
                explicit_story,
                paired_story,
                story_source.as_deref(),
                &mut findings,
            );
        }

        let compiled = compile_scenario(&doc, rel_path, paired_story, story_source.as_deref());
        if let Some(r) = compiled.refusal() {
            let loc = if r.section().is_empty() {
                String::new()
            } else {
                format!("({}) ", r.section())
            };
            let is_sim_code = matches!(
                r.code(),
                "invalid-simulation-binding"
                    | "invalid-pointer"
                    | "impossible-result-value-pointer"
                    | "scalar-input"
            );
            let finding_code = if is_sim_code {
                r.code()
            } else {
                "compact-scenario-compile"
            };
            let detail = if is_sim_code {
                format!("{loc}{}", r.message())
            } else {
                format!(
                    "{loc}compact scenario compile failed [{}]: {}",
                    r.code(),
                    r.message()
                )
            };
            let fix = if !r.hint().is_empty() {
                r.hint().to_string()
            } else {
                format!(
                    "Fix the compact scenario structure or operator in {rel_path} (see stories.md in the pdd skill or run `pdd help prompting`)"
                )
            };
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    finding_code,
                    "scenario",
                    "error",
                    detail,
                    Some(fix),
                )
                .with_rerun("pdd lint"),
            );
        } else {
            for w in compiled.warnings() {
                let raw_msg = w.message();
                let msg = raw_msg
                    .strip_prefix("Warning:")
                    .or_else(|| raw_msg.strip_prefix("warning:"))
                    .unwrap_or(raw_msg)
                    .trim();
                if msg.is_empty() {
                    continue;
                }
                let code = if w.code().is_empty() {
                    "compact-scenario-warning"
                } else {
                    w.code()
                };
                findings.push(RawFinding::new(
                    rel_path, 1, 11, code, "scenario", "warn", msg, None,
                ));
            }
            if !raw_is_full_v1 {
                push_compiled_criteria_binding_findings(
                    &doc,
                    compiled.doc(),
                    rel_path,
                    explicit_story,
                    paired_story,
                    story_source.as_deref(),
                    &mut findings,
                );
            }
            push_simulation_findings(
                compiled.doc(),
                rel_path,
                &visible_set,
                &mut read_file,
                &mut findings,
            );
        }
    }

    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_short_json_compiles_with_inferred_story_path() {
        let short_json = r#"{
            "entry_path": "prompts/app.prompt.md",
            "steps": [
                { "id": "s1", "op": "run", "input": {}, "checks": [["AC1", "result", "/ok", "=", true]] }
            ]
        }"#;
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let findings = collect_scenario_compile_findings(
            &["pkg/tests/flow.json".to_string()],
            &[
                "pkg/tests/flow.json".to_string(),
                "pkg/user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "pkg/tests/flow.json" => Some(short_json.to_string()),
                "pkg/user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            findings.is_empty(),
            "nested Short JSON can infer its Story path: {findings:?}"
        );
    }

    #[test]
    fn nested_short_json_with_explicit_story_path_passes() {
        let short_json = r#"{
            "story_path": "pkg/user_stories/flow.md",
            "entry_path": "prompts/app.prompt.md",
            "steps": [
                { "id": "s1", "op": "run", "input": {}, "checks": [["AC1", "result", "/ok", "=", true]] }
            ]
        }"#;
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let findings = collect_scenario_compile_findings(
            &["pkg/tests/flow.json".to_string()],
            &[
                "pkg/tests/flow.json".to_string(),
                "pkg/user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "pkg/tests/flow.json" => Some(short_json.to_string()),
                "pkg/user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            !findings.iter().any(|f| f.code == "pdd-no-story"),
            "unexpected pdd-no-story when story_path is set: {findings:?}"
        );
    }
}

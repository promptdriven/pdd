use crate::rules::scope::is_fixture_dir;
use crate::rules::RawFinding;
use crate::story::is_lintable_story_path;
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::scenario::{
    compile_scenario, needs_scenario_compile, validate_scenario_integer_relations,
    validate_scenario_simulation_with_files, SHORT_SCENARIO_SCHEMA, V1_SCENARIO_SCHEMA,
};
use pdd_infra::path::posix_basename;
use pdd_infra::test_paths::is_candidate_scenario_json_path;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};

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
    let scoped_set: HashSet<&str> = scoped_files.iter().map(String::as_str).collect();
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
                .find(|cand| scoped_set.contains(cand.as_str()))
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
            for r in validate_scenario_simulation_with_files(
                &doc,
                |p| {
                    if scoped_set.is_empty() || scoped_set.contains(p) {
                        read_file(p)
                    } else {
                        None
                    }
                },
                extract_prose_operations,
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
            if scoped_set.is_empty() || scoped_set.contains(sp) {
                read_file(sp)
            } else {
                None
            }
        });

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
            for r in validate_scenario_simulation_with_files(
                compiled.doc(),
                |p| {
                    if scoped_set.is_empty() || scoped_set.contains(p) {
                        read_file(p)
                    } else {
                        None
                    }
                },
                extract_prose_operations,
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

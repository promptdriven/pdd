// Prompt: prompts/cli/scenario-compile.prompt.md

use crate::scenario::checks::{is_numeric_or_labeled_id_exact, ScenarioRefusal};
use crate::scenario::exact_json::{
    parse_scenario_exact_json as parse_exact_json,
    stringify_scenario_exact_json as stringify_exact_json, to_serde_value, ExactJson, ExactObj,
};
use crate::scenario::{
    bind_omitted_v1_criteria_exact, compile_scenario_exact, compile_scenario_text,
    criterion_content_id, is_id_only_v1_criterion_exact, is_short_scenario_doc_exact,
    numbered_story_criteria, V1_SCENARIO_SCHEMA,
};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CriteriaBindingClassification {
    NotExplicit,
    NoStoryCriteria {
        story_path: String,
    },
    DuplicateCriterion {
        criterion_id: String,
    },
    StaleContentId {
        criterion_id: String,
        text: String,
        story_path: String,
    },
    TextMismatch {
        story_path: String,
        difference: String,
    },
    AlreadyBound {
        story_path: String,
    },
    LegacyUnbound {
        story_path: String,
        legacy_ids: Vec<String>,
        bindings: HashMap<String, String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BoundIdPair {
    from: String,
    to: String,
}

impl BoundIdPair {
    pub fn from_id(&self) -> &str {
        &self.from
    }

    pub fn to_id(&self) -> &str {
        &self.to
    }
}

#[derive(Debug, Clone)]
pub struct BindCriteriaTextResult {
    text: String,
    changed: bool,
    bound_ids: Vec<BoundIdPair>,
    refusal: Option<ScenarioRefusal>,
}

impl BindCriteriaTextResult {
    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn changed(&self) -> bool {
        self.changed
    }

    pub fn bound_ids(&self) -> &[BoundIdPair] {
        &self.bound_ids
    }

    pub fn refusal(&self) -> Option<&ScenarioRefusal> {
        self.refusal.as_ref()
    }
}

fn first_criterion_difference(test_texts: &[String], story_texts: &[String]) -> String {
    let mut remaining = story_texts.to_vec();
    for text in test_texts {
        if let Some(idx) = remaining.iter().position(|t| t == text) {
            remaining.remove(idx);
        } else {
            let quoted = serde_json::to_string(text).unwrap_or_else(|_| format!("\"{text}\""));
            return format!("The test has this criterion, but the Story does not: {quoted}");
        }
    }
    let first = remaining.first().map(String::as_str).unwrap_or("");
    let quoted = serde_json::to_string(first).unwrap_or_else(|_| format!("\"{first}\""));
    format!("The Story has this criterion, but the test does not: {quoted}")
}

pub fn classify_explicit_criteria_binding(
    doc: &Value,
    story_path: Option<&str>,
    story_source: Option<&str>,
    allow_subset: bool,
) -> CriteriaBindingClassification {
    let Some(obj) = doc.as_object() else {
        return CriteriaBindingClassification::NotExplicit;
    };
    let Some(criteria) = obj.get("criteria").and_then(Value::as_array) else {
        return CriteriaBindingClassification::NotExplicit;
    };
    if criteria.is_empty() {
        return CriteriaBindingClassification::NotExplicit;
    }

    let effective_story_path = obj
        .get("story_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .or_else(|| story_path.filter(|s| !s.is_empty()))
        .unwrap_or("")
        .to_string();

    let story_items = numbered_story_criteria(story_source, true);
    if effective_story_path.is_empty() || story_items.is_empty() {
        return CriteriaBindingClassification::NoStoryCriteria {
            story_path: effective_story_path,
        };
    }

    let mut seen_ids = HashSet::new();
    let mut pairs: Vec<(String, String)> = Vec::with_capacity(criteria.len());
    for item in criteria {
        let Some(c_obj) = item.as_object() else {
            return CriteriaBindingClassification::NotExplicit;
        };
        if c_obj.len() != 2 {
            return CriteriaBindingClassification::NotExplicit;
        }
        let Some(id_str) = c_obj
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
        else {
            return CriteriaBindingClassification::NotExplicit;
        };
        let Some(text_str) = c_obj.get("text").and_then(Value::as_str) else {
            return CriteriaBindingClassification::NotExplicit;
        };
        if !seen_ids.insert(id_str.to_string()) {
            return CriteriaBindingClassification::DuplicateCriterion {
                criterion_id: id_str.to_string(),
            };
        }
        pairs.push((id_str.to_string(), text_str.to_string()));
    }

    for (id, text) in &pairs {
        if id.starts_with("ac-sha256-") {
            let expected = criterion_content_id(text, &effective_story_path);
            if id != &expected || !story_items.contains(text) {
                return CriteriaBindingClassification::StaleContentId {
                    criterion_id: id.clone(),
                    text: text.clone(),
                    story_path: effective_story_path,
                };
            }
        }
    }

    let test_texts: Vec<String> = pairs.iter().map(|(_, t)| t.clone()).collect();
    if allow_subset {
        let mut remaining = story_items.clone();
        for text in &test_texts {
            if let Some(idx) = remaining.iter().position(|t| t == text) {
                remaining.remove(idx);
            } else {
                return CriteriaBindingClassification::TextMismatch {
                    story_path: effective_story_path,
                    difference: first_criterion_difference(&test_texts, &story_items),
                };
            }
        }
    } else {
        let mut test_sorted = test_texts.clone();
        let mut story_sorted = story_items.clone();
        test_sorted.sort();
        story_sorted.sort();
        if test_sorted != story_sorted {
            return CriteriaBindingClassification::TextMismatch {
                story_path: effective_story_path,
                difference: first_criterion_difference(&test_texts, &story_items),
            };
        }
    }

    let mut bindings = HashMap::new();
    let mut target_ids = HashSet::new();
    let mut legacy_ids = Vec::new();
    for (id, text) in pairs {
        let bound_id = criterion_content_id(&text, &effective_story_path);
        if !target_ids.insert(bound_id.clone()) {
            return CriteriaBindingClassification::DuplicateCriterion {
                criterion_id: bound_id,
            };
        }
        if !id.starts_with("ac-sha256-") {
            legacy_ids.push(id.clone());
        }
        bindings.insert(id, bound_id);
    }

    if legacy_ids.is_empty() {
        CriteriaBindingClassification::AlreadyBound {
            story_path: effective_story_path,
        }
    } else {
        CriteriaBindingClassification::LegacyUnbound {
            story_path: effective_story_path,
            legacy_ids,
            bindings,
        }
    }
}

fn rewrite_bound_criterion_ids_exact(
    doc: &ExactJson,
    bindings: &HashMap<String, String>,
) -> ExactJson {
    let map_val = |raw: &ExactJson| -> ExactJson {
        raw.as_str()
            .and_then(|s| bindings.get(s))
            .map(|b| ExactJson::Str(b.clone()))
            .unwrap_or_else(|| raw.clone())
    };
    let Some(obj) = doc.as_object() else {
        return doc.clone();
    };
    let mut out = obj.clone();
    if let Some(criteria) = out.get("criteria").and_then(ExactJson::as_array) {
        let mapped: Vec<ExactJson> = criteria
            .iter()
            .map(|item| {
                if let Some(c_obj) = item.as_object() {
                    if let Some(id_str) = c_obj.get("id").and_then(ExactJson::as_str) {
                        if let Some(bound) = bindings.get(id_str) {
                            let mut nc = c_obj.clone();
                            nc.insert("id".into(), ExactJson::Str(bound.clone()));
                            return ExactJson::Object(nc);
                        }
                    }
                }
                item.clone()
            })
            .collect();
        out.insert("criteria".into(), ExactJson::Array(mapped));
    }
    if let Some(steps) = out.get("steps").and_then(ExactJson::as_array) {
        let mapped_steps: Vec<ExactJson> = steps
            .iter()
            .map(|step| {
                let Some(st_obj) = step.as_object() else {
                    return step.clone();
                };
                let mut next_st = st_obj.clone();
                if let Some(chk_obj) = next_st.get("checks").and_then(ExactJson::as_object) {
                    let mut mapped_chk = ExactObj::new();
                    for (k, v) in chk_obj.js_ordered_entries() {
                        let nk = bindings.get(k).cloned().unwrap_or_else(|| k.to_string());
                        mapped_chk.insert(nk, v.clone());
                    }
                    next_st.insert("checks".into(), ExactJson::Object(mapped_chk));
                } else if let Some(chk_arr) = next_st.get("checks").and_then(ExactJson::as_array) {
                    let mapped_chk: Vec<ExactJson> = chk_arr
                        .iter()
                        .map(|chk| {
                            if let Some(tuple) = chk.as_array() {
                                if let Some(first) = tuple.first().and_then(ExactJson::as_str) {
                                    if let Some(bound) = bindings.get(first) {
                                        let mut nt = Vec::with_capacity(tuple.len());
                                        nt.push(ExactJson::Str(bound.clone()));
                                        nt.extend_from_slice(&tuple[1..]);
                                        return ExactJson::Array(nt);
                                    }
                                }
                            } else if let Some(c_obj) = chk.as_object() {
                                if let Some(cid) = c_obj.get("criterion_id") {
                                    let mut nc = c_obj.clone();
                                    nc.insert("criterion_id".into(), map_val(cid));
                                    return ExactJson::Object(nc);
                                }
                            }
                            chk.clone()
                        })
                        .collect();
                    next_st.insert("checks".into(), ExactJson::Array(mapped_chk));
                }
                if let Some(ovs) = next_st
                    .get("simulation_overrides")
                    .and_then(ExactJson::as_array)
                {
                    let mapped_ovs: Vec<ExactJson> = ovs
                        .iter()
                        .map(|ov| {
                            if let Some(o_obj) = ov.as_object() {
                                if let Some(cid) = o_obj.get("criterion_id") {
                                    let mut no = o_obj.clone();
                                    no.insert("criterion_id".into(), map_val(cid));
                                    return ExactJson::Object(no);
                                }
                            }
                            ov.clone()
                        })
                        .collect();
                    next_st.insert("simulation_overrides".into(), ExactJson::Array(mapped_ovs));
                }
                ExactJson::Object(next_st)
            })
            .collect();
        out.insert("steps".into(), ExactJson::Array(mapped_steps));
    }
    if let Some(exs) = out.get("check_exemptions").and_then(ExactJson::as_array) {
        let mapped: Vec<ExactJson> = exs
            .iter()
            .map(|ex| {
                if let Some(e_obj) = ex.as_object() {
                    if let Some(cid) = e_obj.get("criterion_id") {
                        let mut ne = e_obj.clone();
                        ne.insert("criterion_id".into(), map_val(cid));
                        return ExactJson::Object(ne);
                    }
                }
                ex.clone()
            })
            .collect();
        out.insert("check_exemptions".into(), ExactJson::Array(mapped));
    }
    if let Some(scope) = out.get("criteria_scope").and_then(ExactJson::as_array) {
        out.insert(
            "criteria_scope".into(),
            ExactJson::Array(scope.iter().map(map_val).collect()),
        );
    }
    ExactJson::Object(out)
}

pub fn bind_scenario_criteria_text(
    text: &str,
    path: &str,
    story_path: Option<&str>,
    story_source: Option<&str>,
) -> BindCriteriaTextResult {
    let exact_parsed = match parse_exact_json(text) {
        Ok(v) => v,
        Err(err) => {
            return BindCriteriaTextResult {
                text: text.to_string(),
                changed: false,
                bound_ids: Vec::new(),
                refusal: Some(ScenarioRefusal::new(
                    "invalid-json",
                    "scenario",
                    format!("{path}: {err}"),
                    Some(
                        "Fix the JSON syntax in the test file before running pdd test --bind-criteria."
                            .to_string(),
                    ),
                    None,
                )),
            };
        }
    };
    let Some(obj) = exact_parsed.as_object() else {
        return BindCriteriaTextResult {
            text: text.to_string(),
            changed: false,
            bound_ids: Vec::new(),
            refusal: Some(ScenarioRefusal::new(
                "invalid-document",
                "scenario",
                format!("{path}: Scenario root must be a JSON object."),
                Some(
                    "Fix the test file structure before running pdd test --bind-criteria."
                        .to_string(),
                ),
                None,
            )),
        };
    };

    let effective_story_path = obj
        .get("story_path")
        .and_then(ExactJson::as_str)
        .filter(|s| !s.is_empty())
        .or_else(|| story_path.filter(|s| !s.is_empty()))
        .unwrap_or("")
        .to_string();
    if effective_story_path.is_empty() {
        return BindCriteriaTextResult {
            text: text.to_string(),
            changed: false,
            bound_ids: Vec::new(),
            refusal: Some(ScenarioRefusal::new(
                "pdd-no-story",
                "story_path",
                format!("{path}: The test has no story_path."),
                Some(
                    "Add story_path (for example \"user_stories/<story>.md\") before running pdd test --bind-criteria."
                        .to_string(),
                ),
                None,
            )),
        };
    }

    let story_items = numbered_story_criteria(story_source, true);
    if story_items.is_empty() {
        return BindCriteriaTextResult {
            text: text.to_string(),
            changed: false,
            bound_ids: Vec::new(),
            refusal: Some(ScenarioRefusal::new(
                "story-criteria-missing",
                "story_path",
                format!("{effective_story_path} has no numbered \"## Acceptance criteria\" list."),
                Some(
                    "Add a numbered \"## Acceptance criteria\" list to the Story first."
                        .to_string(),
                ),
                None,
            )),
        };
    }

    let has_explicit_non_shorthand = if let Some(crit_val) = obj.get("criteria") {
        match crit_val.as_array() {
            Some(arr) => {
                !arr.iter().any(is_id_only_v1_criterion_exact)
                    && !arr.iter().any(is_numeric_or_labeled_id_exact)
            }
            None => true,
        }
    } else {
        false
    };

    if has_explicit_non_shorthand {
        let parsed_val = to_serde_value(&exact_parsed);
        match classify_explicit_criteria_binding(
            &parsed_val,
            Some(&effective_story_path),
            story_source,
            false,
        ) {
            CriteriaBindingClassification::AlreadyBound { .. } => {
                return BindCriteriaTextResult {
                    text: text.to_string(),
                    changed: false,
                    bound_ids: Vec::new(),
                    refusal: None,
                };
            }
            CriteriaBindingClassification::StaleContentId { criterion_id, .. } => {
                return BindCriteriaTextResult {
                    text: text.to_string(),
                    changed: false,
                    bound_ids: Vec::new(),
                    refusal: Some(ScenarioRefusal::new(
                        "story-criterion-mismatch",
                        "criteria",
                        format!(
                            "{path}: Criterion \"{criterion_id}\" has a stale content-bound ID after the Story's Acceptance criteria changed."
                        ),
                        Some(format!(
                            "Review {effective_story_path} and update {path}'s criterion text and check expectations to match the new Story behavior before binding."
                        )),
                        None,
                    )),
                };
            }
            CriteriaBindingClassification::TextMismatch { difference, .. } => {
                return BindCriteriaTextResult {
                    text: text.to_string(),
                    changed: false,
                    bound_ids: Vec::new(),
                    refusal: Some(ScenarioRefusal::new(
                        "story-criterion-mismatch",
                        "criteria",
                        format!("{path}: {difference}"),
                        Some(format!(
                            "Review {effective_story_path} and update {path}'s criteria and checks so every criterion text matches \"## Acceptance criteria\" word for word."
                        )),
                        None,
                    )),
                };
            }
            CriteriaBindingClassification::LegacyUnbound { bindings, .. } => {
                let expected_doc = rewrite_bound_criterion_ids_exact(&exact_parsed, &bindings);
                static SURGICAL_RE: OnceLock<Regex> = OnceLock::new();
                let re = SURGICAL_RE.get_or_init(|| {
                    Regex::new(r#"("(?:id|criterion_id)"\s*:\s*)("(?:\\.|[^"\\])*")"#)
                        .expect("valid")
                });
                let surgical_candidate = re
                    .replace_all(text, |cap: &regex::Captures| {
                        let prefix = &cap[1];
                        let raw_lit = &cap[2];
                        if let Ok(parsed_str) = serde_json::from_str::<String>(raw_lit) {
                            if let Some(bound) = bindings.get(&parsed_str) {
                                let b_json = serde_json::to_string(bound)
                                    .unwrap_or_else(|_| format!("\"{bound}\""));
                                return format!("{prefix}{b_json}");
                            }
                        }
                        cap[0].to_string()
                    })
                    .into_owned();
                let mut out_text = format!("{}\n", stringify_exact_json(&expected_doc, Some(2)));
                if let Ok(re_parsed) = parse_exact_json(&surgical_candidate) {
                    if re_parsed == expected_doc {
                        out_text = surgical_candidate;
                    }
                }
                if is_short_scenario_doc_exact(&expected_doc, true) {
                    if let Ok(checked) = compile_scenario_text(
                        &out_text,
                        path,
                        Some(&effective_story_path),
                        story_source,
                    ) {
                        if let Some(refusal) = checked.refusal() {
                            return BindCriteriaTextResult {
                                text: text.to_string(),
                                changed: false,
                                bound_ids: Vec::new(),
                                refusal: Some(refusal.clone()),
                            };
                        }
                    }
                }
                let mut bound_ids: Vec<BoundIdPair> = bindings
                    .into_iter()
                    .filter(|(k, v)| k != v)
                    .map(|(from, to)| BoundIdPair { from, to })
                    .collect();
                bound_ids.sort_by(|a, b| a.from.cmp(&b.from));
                return BindCriteriaTextResult {
                    changed: out_text != text,
                    text: out_text,
                    bound_ids,
                    refusal: None,
                };
            }
            _ => {
                return BindCriteriaTextResult {
                    text: text.to_string(),
                    changed: false,
                    bound_ids: Vec::new(),
                    refusal: Some(ScenarioRefusal::new(
                        "invalid-criterion",
                        "criteria",
                        format!("{path}: Cannot bind malformed or duplicate criteria."),
                        Some(
                            "Ensure each criterion has a unique \"id\" and exact \"text\" matching the Story."
                                .to_string(),
                        ),
                        None,
                    )),
                };
            }
        }
    }

    if !is_short_scenario_doc_exact(&exact_parsed, true)
        && obj.get("schema_version").and_then(ExactJson::as_str) == Some(V1_SCENARIO_SCHEMA)
    {
        let (bound_doc, changed) = bind_omitted_v1_criteria_exact(&exact_parsed, story_source);
        if !changed {
            return BindCriteriaTextResult {
                text: text.to_string(),
                changed: false,
                bound_ids: Vec::new(),
                refusal: Some(ScenarioRefusal::new(
                    "invalid-criterion",
                    "criteria",
                    format!("{path}: Could not bind criteria from {effective_story_path}."),
                    Some(
                        "Check that criterion references match numbered items in \"## Acceptance criteria\"."
                            .to_string(),
                    ),
                    None,
                )),
            };
        }
        let out_text = format!("{}\n", stringify_exact_json(&bound_doc, Some(2)));
        let bound_ids = bound_doc
            .get("criteria")
            .and_then(ExactJson::as_array)
            .map(|arr| {
                arr.iter()
                    .enumerate()
                    .filter_map(|(idx, c)| {
                        let to = c.get("id")?.as_str()?.to_string();
                        Some(BoundIdPair {
                            from: format!("AC{}", idx + 1),
                            to,
                        })
                    })
                    .collect()
            })
            .unwrap_or_default();
        return BindCriteriaTextResult {
            changed: out_text != text,
            text: out_text,
            bound_ids,
            refusal: None,
        };
    }

    let (compiled_doc, _changed, refusal, _warnings) = compile_scenario_exact(
        &exact_parsed,
        path,
        Some(&effective_story_path),
        story_source,
        text.contains('$'),
    );
    if let Some(refusal) = refusal {
        return BindCriteriaTextResult {
            text: text.to_string(),
            changed: false,
            bound_ids: Vec::new(),
            refusal: Some(refusal),
        };
    }
    let out_text = format!("{}\n", stringify_exact_json(&compiled_doc, Some(2)));
    let bound_ids = compiled_doc
        .get("criteria")
        .and_then(ExactJson::as_array)
        .map(|arr| {
            arr.iter()
                .enumerate()
                .filter_map(|(idx, c)| {
                    let to = c.get("id")?.as_str()?.to_string();
                    Some(BoundIdPair {
                        from: format!("AC{}", idx + 1),
                        to,
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    BindCriteriaTextResult {
        changed: out_text != text,
        text: out_text,
        bound_ids,
        refusal: None,
    }
}

// Prompt: prompts/cli/scenario-compile.prompt.md

use super::{criterion_content_id, numbered_story_criteria};
use serde_json::Value;
use std::collections::{HashMap, HashSet};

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

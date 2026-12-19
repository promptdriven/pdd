// Prompt: prompts/cli/scenario-hygiene.prompt.md

use crate::rules::LintFinding;
use pdd_core::scenario::{criterion_content_id, criterion_name, extract_story_criteria};
use pdd_infra::redact::{format_diagnostic_line, DiagnosticSpec};
use serde_json::{Map, Value};
use std::collections::{HashMap, HashSet};

pub const DROPPED_NEGATIVE_PROBES_CODE: &str = "dropped-negative-probes";

#[derive(Debug, Clone, Default)]
pub(crate) struct StoryCriteriaIndex {
    ordered_keys: Vec<String>,
    aliases: HashMap<String, String>,
    by_text: HashMap<String, String>,
}

impl StoryCriteriaIndex {
    pub(crate) fn from_story(story_path: &str, story_source: &str) -> Self {
        let items = extract_story_criteria(Some(story_source));
        let mut ordered_keys = Vec::with_capacity(items.len());
        let mut aliases = HashMap::new();
        let mut by_text = HashMap::new();
        for (idx, raw) in items.into_iter().enumerate() {
            let key = criterion_name(&raw)
                .map(str::to_string)
                .unwrap_or_else(|| raw.clone());
            let content_id = criterion_content_id(&raw, story_path);
            let pos = idx + 1;
            aliases.insert(key.clone(), key.clone());
            aliases.insert(content_id, key.clone());
            aliases.insert(format!("AC{pos}"), key.clone());
            aliases.insert(format!("AC-{pos}"), key.clone());
            aliases.insert(format!("ac-{pos}"), key.clone());
            aliases.insert(format!("ac{pos}"), key.clone());
            aliases.insert(pos.to_string(), key.clone());
            by_text.insert(raw, key.clone());
            ordered_keys.push(key);
        }
        Self {
            ordered_keys,
            aliases,
            by_text,
        }
    }

    pub(crate) fn surviving_from(&self, base: &Self) -> Vec<String> {
        let base_set: HashSet<&str> = base.ordered_keys.iter().map(String::as_str).collect();
        self.ordered_keys
            .iter()
            .filter(|k| base_set.contains(k.as_str()))
            .cloned()
            .collect()
    }

    fn single_default(&self) -> Option<&str> {
        if self.ordered_keys.len() == 1 {
            Some(self.ordered_keys[0].as_str())
        } else {
            None
        }
    }

    fn doc_id_map(&self, doc: &Value) -> HashMap<String, String> {
        let mut map = HashMap::new();
        if let Some(arr) = doc.get("criteria").and_then(Value::as_array) {
            for row in arr {
                if let Some(obj) = row.as_object() {
                    if let (Some(id), Some(text)) = (
                        obj.get("id").and_then(Value::as_str),
                        obj.get("text").and_then(Value::as_str),
                    ) {
                        if let Some(canonical) = self.by_text.get(text) {
                            map.insert(id.to_string(), canonical.clone());
                        } else if let Some(name) = criterion_name(text) {
                            if let Some(canonical) = self.aliases.get(name) {
                                map.insert(id.to_string(), canonical.clone());
                            }
                        }
                    }
                }
            }
        }
        map
    }

    fn resolve(&self, raw: &Value, doc_ids: &HashMap<String, String>) -> Option<String> {
        let raw_str = match raw {
            Value::String(s) => s.trim().to_string(),
            Value::Number(n) => n.to_string(),
            _ => return None,
        };
        if raw_str.is_empty() {
            return None;
        }
        if let Some(found) = doc_ids.get(&raw_str) {
            return Some(found.clone());
        }
        if let Some(found) = self.aliases.get(&raw_str) {
            return Some(found.clone());
        }
        // Handle labeled positional refs such as "2: text" or "AC2: text".
        if let Some((prefix, _)) = raw_str.split_once(':') {
            let trimmed = prefix.trim();
            if let Some(found) = doc_ids.get(trimmed).or_else(|| self.aliases.get(trimmed)) {
                return Some(found.clone());
            }
        }
        Some(raw_str)
    }
}

fn raw_criterion_key(raw: &Value) -> Option<String> {
    match raw {
        Value::String(s) => {
            let t = s.trim();
            (!t.is_empty()).then(|| t.to_string())
        }
        Value::Number(n) => Some(n.to_string()),
        _ => None,
    }
}

fn is_negative_result_check(path: Option<&str>, op: Option<&str>, val: &Value) -> bool {
    match path {
        Some("/exit_code") => match op {
            Some("!=" | "not_equals") => val.as_i64() == Some(0),
            Some("=" | "==" | "equals") => val.as_i64().is_some_and(|n| (1..=255).contains(&n)),
            Some(">" | "gt") => val.as_i64() == Some(0),
            Some(">=" | "gte" | "at_least") => val.as_i64().is_some_and(|n| n >= 1),
            Some("one_of") => val.as_array().is_some_and(|arr| {
                !arr.is_empty()
                    && arr
                        .iter()
                        .all(|item| item.as_i64().is_some_and(|n| (1..=255).contains(&n)))
            }),
            _ => false,
        },
        Some("/status") => match op {
            Some(">=" | "gte" | "at_least") => val.as_i64().is_some_and(|n| n >= 400),
            Some("=" | "==" | "equals") => val.as_i64().is_some_and(|n| (400..=599).contains(&n)),
            Some("one_of") => val.as_array().is_some_and(|arr| {
                !arr.is_empty()
                    && arr
                        .iter()
                        .all(|item| item.as_i64().is_some_and(|n| (400..=599).contains(&n)))
            }),
            _ => false,
        },
        Some("/ok") => matches!(op, Some("=" | "==" | "equals")) && val.as_bool() == Some(false),
        _ => false,
    }
}

fn is_negative_check_tuple(tuple: &[Value]) -> bool {
    let Some(target) = tuple.first().and_then(Value::as_str) else {
        return false;
    };
    match target {
        "error" => true,
        "calls" => {
            tuple.len() >= 4
                && matches!(tuple[2].as_str(), Some("=" | "==" | "equals" | "count"))
                && tuple[3].as_i64() == Some(0)
        }
        "result" => {
            tuple.len() >= 4
                && is_negative_result_check(tuple[1].as_str(), tuple[2].as_str(), &tuple[3])
        }
        _ => false,
    }
}

fn is_negative_check_object(obj: &Map<String, Value>) -> bool {
    let Some(target) = obj.get("target").and_then(Value::as_str) else {
        return false;
    };
    match target {
        "error" => true,
        "calls" => {
            matches!(
                obj.get("op").and_then(Value::as_str),
                Some("=" | "==" | "equals" | "count")
            ) && obj.get("value").and_then(Value::as_i64) == Some(0)
        }
        "result" => obj.get("value").is_some_and(|val| {
            is_negative_result_check(
                obj.get("path").and_then(Value::as_str),
                obj.get("op").and_then(Value::as_str),
                val,
            )
        }),
        _ => false,
    }
}

fn is_truthy_expected_error(v: &Value) -> bool {
    matches!(v, Value::Bool(true))
        || v.as_str().is_some_and(|s| !s.trim().is_empty())
        || v.as_object().is_some_and(|m| !m.is_empty())
}

fn collect_negative_probe_criteria(
    scenarios: &[Value],
    index: Option<&StoryCriteriaIndex>,
) -> HashSet<String> {
    let mut probed = HashSet::new();
    for doc in scenarios {
        let doc_ids = index.map(|idx| idx.doc_id_map(doc)).unwrap_or_default();
        let single_default = index.and_then(StoryCriteriaIndex::single_default);
        let resolve = |raw: &Value| -> Option<String> {
            match index {
                Some(idx) => idx.resolve(raw, &doc_ids),
                None => raw_criterion_key(raw),
            }
        };
        let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
            continue;
        };
        for step in steps {
            let Some(step_obj) = step.as_object() else {
                continue;
            };
            let has_expected_error = step_obj
                .get("expected_error")
                .is_some_and(is_truthy_expected_error)
                || step_obj.get("error").is_some_and(is_truthy_expected_error);

            let mut step_criteria: HashSet<String> = HashSet::new();

            if let Some(ovs) = step_obj
                .get("simulation_overrides")
                .and_then(Value::as_array)
            {
                for ov in ovs {
                    if let Some(cid) = ov.get("criterion_id").and_then(resolve) {
                        step_criteria.insert(cid.clone());
                        probed.insert(cid);
                    }
                }
            }

            if let Some(checks) = step_obj.get("checks") {
                if let Some(checks_map) = checks.as_object() {
                    for (crit_key, group_val) in checks_map {
                        let Some(cid) = resolve(&Value::String(crit_key.clone())) else {
                            continue;
                        };
                        step_criteria.insert(cid.clone());
                        let Some(group_arr) = group_val.as_array() else {
                            continue;
                        };
                        if group_arr.first().is_some_and(Value::is_string) {
                            if is_negative_check_tuple(group_arr) {
                                probed.insert(cid);
                            }
                        } else {
                            for item in group_arr {
                                let is_neg = match item {
                                    Value::Array(arr) => is_negative_check_tuple(arr),
                                    Value::Object(obj) => is_negative_check_object(obj),
                                    _ => false,
                                };
                                if is_neg {
                                    probed.insert(cid.clone());
                                }
                            }
                        }
                    }
                } else if let Some(checks_arr) = checks.as_array() {
                    for item in checks_arr {
                        match item {
                            Value::Array(tuple) if tuple.len() >= 3 => {
                                if let Some(cid) = resolve(&tuple[0]) {
                                    step_criteria.insert(cid.clone());
                                    if is_negative_check_tuple(&tuple[1..]) {
                                        probed.insert(cid);
                                    }
                                }
                            }
                            Value::Object(obj) => {
                                let cid = obj
                                    .get("criterion_id")
                                    .and_then(resolve)
                                    .or_else(|| single_default.map(str::to_string));
                                if let Some(cid) = cid {
                                    step_criteria.insert(cid.clone());
                                    if is_negative_check_object(obj) {
                                        probed.insert(cid);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }

            if has_expected_error {
                for cid in step_criteria {
                    probed.insert(cid);
                }
            }
        }
    }
    probed
}

pub(crate) fn check_negative_probe_retention_indexed(
    story_path: &str,
    base_scenarios: &[Value],
    head_scenarios: &[Value],
    surviving_criteria: &[String],
    base_index: Option<&StoryCriteriaIndex>,
    head_index: Option<&StoryCriteriaIndex>,
) -> Vec<LintFinding> {
    let base_probed = collect_negative_probe_criteria(base_scenarios, base_index);
    let head_probed = collect_negative_probe_criteria(head_scenarios, head_index);
    let mut seen = HashSet::new();
    let mut findings = Vec::new();
    for criterion in surviving_criteria {
        if !seen.insert(criterion.as_str()) {
            continue;
        }
        if base_probed.contains(criterion) && !head_probed.contains(criterion) {
            let detail = format!(
                "Surviving criterion \"{criterion}\" lost all negative/security probes compared to base; restore the negative probe in the Story's scenario file rather than deleting or deferring it."
            );
            let fix = format!(
                "Restore at least one negative or security probe for \"{criterion}\" in the Story's scenario file (or tag an unimplemented step inline with \"target\": \"prompt\" until Code Space catches up)."
            );
            let spec = DiagnosticSpec {
                category: "Story hygiene",
                file_path: story_path,
                line: 1,
                code: DROPPED_NEGATIVE_PROBES_CODE,
                detail: &detail,
                fix: Some(&fix),
                rerun: Some("pdd lint --diff"),
            };
            findings.push(LintFinding::new(
                story_path,
                1,
                DROPPED_NEGATIVE_PROBES_CODE,
                spec.category,
                "error",
                &detail,
                format_diagnostic_line(&spec, "error"),
            ));
        }
    }
    findings
}

/// Compares base-ref scenarios against head-ref scenarios for one Story and emits
/// `dropped-negative-probes` errors whenever editing a scenario removes all negative
/// or security probes on a surviving Story criterion.
pub fn check_negative_probe_retention(
    story_path: &str,
    base_scenarios: &[Value],
    head_scenarios: &[Value],
    surviving_criteria: &[String],
) -> Vec<LintFinding> {
    check_negative_probe_retention_indexed(
        story_path,
        base_scenarios,
        head_scenarios,
        surviving_criteria,
        None,
        None,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn detects_dropped_negative_probes_on_surviving_criterion() {
        let base = vec![json!({
            "steps": [{
                "id": "bad-path",
                "op": "read_file",
                "checks": {
                    "deny-traversal": [
                        ["error", "/code", "=", "path_traversal"],
                        ["calls", "vault.write", "=", 0]
                    ]
                }
            }]
        })];
        let head = vec![json!({
            "steps": [{
                "id": "happy-only",
                "op": "read_file",
                "checks": {
                    "read-file": [["result", "/ok", "=", true]],
                    "deny-traversal": [["result", "/ok", "=", true]]
                }
            }]
        })];
        let findings = check_negative_probe_retention(
            "user_stories/vault.md",
            &base,
            &head,
            &["read-file".to_string(), "deny-traversal".to_string()],
        );
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].code(), "dropped-negative-probes");
        assert_eq!(findings[0].severity(), "error");
        assert_eq!(findings[0].category(), "Story hygiene");
        assert_eq!(findings[0].path(), "user_stories/vault.md");
        assert_eq!(findings[0].line(), 1);
        assert!(findings[0].message().contains("deny-traversal"));
    }

    #[test]
    fn keeps_retained_and_prompt_only_and_sibling_moved_probes_clean() {
        let base = vec![json!({
            "steps": [{
                "id": "bad-path",
                "op": "read_file",
                "checks": {
                    "deny-traversal": [["error", "/code", "=", "path_traversal"]]
                }
            }]
        })];
        let head_inline = vec![json!({
            "steps": [{
                "id": "bad-path",
                "op": "read_file",
                "target": "prompt",
                "checks": {
                    "deny-traversal": [["calls", "vault.write", "=", 0]]
                }
            }]
        })];
        assert!(check_negative_probe_retention(
            "user_stories/vault.md",
            &base,
            &head_inline,
            &["deny-traversal".to_string()],
        )
        .is_empty());

        // Probe moved into a sibling scenario file for the same Story.
        let head_split = vec![
            json!({
                "steps": [{
                    "id": "happy",
                    "op": "read_file",
                    "checks": { "read-file": [["result", "/ok", "=", true]] }
                }]
            }),
            json!({
                "steps": [{
                    "id": "deny-in-sibling",
                    "op": "read_file",
                    "checks": { "deny-traversal": [["result", "/status", "=", 403]] }
                }]
            }),
        ];
        assert!(check_negative_probe_retention(
            "user_stories/vault.md",
            &base,
            &head_split,
            &["read-file".to_string(), "deny-traversal".to_string()],
        )
        .is_empty());
    }

    #[test]
    fn removed_criterion_has_no_false_finding() {
        let base = vec![json!({
            "steps": [{
                "id": "old-rule",
                "op": "read_file",
                "checks": {
                    "retired-rule": [["error", "/code", "=", "forbidden"]]
                }
            }]
        })];
        let head = vec![json!({
            "steps": [{
                "id": "happy-only",
                "op": "read_file",
                "checks": {
                    "read-file": [["result", "/ok", "=", true]]
                }
            }]
        })];
        assert!(check_negative_probe_retention(
            "user_stories/vault.md",
            &base,
            &head,
            &["read-file".to_string()],
        )
        .is_empty());
    }

    #[test]
    fn detects_all_four_negative_probe_families() {
        let base = vec![json!({
            "steps": [
                {
                    "id": "s-override",
                    "op": "pay",
                    "simulation_overrides": [{
                        "operation": "bank.charge",
                        "criterion_id": "bank-down",
                        "failure_quote": "bank fails",
                        "reason": "timeout",
                        "binding": {}
                    }],
                    "checks": { "bank-down": [["result", "/ok", "=", false]] }
                },
                {
                    "id": "s-exit",
                    "op": "main",
                    "checks": {
                        "bad-flag": [["result", "/exit_code", "=", 2]],
                        "bad-http": [["result", "/status", ">=", 400]]
                    }
                }
            ]
        })];
        let head = vec![json!({
            "steps": [{
                "id": "s-happy",
                "op": "main",
                "checks": {
                    "bank-down": [["result", "/ok", "=", true]],
                    "bad-flag": [["result", "/exit_code", "=", 0]],
                    "bad-http": [["result", "/status", "=", 200]]
                }
            }]
        })];
        let findings = check_negative_probe_retention(
            "user_stories/pay.md",
            &base,
            &head,
            &[
                "bank-down".to_string(),
                "bad-flag".to_string(),
                "bad-http".to_string(),
            ],
        );
        let msgs: Vec<&str> = findings.iter().map(|f| f.message()).collect();
        assert_eq!(findings.len(), 3, "{msgs:?}");
        assert!(msgs[0].contains("bank-down"));
        assert!(msgs[1].contains("bad-flag"));
        assert!(msgs[2].contains("bad-http"));
    }

    #[test]
    fn falsy_expected_error_does_not_bypass_dropped_negative_probes() {
        let base = vec![json!({
            "steps": [{
                "id": "bad-path",
                "op": "read_file",
                "checks": {
                    "deny-traversal": [["error", "/code", "=", "path_traversal"]]
                }
            }]
        })];
        for falsy in [json!(false), json!(""), json!("   "), json!({})] {
            let head = vec![json!({
                "steps": [{
                    "id": "happy-only",
                    "op": "read_file",
                    "expected_error": falsy,
                    "checks": {
                        "deny-traversal": [["result", "/ok", "=", true]]
                    }
                }]
            })];
            let findings = check_negative_probe_retention(
                "user_stories/vault.md",
                &base,
                &head,
                &["deny-traversal".to_string()],
            );
            assert_eq!(
                findings.len(),
                1,
                "falsy expected_error={falsy} must not count as a negative probe"
            );
            assert_eq!(findings[0].code(), "dropped-negative-probes");
        }
    }
}

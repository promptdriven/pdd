// Prompt: prompts/cli/scenario-compile.prompt.md

use crate::scenario::exact_json::{
    parse_scenario_exact_json, stringify_scenario_exact_json, ExactJson,
};
use crate::scenario::{criterion_name, extract_story_criteria};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub const PHASE_BASELINE: &str = "baseline";
pub const PHASE_PROMPT_PR: &str = "prompt-pr";

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ScenarioPhase {
    #[default]
    Baseline,
    PromptPr,
}

impl ScenarioPhase {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Baseline => PHASE_BASELINE,
            Self::PromptPr => PHASE_PROMPT_PR,
        }
    }

    pub fn is_prompt_pr(self) -> bool {
        matches!(self, Self::PromptPr)
    }

    pub fn parse_str(raw: &str) -> Option<Self> {
        match raw {
            PHASE_BASELINE => Some(Self::Baseline),
            PHASE_PROMPT_PR => Some(Self::PromptPr),
            _ => None,
        }
    }
}

pub fn validate_phase_value(val: &Value) -> Result<ScenarioPhase, String> {
    val.as_str()
        .and_then(ScenarioPhase::parse_str)
        .ok_or_else(|| {
            format!("Top-level \"phase\" must be \"{PHASE_BASELINE}\" or \"{PHASE_PROMPT_PR}\".")
        })
}

pub(crate) fn validate_phase_exact(val: &ExactJson) -> Result<ScenarioPhase, String> {
    val.as_str()
        .and_then(ScenarioPhase::parse_str)
        .ok_or_else(|| {
            format!("Top-level \"phase\" must be \"{PHASE_BASELINE}\" or \"{PHASE_PROMPT_PR}\".")
        })
}

pub fn scenario_phase_from_doc(doc: &Value) -> ScenarioPhase {
    doc.as_object()
        .and_then(|obj| obj.get("phase"))
        .and_then(Value::as_str)
        .and_then(ScenarioPhase::parse_str)
        .unwrap_or_default()
}

/// Remove local-only `"phase"` metadata from a wire scenario document while
/// preserving exact integer formatting. Returns `None` if `"phase"` is absent.
pub fn strip_wire_phase(wire: &str) -> Option<String> {
    let mut doc = parse_scenario_exact_json(wire).ok()?;
    let obj = doc.as_object_mut()?;
    obj.remove("phase")?;
    Some(format!(
        "{}\n",
        stringify_scenario_exact_json(&ExactJson::Object(obj.clone()), Some(2))
    ))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum NegativeProbeKind {
    ExpectedError,
    ErrorCheck,
    ZeroCallGuard,
    FailureStatus,
    ForbiddenContent,
    FaultInjection,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NegativeProbe {
    pub step_id: String,
    pub kind: NegativeProbeKind,
    pub criteria: BTreeSet<String>,
}

/// Map compiled scenario criterion IDs to their canonical Story criterion names
/// (bold slug when named, or `AC<n>` for legacy unnamed criteria).
pub fn map_criterion_names(doc: &Value, story_source: Option<&str>) -> BTreeMap<String, String> {
    let items = extract_story_criteria(story_source);
    let mut map = BTreeMap::new();
    if items.is_empty() {
        return map;
    }
    let Some(rows) = doc.get("criteria").and_then(Value::as_array) else {
        return map;
    };
    for row in rows {
        let Some((id, text)) = row
            .get("id")
            .and_then(Value::as_str)
            .zip(row.get("text").and_then(Value::as_str))
        else {
            continue;
        };
        if let Some((index, item)) = items
            .iter()
            .enumerate()
            .find(|(_, item)| item.as_str() == text)
        {
            let name =
                criterion_name(item).map_or_else(|| format!("AC{}", index + 1), str::to_string);
            map.insert(id.to_string(), name);
        }
    }
    map
}

fn check_negative_probe_kind(check: &serde_json::Map<String, Value>) -> Option<NegativeProbeKind> {
    let target = check.get("target").and_then(Value::as_str).unwrap_or("");
    let op = check.get("op").and_then(Value::as_str).unwrap_or("");
    let path = check.get("path").and_then(Value::as_str).unwrap_or("");
    let value = check.get("value");

    if target == "error" {
        return Some(NegativeProbeKind::ErrorCheck);
    }
    if target == "calls" && op == "equals" && value.and_then(Value::as_i64) == Some(0) {
        return Some(NegativeProbeKind::ZeroCallGuard);
    }
    if op == "not_contains" {
        return Some(NegativeProbeKind::ForbiddenContent);
    }
    if target == "result" {
        if path == "/exit_code"
            && ((op == "equals" && value.and_then(Value::as_i64).is_some_and(|n| n != 0))
                || (op == "not_equals" && value.and_then(Value::as_i64) == Some(0)))
        {
            return Some(NegativeProbeKind::FailureStatus);
        }
        if path == "/status"
            && matches!(op, "equals" | "gte")
            && value.and_then(Value::as_i64).is_some_and(|n| n >= 400)
        {
            return Some(NegativeProbeKind::FailureStatus);
        }
        if path == "/ok" && op == "equals" && value.and_then(Value::as_bool) == Some(false) {
            return Some(NegativeProbeKind::FailureStatus);
        }
    }
    None
}

/// Extract deterministic negative probes from a compiled canonical `v1` scenario.
pub fn extract_negative_probes(
    doc: &Value,
    names_by_id: &BTreeMap<String, String>,
) -> Vec<NegativeProbe> {
    let mut probes = Vec::new();
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return probes;
    };
    let resolve_name = |cid: &str| -> String {
        names_by_id
            .get(cid)
            .cloned()
            .unwrap_or_else(|| cid.to_string())
    };
    for step in steps {
        let Some(step_obj) = step.as_object() else {
            continue;
        };
        let step_id = step_obj
            .get("step_id")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let checks = step_obj
            .get("checks")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let step_criteria: BTreeSet<String> = checks
            .iter()
            .filter_map(|c| c.get("criterion_id").and_then(Value::as_str))
            .map(&resolve_name)
            .collect();

        let mut by_kind: BTreeMap<NegativeProbeKind, BTreeSet<String>> = BTreeMap::new();
        if step_obj
            .get("expected_error")
            .is_some_and(|val| !val.is_null())
        {
            by_kind
                .entry(NegativeProbeKind::ExpectedError)
                .or_default()
                .extend(step_criteria.iter().cloned());
        }
        if let Some(overrides) = step_obj
            .get("simulation_overrides")
            .and_then(Value::as_array)
            .filter(|arr| !arr.is_empty())
        {
            let entry = by_kind
                .entry(NegativeProbeKind::FaultInjection)
                .or_default();
            entry.extend(step_criteria.iter().cloned());
            for ov in overrides {
                if let Some(cid) = ov.get("criterion_id").and_then(Value::as_str) {
                    entry.insert(resolve_name(cid));
                }
            }
        }
        for check in checks {
            let Some(check_obj) = check.as_object() else {
                continue;
            };
            if let Some(kind) = check_negative_probe_kind(check_obj) {
                let entry = by_kind.entry(kind).or_default();
                if let Some(cid) = check_obj.get("criterion_id").and_then(Value::as_str) {
                    entry.insert(resolve_name(cid));
                }
            }
        }
        for (kind, criteria) in by_kind {
            probes.push(NegativeProbe {
                step_id: step_id.clone(),
                kind,
                criteria,
            });
        }
    }
    probes
}

pub fn negative_probe_criteria(probes: &[NegativeProbe]) -> BTreeSet<String> {
    probes
        .iter()
        .flat_map(|probe| probe.criteria.iter().cloned())
        .collect()
}

pub fn negative_probe_steps(probes: &[NegativeProbe]) -> BTreeSet<String> {
    probes
        .iter()
        .filter(|probe| !probe.step_id.is_empty())
        .map(|probe| probe.step_id.clone())
        .collect()
}

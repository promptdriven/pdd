use crate::rules::RawFinding;
use pdd_infra::path::{posix_basename, posix_dirname};
use pdd_infra::test_paths::is_candidate_scenario_json_path;
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeSet;

pub const DEFAULT_SCENARIO_MAX_STEPS: usize = 15;
pub const DEFAULT_SCENARIO_MAX_WORLD_BYTES: usize = 16_384;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ScenarioHygieneConfig {
    max_steps: Option<usize>,
    max_world_bytes: Option<usize>,
}

impl ScenarioHygieneConfig {
    pub fn new(max_steps: Option<usize>, max_world_bytes: Option<usize>) -> Self {
        Self {
            max_steps,
            max_world_bytes,
        }
    }

    pub fn max_steps(&self) -> Option<usize> {
        self.max_steps
    }

    pub fn max_world_bytes(&self) -> Option<usize> {
        self.max_world_bytes
    }

    pub fn effective_max_steps(&self) -> usize {
        self.max_steps
            .filter(|&n| n >= 1)
            .unwrap_or(DEFAULT_SCENARIO_MAX_STEPS)
    }

    pub fn effective_max_world_bytes(&self) -> usize {
        self.max_world_bytes
            .filter(|&n| n >= 1)
            .unwrap_or(DEFAULT_SCENARIO_MAX_WORLD_BYTES)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct ScenarioHygieneMetrics {
    steps: usize,
    state_bytes: usize,
    simulated_ports: usize,
}

impl ScenarioHygieneMetrics {
    pub fn steps(&self) -> usize {
        self.steps
    }

    pub fn state_bytes(&self) -> usize {
        self.state_bytes
    }

    pub fn simulated_ports(&self) -> usize {
        self.simulated_ports
    }
}

#[derive(Debug, Clone)]
pub struct ScenarioHygieneEvaluation {
    oversized: bool,
    metrics: ScenarioHygieneMetrics,
    reasons: Vec<String>,
    finding: Option<RawFinding>,
}

impl ScenarioHygieneEvaluation {
    pub fn is_oversized(&self) -> bool {
        self.oversized
    }

    pub fn metrics(&self) -> &ScenarioHygieneMetrics {
        &self.metrics
    }

    pub fn reasons(&self) -> &[String] {
        &self.reasons
    }

    pub fn finding(&self) -> Option<&RawFinding> {
        self.finding.as_ref()
    }

    pub fn into_finding(self) -> Option<RawFinding> {
        self.finding
    }
}

fn serialized_bytes(value: &Value) -> usize {
    serde_json::to_string(value).map(|s| s.len()).unwrap_or(0)
}

fn companion_path_hint(scenario_path: &str) -> String {
    let normalized = if scenario_path.is_empty() {
        "tests/story.json"
    } else {
        scenario_path.strip_prefix("./").unwrap_or(scenario_path)
    };
    let dir = posix_dirname(normalized);
    let raw_base = posix_basename(normalized);
    let base =
        if raw_base.len() >= 5 && raw_base[raw_base.len() - 5..].eq_ignore_ascii_case(".json") {
            &raw_base[..raw_base.len() - 5]
        } else {
            raw_base
        };
    let base = if base.is_empty() { "story" } else { base };
    let story_stem = match base.find('.') {
        Some(dot) if dot > 0 => &base[..dot],
        _ => base,
    };
    let prefix = if dir.is_empty() || dir == "." {
        "tests"
    } else {
        dir
    };
    format!("{prefix}/{story_stem}.<focus>.json")
}

pub fn evaluate_scenario_hygiene(
    doc: &Value,
    path: &str,
    config: ScenarioHygieneConfig,
) -> ScenarioHygieneEvaluation {
    let empty_metrics = ScenarioHygieneMetrics::default();
    let Some(obj) = doc.as_object() else {
        return ScenarioHygieneEvaluation {
            oversized: false,
            metrics: empty_metrics,
            reasons: Vec::new(),
            finding: None,
        };
    };
    let Some(steps_arr) = obj.get("steps").and_then(Value::as_array) else {
        return ScenarioHygieneEvaluation {
            oversized: false,
            metrics: empty_metrics,
            reasons: Vec::new(),
            finding: None,
        };
    };
    let schema_is_native_cases = obj
        .get("schema_version")
        .and_then(Value::as_str)
        .is_some_and(|s| s.starts_with("pdd.native-cases."));
    if obj.get("cases").is_some_and(Value::is_array) || schema_is_native_cases {
        return ScenarioHygieneEvaluation {
            oversized: false,
            metrics: empty_metrics,
            reasons: Vec::new(),
            finding: None,
        };
    }

    let eff_max_steps = config.effective_max_steps();
    let eff_max_world_bytes = config.effective_max_world_bytes();

    let steps = steps_arr.len();
    let mut state_bytes = 0usize;
    if let Some(iw) = obj.get("initial_world") {
        state_bytes += serialized_bytes(iw);
    }
    if let Some(seeds) = obj.get("seeds") {
        state_bytes += serialized_bytes(seeds);
    }
    let simulated_ports = obj
        .get("simulation")
        .and_then(Value::as_object)
        .map(|m| m.len())
        .unwrap_or(0);

    let metrics = ScenarioHygieneMetrics {
        steps,
        state_bytes,
        simulated_ports,
    };

    let mut reasons = Vec::new();
    if steps > eff_max_steps {
        reasons.push(format!("{steps} scenario steps (limit: {eff_max_steps})"));
    }
    if state_bytes > eff_max_world_bytes {
        reasons.push(format!(
            "{state_bytes} serialized state bytes (limit: {eff_max_world_bytes})"
        ));
    }

    if reasons.is_empty() {
        return ScenarioHygieneEvaluation {
            oversized: false,
            metrics,
            reasons,
            finding: None,
        };
    }

    let eff_path = if path.is_empty() {
        "tests/story.json"
    } else {
        path
    };
    let companion_hint = companion_path_hint(eff_path);
    let port_note = if simulated_ports > 0 {
        format!(
            " ({simulated_ports} simulated {})",
            if simulated_ports == 1 {
                "port"
            } else {
                "ports"
            }
        )
    } else {
        String::new()
    };
    let detail = format!(
        "Scenario \"{eff_path}\" has {}{port_note}.",
        reasons.join(" and ")
    );
    let fix = format!(
        "Split into focused companion scenarios ({companion_hint}) or adjust \"lint.scenario\" in pdd.json"
    );
    let finding = RawFinding::new(
        eff_path,
        1,
        12,
        "scenario-oversized",
        "scenario hygiene",
        "warn",
        detail,
        Some(fix),
    )
    .with_rerun("pdd lint");

    ScenarioHygieneEvaluation {
        oversized: true,
        metrics,
        reasons,
        finding: Some(finding),
    }
}

pub fn collect_scenario_hygiene_findings<F>(
    scenario_paths: &[String],
    mut read_file: F,
    config: ScenarioHygieneConfig,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    if scenario_paths.is_empty() {
        return Vec::new();
    }
    let unique_sorted: BTreeSet<&str> = scenario_paths.iter().map(String::as_str).collect();
    let mut findings = Vec::new();
    for rel_path in unique_sorted {
        if !is_candidate_scenario_json_path(rel_path, true) {
            continue;
        }
        let Some(raw) = read_file(rel_path) else {
            continue;
        };
        if raw.trim().is_empty() {
            continue;
        }
        let Ok(doc) = serde_json::from_str::<Value>(&raw) else {
            continue;
        };
        let evaluated = evaluate_scenario_hygiene(&doc, rel_path, config);
        if let Some(finding) = evaluated.into_finding() {
            findings.push(finding);
        }
    }
    findings
}

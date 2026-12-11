// Prompt: prompts/cli/prove.prompt.md

//! Base-trusted `verify.external` and `verify.perf` config, matching, and budget evaluation (#3812).

use super::{VerifyConfig, FORBIDDEN_METRIC_SEGS, MAX_VERIFY_PATHS};
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::is_canonical_repo_path;
use regex::Regex;
use serde_json::Value;
use std::collections::HashSet;

#[derive(Debug, Clone)]
pub struct VerifyExternalCheck {
    pub(super) id: String,
    pub(super) name: String,
    pub(super) kind: String,
    pub(super) when: Vec<String>,
    pub(super) matchers: Vec<GlobMatcher>,
    pub(super) run: String,
    pub(super) needs: Vec<String>,
    pub(super) timeout_ms: Option<u64>,
}

impl VerifyExternalCheck {
    pub fn id(&self) -> &str {
        &self.id
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn kind(&self) -> &str {
        &self.kind
    }
    pub fn when(&self) -> &[String] {
        &self.when
    }
    pub fn run(&self) -> &str {
        &self.run
    }
    pub fn needs(&self) -> &[String] {
        &self.needs
    }
    pub fn timeout_ms(&self) -> Option<u64> {
        self.timeout_ms
    }
    pub fn matches_files(&self, files: &[String]) -> bool {
        self.matchers.is_empty()
            || files
                .iter()
                .any(|f| self.matchers.iter().any(|m| m.matches(f)))
    }
}

#[derive(Debug, Clone)]
pub struct VerifyPerfCheck {
    pub(super) id: String,
    pub(super) name: String,
    pub(super) when: Vec<String>,
    pub(super) matchers: Vec<GlobMatcher>,
    pub(super) run: String,
    pub(super) needs: Vec<String>,
    pub(super) timeout_ms: Option<u64>,
    pub(super) metric: String,
    pub(super) max_regression_pct: f64,
    pub(super) max_absolute_ms: Option<f64>,
    pub(super) min_delta_ms: f64,
    pub(super) samples: usize,
}

impl VerifyPerfCheck {
    pub fn id(&self) -> &str {
        &self.id
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn when(&self) -> &[String] {
        &self.when
    }
    pub fn run(&self) -> &str {
        &self.run
    }
    pub fn needs(&self) -> &[String] {
        &self.needs
    }
    pub fn timeout_ms(&self) -> Option<u64> {
        self.timeout_ms
    }
    pub fn metric(&self) -> &str {
        &self.metric
    }
    pub fn max_regression_pct(&self) -> f64 {
        self.max_regression_pct
    }
    pub fn max_absolute_ms(&self) -> Option<f64> {
        self.max_absolute_ms
    }
    pub fn min_delta_ms(&self) -> f64 {
        self.min_delta_ms
    }
    pub fn samples(&self) -> usize {
        self.samples
    }
    pub fn matches_files(&self, files: &[String]) -> bool {
        self.matchers.is_empty()
            || files
                .iter()
                .any(|f| self.matchers.iter().any(|m| m.matches(f)))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct PerfMetricResult {
    ok: bool,
    value: Option<f64>,
    reason: String,
}

impl PerfMetricResult {
    pub fn ok(&self) -> bool {
        self.ok
    }
    pub fn value(&self) -> Option<f64> {
        self.value
    }
    pub fn reason(&self) -> &str {
        &self.reason
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct PerfBudgetResult {
    passed: bool,
    base_median: Option<f64>,
    head_median: Option<f64>,
    delta: Option<f64>,
    pct_change: Option<f64>,
    reason: String,
    summary: String,
}

impl PerfBudgetResult {
    pub fn passed(&self) -> bool {
        self.passed
    }
    pub fn base_median(&self) -> Option<f64> {
        self.base_median
    }
    pub fn head_median(&self) -> Option<f64> {
        self.head_median
    }
    pub fn delta(&self) -> Option<f64> {
        self.delta
    }
    pub fn pct_change(&self) -> Option<f64> {
        self.pct_change
    }
    pub fn reason(&self) -> &str {
        &self.reason
    }
    pub fn summary(&self) -> &str {
        &self.summary
    }
}

pub(super) fn parse_optional_test_paths(
    sec_obj: &serde_json::Map<String, Value>,
    source_path: &str,
    errors: &mut Vec<String>,
) -> (Vec<String>, Vec<GlobMatcher>) {
    let Some(val) = sec_obj.get("test_paths") else {
        return (Vec::new(), Vec::new());
    };
    let Some(arr) = val.as_array() else {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" must be a non-empty array of glob patterns."
        ));
        return (Vec::new(), Vec::new());
    };
    if arr.is_empty() {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" must be a non-empty array of glob patterns."
        ));
        return (Vec::new(), Vec::new());
    }
    if arr.len() > MAX_VERIFY_PATHS {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" exceeds the maximum of {MAX_VERIFY_PATHS} entries."
        ));
        return (Vec::new(), Vec::new());
    }
    let mut globs = Vec::with_capacity(arr.len());
    for entry in arr {
        let Some(raw) = entry.as_str().map(str::trim).filter(|s| !s.is_empty()) else {
            errors.push(format!(
                "{source_path}: \"verify.test_paths\" must be a non-empty array of glob patterns."
            ));
            return (Vec::new(), Vec::new());
        };
        globs.push(raw.to_string());
    }
    let compiled: Option<Vec<GlobMatcher>> =
        globs.iter().map(|g| compile_glob_matcher(g)).collect();
    let Some(matchers) = compiled else {
        errors.push(format!(
            "{source_path}: \"verify.test_paths\" contains an invalid or oversized glob."
        ));
        return (Vec::new(), Vec::new());
    };
    (globs, matchers)
}

pub(super) fn parse_optional_hook_when(
    obj: &serde_json::Map<String, Value>,
    source_path: &str,
    key_name: &str,
    id: &str,
    errors: &mut Vec<String>,
) -> Option<(Vec<String>, Vec<GlobMatcher>)> {
    let Some(val) = obj.get("when") else {
        return Some((Vec::new(), Vec::new()));
    };
    let raw_when: Option<Vec<String>> = match val {
        Value::String(s) => Some(vec![s.clone()]),
        Value::Array(a) if !a.is_empty() && a.iter().all(Value::is_string) => Some(
            a.iter()
                .filter_map(Value::as_str)
                .map(String::from)
                .collect(),
        ),
        _ => None,
    };
    let Some(when_list) = raw_when else {
        errors.push(format!(
            "{source_path}: verify.{key_name}[\"{id}\"].when must be a non-empty glob or array of globs."
        ));
        return None;
    };
    let compiled: Option<Vec<GlobMatcher>> =
        when_list.iter().map(|g| compile_glob_matcher(g)).collect();
    let Some(matchers) = compiled else {
        errors.push(format!(
            "{source_path}: verify.{key_name}[\"{id}\"].when contains an invalid or oversized glob."
        ));
        return None;
    };
    Some((when_list, matchers))
}

pub(super) fn parse_optional_hook_needs(
    obj: &serde_json::Map<String, Value>,
    source_path: &str,
    key_name: &str,
    id: &str,
    id_re: &Regex,
    errors: &mut Vec<String>,
) -> Option<Vec<String>> {
    let Some(needs_val) = obj.get("needs") else {
        return Some(Vec::new());
    };
    let raw_needs: Option<Vec<&str>> = match needs_val {
        Value::String(s) => Some(vec![s.as_str()]),
        Value::Array(a) => {
            let mut out = Vec::with_capacity(a.len());
            for entry in a {
                if let Some(st) = entry.as_str() {
                    out.push(st);
                } else {
                    errors.push(format!(
                        "{source_path}: verify.{key_name}[\"{id}\"].needs must be an array of capability identifiers."
                    ));
                    return None;
                }
            }
            Some(out)
        }
        _ => None,
    };
    let Some(list) = raw_needs.filter(|l| l.iter().all(|c| id_re.is_match(c.trim()))) else {
        errors.push(format!(
            "{source_path}: verify.{key_name}[\"{id}\"].needs must be an array of capability identifiers."
        ));
        return None;
    };
    let mut seen = HashSet::new();
    let mut needs = Vec::new();
    for c in list {
        let t = c.trim().to_string();
        if seen.insert(t.clone()) {
            needs.push(t);
        }
    }
    Some(needs)
}

pub(super) fn parse_optional_hook_timeout(
    obj: &serde_json::Map<String, Value>,
    source_path: &str,
    key_name: &str,
    id: &str,
    errors: &mut Vec<String>,
) -> Option<Option<u64>> {
    let Some(v) = obj.get("timeout_ms") else {
        return Some(None);
    };
    match v.as_i64() {
        Some(n) if (100..=1_800_000).contains(&n) && !v.is_f64() => Some(Some(n as u64)),
        _ => {
            errors.push(format!(
                "{source_path}: verify.{key_name}[\"{id}\"].timeout_ms must be an integer in 100..1800000."
            ));
            None
        }
    }
}

pub fn match_external_checks(
    config: &VerifyConfig,
    touched_files: &[String],
) -> Vec<VerifyExternalCheck> {
    let files: Vec<String> = touched_files
        .iter()
        .filter(|f| is_canonical_repo_path(f))
        .cloned()
        .collect();
    config
        .external()
        .iter()
        .filter(|r| r.matches_files(&files))
        .cloned()
        .collect()
}

pub fn match_perf_checks(config: &VerifyConfig, touched_files: &[String]) -> Vec<VerifyPerfCheck> {
    let files: Vec<String> = touched_files
        .iter()
        .filter(|f| is_canonical_repo_path(f))
        .cloned()
        .collect();
    config
        .perf()
        .iter()
        .filter(|r| r.matches_files(&files))
        .cloned()
        .collect()
}

pub fn extract_perf_metric(
    metric: &str,
    duration_ms: Option<f64>,
    stdout: &str,
) -> PerfMetricResult {
    if metric == "duration_ms" {
        return match duration_ms {
            Some(v) if v.is_finite() && v >= 0.0 => PerfMetricResult {
                ok: true,
                value: Some(v),
                reason: "ok".to_string(),
            },
            _ => PerfMetricResult {
                ok: false,
                value: None,
                reason: "missing or negative duration_ms".to_string(),
            },
        };
    }
    let Some(rest) = metric.strip_prefix("json:") else {
        return PerfMetricResult {
            ok: false,
            value: None,
            reason: format!("invalid metric field \"{metric}\""),
        };
    };
    let segs: Vec<&str> = rest.split('.').collect();
    if segs.is_empty()
        || segs
            .iter()
            .any(|s| s.is_empty() || FORBIDDEN_METRIC_SEGS.contains(s))
    {
        return PerfMetricResult {
            ok: false,
            value: None,
            reason: format!("invalid metric field \"{metric}\""),
        };
    }
    let mut last_obj: Option<Value> = None;
    for line in stdout.lines().rev() {
        let trimmed = line.trim();
        if !trimmed.starts_with('{') || !trimmed.ends_with('}') {
            continue;
        }
        if let Ok(parsed) = serde_json::from_str::<Value>(trimmed) {
            if parsed.is_object() {
                last_obj = Some(parsed);
                break;
            }
        }
    }
    let Some(root) = last_obj else {
        return PerfMetricResult {
            ok: false,
            value: None,
            reason: format!("missing JSON object line for \"{metric}\" in stdout"),
        };
    };
    let mut cur = &root;
    for seg in &segs {
        if let Some(next) = cur.as_object().and_then(|o| o.get(*seg)) {
            cur = next;
        } else {
            return PerfMetricResult {
                ok: false,
                value: None,
                reason: format!("missing field \"{metric}\" in last stdout JSON object"),
            };
        }
    }
    match cur.as_f64() {
        Some(v) if v.is_finite() && v >= 0.0 => PerfMetricResult {
            ok: true,
            value: Some(v),
            reason: "ok".to_string(),
        },
        _ => PerfMetricResult {
            ok: false,
            value: None,
            reason: format!("non-numeric or negative \"{metric}\" in last stdout JSON object"),
        },
    }
}

fn median_of(nums: &[f64]) -> f64 {
    let mut sorted = nums.to_vec();
    sorted.sort_by(|a, b| a.total_cmp(b));
    let mid = sorted.len() / 2;
    if sorted.len() % 2 == 1 {
        sorted[mid]
    } else {
        (sorted[mid - 1] + sorted[mid]) / 2.0
    }
}

pub fn evaluate_perf_budget(
    base_samples: &[f64],
    head_samples: &[f64],
    max_regression_pct: f64,
    max_absolute_ms: Option<f64>,
    min_delta_ms: f64,
    metric: &str,
) -> PerfBudgetResult {
    if !max_regression_pct.is_finite()
        || !(0.0..=500.0).contains(&max_regression_pct)
        || !min_delta_ms.is_finite()
        || min_delta_ms < 0.0
        || max_absolute_ms.is_some_and(|m| !m.is_finite() || m <= 0.0)
    {
        return PerfBudgetResult {
            passed: false,
            base_median: None,
            head_median: None,
            delta: None,
            pct_change: None,
            reason: "invalid_budget".to_string(),
            summary: "perf budget parameters invalid".to_string(),
        };
    }
    let valid_arr = |arr: &[f64]| !arr.is_empty() && arr.iter().all(|v| v.is_finite() && *v >= 0.0);
    if !valid_arr(base_samples) || !valid_arr(head_samples) {
        return PerfBudgetResult {
            passed: false,
            base_median: None,
            head_median: None,
            delta: None,
            pct_change: None,
            reason: "invalid_samples".to_string(),
            summary: "perf samples missing or non-numeric".to_string(),
        };
    }
    let base_median = median_of(base_samples);
    let head_median = median_of(head_samples);
    let delta = head_median - base_median;
    let pct_change = if base_median > 0.0 {
        (delta / base_median) * 100.0
    } else if delta > 0.0 {
        f64::INFINITY
    } else {
        0.0
    };
    let unit = if metric == "duration_ms" { "ms" } else { "" };
    let fmt = |v: f64| {
        if v.fract() == 0.0 {
            format!("{:.0}{unit}", v)
        } else {
            format!("{:.1}{unit}", v)
        }
    };
    let pct_text = if pct_change.is_finite() {
        format!(
            "{}{:.1}%",
            if pct_change >= 0.0 { "+" } else { "" },
            pct_change
        )
    } else {
        "+inf%".to_string()
    };
    if let Some(max_abs) = max_absolute_ms {
        if head_median > max_abs {
            return PerfBudgetResult {
                passed: false,
                base_median: Some(base_median),
                head_median: Some(head_median),
                delta: Some(delta),
                pct_change: Some(pct_change),
                reason: "exceeded_absolute_budget".to_string(),
                summary: format!(
                    "base={} head={} ({pct_text}, max={}): REGRESSION (exceeded absolute budget)",
                    fmt(base_median),
                    fmt(head_median),
                    fmt(max_abs),
                ),
            };
        }
    }
    let over_noise = delta > min_delta_ms;
    let over_pct = if base_median > 0.0 {
        pct_change > max_regression_pct
    } else {
        over_noise
    };
    if over_noise && over_pct {
        return PerfBudgetResult {
            passed: false,
            base_median: Some(base_median),
            head_median: Some(head_median),
            delta: Some(delta),
            pct_change: Some(pct_change),
            reason: "exceeded_regression_budget".to_string(),
            summary: format!(
                "base={} head={} ({pct_text}, budget <= +{max_regression_pct}% & delta > {}): REGRESSION",
                fmt(base_median),
                fmt(head_median),
                fmt(min_delta_ms),
            ),
        };
    }
    PerfBudgetResult {
        passed: true,
        base_median: Some(base_median),
        head_median: Some(head_median),
        delta: Some(delta),
        pct_change: Some(pct_change),
        reason: "ok".to_string(),
        summary: format!(
            "base={} head={} ({pct_text}, budget <= +{max_regression_pct}%): PASS",
            fmt(base_median),
            fmt(head_median),
        ),
    }
}

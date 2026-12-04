//! Pure-Rust port of `src/core/code-checks.mjs` (`#3650`, `#3651`, `#3777`):
//! Evaluates all 16 scenario check operators with arbitrary-precision `BigInt` exactness,
//! `$step_result` input ref substitution, strict `json_path`, and `--ports real` honest
//! `not run` handling for unbridged `world`/`calls` checks.

use super::exact_json::{
    compare_exact_numbers, exact_deep_eq, is_valid_json_pointer, parse_strict_exact_json,
    resolve_json_pointer, BigInt, ExactValue, PointerLookup,
};
use std::cmp::Ordering;
use std::collections::HashMap;

pub const SUPPORTED_CHECK_OPS: &[&str] = &[
    "equals",
    "not_equals",
    "one_of",
    "all_in",
    "contains",
    "not_contains",
    "equals_ignore_case",
    "exists",
    "count",
    "at_least",
    "at_most",
    "lt",
    "lte",
    "gt",
    "gte",
    "integer_relation",
];

const SUPPORTED_TARGETS: &[&str] = &["result", "world", "calls", "error", "input"];

#[derive(Debug, Clone)]
pub enum PriorStepOutcome {
    Result(ExactValue),
    Error(ExactValue),
    NotRun,
}

#[derive(Debug, Clone)]
pub struct StepObservation<'a> {
    pub result: Option<&'a ExactValue>,
    pub error: Option<&'a ExactValue>,
    pub has_error: bool,
    pub input: &'a ExactValue,
    pub world: Option<&'a ExactValue>,
    pub calls: Option<&'a ExactValue>,
    pub world_available: bool,
    pub calls_available: bool,
}

#[derive(Debug, Clone)]
pub struct CodeCheckResult {
    pub criterion_id: String,
    pub target: String,
    pub path: String,
    pub json_path: Option<String>,
    pub op: String,
    pub status: String,
    pub expected: ExactValue,
    pub actual: Option<ExactValue>,
    pub reason: Option<String>,
}

impl CodeCheckResult {
    pub fn to_exact_value(&self) -> ExactValue {
        let mut entries = vec![(
            "criterion_id".to_string(),
            ExactValue::String(self.criterion_id.clone()),
        )];
        if self.target != "result" {
            entries.push((
                "target".to_string(),
                ExactValue::String(self.target.clone()),
            ));
        }
        entries.push(("path".to_string(), ExactValue::String(self.path.clone())));
        if let Some(ref jp) = self.json_path {
            entries.push(("json_path".to_string(), ExactValue::String(jp.clone())));
        }
        if self.op != "equals" {
            entries.push(("op".to_string(), ExactValue::String(self.op.clone())));
        }
        entries.push((
            "status".to_string(),
            ExactValue::String(self.status.clone()),
        ));
        entries.push(("expected".to_string(), self.expected.clone()));
        if self.status != "not run" {
            if let Some(ref actual) = self.actual {
                entries.push(("actual".to_string(), actual.clone()));
            }
        }
        if let Some(ref reason) = self.reason {
            entries.push(("reason".to_string(), ExactValue::String(reason.clone())));
        }
        ExactValue::Object(entries)
    }
}

fn casefold_unicode(text: &str) -> String {
    text.replace(['ß', 'ẞ'], "ss").to_lowercase()
}

pub fn resolve_step_input_refs(
    input: &ExactValue,
    prior: &HashMap<String, PriorStepOutcome>,
) -> Result<ExactValue, String> {
    if input.is_object() && input.has_key("$step_result") {
        return Err("Root step input cannot be a $step_result reference.".to_string());
    }
    fn visit(
        node: &ExactValue,
        prior: &HashMap<String, PriorStepOutcome>,
    ) -> Result<ExactValue, String> {
        match node {
            ExactValue::Array(arr) => {
                let mut out = Vec::with_capacity(arr.len());
                for item in arr {
                    out.push(visit(item, prior)?);
                }
                Ok(ExactValue::Array(out))
            }
            ExactValue::Object(entries) => {
                if entries.len() == 1 && entries[0].0 == "$step_result" {
                    let ref_val = &entries[0].1;
                    let step_id = ref_val
                        .get("step_id")
                        .and_then(ExactValue::as_str)
                        .ok_or_else(|| "Malformed $step_result reference.".to_string())?;
                    let path = match ref_val.get("path") {
                        None => "",
                        Some(v) => v
                            .as_str()
                            .ok_or_else(|| "Malformed $step_result reference.".to_string())?,
                    };
                    if !is_valid_json_pointer(path) {
                        return Err("Malformed $step_result reference.".to_string());
                    }
                    let outcome = prior.get(step_id);
                    let Some(PriorStepOutcome::Result(prior_res)) = outcome else {
                        return Err(format!(
                            "Referenced prior step \"{step_id}\" did not produce a result."
                        ));
                    };
                    match resolve_json_pointer(prior_res, path) {
                        PointerLookup::Found(val) => Ok(val.clone()),
                        _ => Err(format!(
                            "Referenced $step_result pointer \"{path}\" is missing on step \"{step_id}\"."
                        )),
                    }
                } else {
                    let mut out = Vec::with_capacity(entries.len());
                    for (k, v) in entries {
                        out.push((k.clone(), visit(v, prior)?));
                    }
                    Ok(ExactValue::Object(out))
                }
            }
            other => Ok(other.clone()),
        }
    }
    visit(input, prior)
}

pub fn check_support_error(check: &ExactValue) -> Option<&'static str> {
    if !check.is_object() {
        return Some("A check is unsupported.");
    }
    if check.has_key("html") && !matches!(check.get("html"), Some(ExactValue::Null) | None) {
        return Some("HTML DOM checks are not supported in local code mode.");
    }
    let Some(target) = check.get("target").and_then(ExactValue::as_str) else {
        return Some("A check is unsupported.");
    };
    if !SUPPORTED_TARGETS.contains(&target) {
        return Some("A check is unsupported.");
    }
    let Some(op) = check.get("op").and_then(ExactValue::as_str) else {
        return Some("A check is unsupported.");
    };
    if !SUPPORTED_CHECK_OPS.contains(&op) {
        return Some("A check is unsupported.");
    }
    let Some(path) = check.get("path").and_then(ExactValue::as_str) else {
        return Some("A check is unsupported.");
    };
    if !is_valid_json_pointer(path) {
        return Some("A check is unsupported.");
    }
    None
}

enum TargetRead {
    Found(ExactValue),
    Missing,
    InvalidJson,
    Unavailable(String),
}

fn read_target_value(
    target: &str,
    path: &str,
    json_path: Option<&str>,
    obs: &StepObservation<'_>,
) -> TargetRead {
    let base = match target {
        "result" => {
            if obs.has_error {
                return TargetRead::Missing;
            }
            match obs.result {
                Some(v) => v,
                None => return TargetRead::Missing,
            }
        }
        "error" => {
            if !obs.has_error {
                return TargetRead::Missing;
            }
            match obs.error {
                Some(v) => v,
                None => return TargetRead::Missing,
            }
        }
        "input" => obs.input,
        "world" => {
            if !obs.world_available {
                return TargetRead::Unavailable(
                    "Real-port mode has no world snapshot bridge.".to_string(),
                );
            }
            match obs.world {
                Some(v) => v,
                None => return TargetRead::Missing,
            }
        }
        "calls" => {
            if !obs.calls_available {
                return TargetRead::Unavailable(
                    "Real-port mode does not observe resource call counts.".to_string(),
                );
            }
            match obs.calls {
                Some(v) => v,
                None => return TargetRead::Missing,
            }
        }
        other => {
            return TargetRead::Unavailable(format!("Unsupported check target \"{other}\"."));
        }
    };

    let resolved = match resolve_json_pointer(base, path) {
        PointerLookup::Found(v) => v,
        PointerLookup::Missing if target == "calls" => {
            return TargetRead::Unavailable(format!(
                "unknown call target {path}: not in the harness call list"
            ));
        }
        _ => return TargetRead::Missing,
    };

    let Some(jp) = json_path else {
        return TargetRead::Found(resolved.clone());
    };
    let Some(raw_text) = resolved.as_str() else {
        return TargetRead::InvalidJson;
    };
    let Ok(parsed) = parse_strict_exact_json(raw_text) else {
        return TargetRead::InvalidJson;
    };
    match resolve_json_pointer(&parsed, jp) {
        PointerLookup::Found(v) => TargetRead::Found(v.clone()),
        _ => TargetRead::Missing,
    }
}

struct RefSpec<'a> {
    target: &'a str,
    path: &'a str,
    json_path: Option<&'a str>,
}

fn extract_ref_spec(check: &ExactValue) -> Option<RefSpec<'_>> {
    if check.has_key("ref_target") || check.has_key("ref_path") {
        return Some(RefSpec {
            target: check
                .get("ref_target")
                .and_then(ExactValue::as_str)
                .unwrap_or(""),
            path: check
                .get("ref_path")
                .and_then(ExactValue::as_str)
                .unwrap_or(""),
            json_path: check.get("ref_json_path").and_then(ExactValue::as_str),
        });
    }
    if let Some(val) = check.get("value").filter(|v| v.is_object()) {
        if val.has_key("ref_target") || val.has_key("ref_path") {
            return Some(RefSpec {
                target: val
                    .get("ref_target")
                    .and_then(ExactValue::as_str)
                    .unwrap_or(""),
                path: val
                    .get("ref_path")
                    .and_then(ExactValue::as_str)
                    .unwrap_or(""),
                json_path: val.get("ref_json_path").and_then(ExactValue::as_str),
            });
        }
    }
    None
}

fn measure_value(val: &ExactValue, measure: &str) -> Option<ExactValue> {
    if measure == "length" {
        return match val {
            ExactValue::String(s) => {
                Some(ExactValue::Int(BigInt::from_u64(s.chars().count() as u64)))
            }
            ExactValue::Array(a) => Some(ExactValue::Int(BigInt::from_u64(a.len() as u64))),
            ExactValue::Object(o) => Some(ExactValue::Int(BigInt::from_u64(o.len() as u64))),
            _ => None,
        };
    }
    match val {
        ExactValue::Int(_) => Some(val.clone()),
        ExactValue::Float(f) if f.is_finite() => Some(val.clone()),
        _ => None,
    }
}

fn count_value(val: &ExactValue, target: &str) -> Option<ExactValue> {
    if target == "calls" {
        if let ExactValue::Object(entries) = val {
            if entries.iter().all(|(_, v)| v.as_exact_bigint().is_some()) {
                let n = entries
                    .iter()
                    .filter(|(_, v)| v.as_exact_bigint().is_some_and(|bi| bi.is_positive()))
                    .count() as u64;
                return Some(ExactValue::Int(BigInt::from_u64(n)));
            }
        }
    }
    match val {
        ExactValue::String(s) => Some(ExactValue::Int(BigInt::from_u64(s.chars().count() as u64))),
        ExactValue::Array(a) => Some(ExactValue::Int(BigInt::from_u64(a.len() as u64))),
        ExactValue::Object(o) => Some(ExactValue::Int(BigInt::from_u64(o.len() as u64))),
        _ => None,
    }
}

enum IntRelEval {
    Value(BigInt),
    Invalid,
    Unavailable(String),
}

fn eval_int_expr(expr: &ExactValue, value: &ExactValue, obs: &StepObservation<'_>) -> IntRelEval {
    if !expr.is_object() {
        return IntRelEval::Invalid;
    }
    if let Some(raw) = expr.get("integer") {
        if let Some(s) = raw.as_str() {
            return match BigInt::parse_decimal(s) {
                Some(bi) => IntRelEval::Value(bi),
                None => IntRelEval::Invalid,
            };
        }
        return match raw.as_exact_bigint() {
            Some(bi) => IntRelEval::Value(bi),
            None => IntRelEval::Invalid,
        };
    }
    if let Some(rt) = expr.get("ref_target").and_then(ExactValue::as_str) {
        let rp = expr
            .get("ref_path")
            .and_then(ExactValue::as_str)
            .unwrap_or("");
        let rjp = expr.get("ref_json_path").and_then(ExactValue::as_str);
        return match read_target_value(rt, rp, rjp, obs) {
            TargetRead::Unavailable(msg) => IntRelEval::Unavailable(msg),
            TargetRead::Found(v) => match v.as_exact_bigint() {
                Some(bi) => IntRelEval::Value(bi),
                None => IntRelEval::Invalid,
            },
            _ => IntRelEval::Invalid,
        };
    }
    if let Some(field) = expr.get("field").and_then(ExactValue::as_str) {
        return match resolve_json_pointer(value, field) {
            PointerLookup::Found(v) => match v.as_exact_bigint() {
                Some(bi) => IntRelEval::Value(bi),
                None => IntRelEval::Invalid,
            },
            _ => IntRelEval::Invalid,
        };
    }
    if let Some(sum_arr) = expr.get("sum").and_then(ExactValue::as_array) {
        let mut total = BigInt::zero();
        for child in sum_arr {
            match eval_int_expr(child, value, obs) {
                IntRelEval::Value(bi) => total = total.add_exact(&bi),
                other => return other,
            }
        }
        return IntRelEval::Value(total);
    }
    if let Some(prod_arr) = expr.get("product").and_then(ExactValue::as_array) {
        let mut total = BigInt::from_u64(1);
        for child in prod_arr {
            match eval_int_expr(child, value, obs) {
                IntRelEval::Value(bi) => total = total.mul_exact(&bi),
                other => return other,
            }
        }
        return IntRelEval::Value(total);
    }
    IntRelEval::Invalid
}

fn evaluate_integer_relation(
    value: &ExactValue,
    relation: &ExactValue,
    obs: &StepObservation<'_>,
) -> Result<bool, Option<String>> {
    let Some(cmp) = relation.get("compare").and_then(ExactValue::as_str) else {
        return Ok(false);
    };
    if !matches!(cmp, "eq" | "le" | "ge") {
        return Ok(false);
    }
    let Some(left_expr) = relation.get("left") else {
        return Ok(false);
    };
    let Some(right_expr) = relation.get("right") else {
        return Ok(false);
    };
    let left = match eval_int_expr(left_expr, value, obs) {
        IntRelEval::Value(bi) => bi,
        IntRelEval::Unavailable(reason) => return Err(Some(reason)),
        IntRelEval::Invalid => return Ok(false),
    };
    let right = match eval_int_expr(right_expr, value, obs) {
        IntRelEval::Value(bi) => bi,
        IntRelEval::Unavailable(reason) => return Err(Some(reason)),
        IntRelEval::Invalid => return Ok(false),
    };
    let passed = match cmp {
        "eq" => left == right,
        "le" => left <= right,
        "ge" => left >= right,
        _ => false,
    };
    Ok(passed)
}

fn build_result(
    check: &ExactValue,
    status: &str,
    expected: ExactValue,
    actual: Option<ExactValue>,
    reason: Option<String>,
) -> CodeCheckResult {
    CodeCheckResult {
        criterion_id: check
            .get("criterion_id")
            .and_then(ExactValue::as_str)
            .unwrap_or("")
            .to_string(),
        target: check
            .get("target")
            .and_then(ExactValue::as_str)
            .unwrap_or("result")
            .to_string(),
        path: check
            .get("path")
            .and_then(ExactValue::as_str)
            .unwrap_or("")
            .to_string(),
        json_path: check
            .get("json_path")
            .and_then(ExactValue::as_str)
            .map(String::from),
        op: check
            .get("op")
            .and_then(ExactValue::as_str)
            .unwrap_or("equals")
            .to_string(),
        status: status.to_string(),
        expected,
        actual,
        reason,
    }
}

pub fn evaluate_code_check(check: &ExactValue, obs: &StepObservation<'_>) -> CodeCheckResult {
    evaluate_check(check, obs, false)
}

pub(super) fn evaluate_door_check(
    check: &ExactValue,
    obs: &StepObservation<'_>,
) -> CodeCheckResult {
    evaluate_check(check, obs, true)
}

fn contains(
    value: &ExactValue,
    expected: &ExactValue,
    collections: bool,
    negated: bool,
) -> Option<bool> {
    match value {
        ExactValue::String(value) => Some(value.contains(expected.as_str()?)),
        ExactValue::Array(items) if collections => {
            Some(items.iter().any(|item| exact_deep_eq(item, expected)))
        }
        ExactValue::Object(_) if collections && !negated => Some(value.has_key(expected.as_str()?)),
        _ => None,
    }
}

fn evaluate_check(
    check: &ExactValue,
    obs: &StepObservation<'_>,
    collections: bool,
) -> CodeCheckResult {
    let raw_expected = check.get("value").cloned().unwrap_or(ExactValue::Null);
    if let Some(reason) = check_support_error(check) {
        return build_result(
            check,
            "not run",
            raw_expected,
            None,
            Some(reason.to_string()),
        );
    }

    let target = check
        .get("target")
        .and_then(ExactValue::as_str)
        .unwrap_or("result");
    let path = check.get("path").and_then(ExactValue::as_str).unwrap_or("");
    let json_path = check.get("json_path").and_then(ExactValue::as_str);
    let op = check.get("op").and_then(ExactValue::as_str).unwrap_or("");

    let resolved = read_target_value(target, path, json_path, obs);
    if let TargetRead::Unavailable(reason) = resolved {
        return build_result(check, "not run", raw_expected, None, Some(reason));
    }

    let ref_spec = extract_ref_spec(check);
    let mut expected = if op == "exists" && !check.has_key("value") {
        ExactValue::Bool(true)
    } else {
        raw_expected
    };
    let mut ref_found = true;
    if let Some(ref rs) = ref_spec {
        if op != "integer_relation" {
            match read_target_value(rs.target, rs.path, rs.json_path, obs) {
                TargetRead::Unavailable(reason) => {
                    return build_result(check, "not run", expected, None, Some(reason));
                }
                TargetRead::Found(v) => expected = v,
                _ => ref_found = false,
            }
        }
    }

    let (present, invalid_json, value) = match resolved {
        TargetRead::Found(v) => (true, false, Some(v)),
        TargetRead::InvalidJson => (false, true, None),
        TargetRead::Missing => (false, false, None),
        TargetRead::Unavailable(_) => unreachable!(),
    };
    let missing_actual = || {
        if invalid_json {
            ExactValue::Object(vec![("invalid_json".to_string(), ExactValue::Bool(true))])
        } else {
            ExactValue::Object(vec![("missing".to_string(), ExactValue::Bool(true))])
        }
    };

    match op {
        "exists" => {
            let want = expected.truthy();
            let passed = !invalid_json && present == want;
            let actual = if invalid_json {
                ExactValue::Object(vec![("invalid_json".to_string(), ExactValue::Bool(true))])
            } else {
                ExactValue::Bool(present)
            };
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                ExactValue::Bool(want),
                Some(actual),
                None,
            )
        }
        "equals" => {
            let passed =
                present && ref_found && value.as_ref().is_some_and(|v| exact_deep_eq(v, &expected));
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        "not_equals" => {
            let passed = present
                && ref_found
                && value.as_ref().is_some_and(|v| !exact_deep_eq(v, &expected));
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        "one_of" => {
            let passed = present
                && value.as_ref().is_some_and(|v| {
                    expected
                        .as_array()
                        .is_some_and(|arr| arr.iter().any(|item| exact_deep_eq(v, item)))
                });
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        "all_in" => {
            let passed = present
                && value
                    .as_ref()
                    .and_then(ExactValue::as_array)
                    .is_some_and(|arr| {
                        expected.as_array().is_some_and(|allowed| {
                            arr.iter()
                                .all(|item| allowed.iter().any(|a| exact_deep_eq(item, a)))
                        })
                    });
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        "contains" | "not_contains" => {
            let negated = op == "not_contains";
            let passed = ref_found
                && value
                    .as_ref()
                    .and_then(|value| contains(value, &expected, collections, negated))
                    .is_some_and(|matched| matched != negated);
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        "equals_ignore_case" => {
            let passed = present
                && ref_found
                && value
                    .as_ref()
                    .and_then(ExactValue::as_str)
                    .zip(expected.as_str())
                    .is_some_and(|(v, e)| casefold_unicode(v) == casefold_unicode(e));
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        "count" => {
            let counted = value.as_ref().and_then(|v| count_value(v, target));
            let passed = counted.as_ref().is_some_and(|c| {
                expected.as_exact_bigint().is_some()
                    && compare_exact_numbers(c, &expected) == Some(Ordering::Equal)
            });
            let actual = counted.or(value).unwrap_or_else(missing_actual);
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(actual),
                None,
            )
        }
        "at_least" | "at_most" | "lt" | "lte" | "gt" | "gte" => {
            let measure = check
                .get("measure")
                .and_then(ExactValue::as_str)
                .unwrap_or("value");
            let measured = value.as_ref().and_then(|v| measure_value(v, measure));
            let bound = if ref_found {
                if measure == "length" && ref_spec.is_some() {
                    measure_value(&expected, "length")
                } else {
                    Some(expected.clone())
                }
            } else {
                None
            };
            let cmp = measured
                .as_ref()
                .zip(bound.as_ref())
                .and_then(|(m, b)| compare_exact_numbers(m, b));
            let passed = cmp.is_some_and(|ord| match op {
                "at_least" | "gte" => ord != Ordering::Less,
                "at_most" | "lte" => ord != Ordering::Greater,
                "gt" => ord == Ordering::Greater,
                "lt" => ord == Ordering::Less,
                _ => false,
            });
            let actual = measured.or(value).unwrap_or_else(missing_actual);
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(actual),
                None,
            )
        }
        "integer_relation" => {
            let Some(val) = value else {
                return build_result(check, "failed", expected, Some(missing_actual()), None);
            };
            match evaluate_integer_relation(&val, &expected, obs) {
                Ok(passed) => build_result(
                    check,
                    if passed { "passed" } else { "failed" },
                    expected,
                    Some(val),
                    None,
                ),
                Err(reason) => build_result(check, "not run", expected, None, reason),
            }
        }
        _ => build_result(
            check,
            "not run",
            expected,
            None,
            Some("A check is unsupported.".to_string()),
        ),
    }
}

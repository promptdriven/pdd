// Prompt: prompts/cli/code-checks.prompt.md

//! Canonical 16-operator check evaluator (`CheckOp`, `evaluate_code_check`) and
//! 3-state static world-check evaluator (`StaticVerdict`, `evaluate_world_check_static`)
//! shared by both `pdd-runtime` and offline `pdd-lint`.

use super::exact_json::{
    compare_exact_numbers, exact_deep_eq, is_valid_json_pointer, parse_strict_exact_json,
    resolve_json_pointer, BigInt, ExactValue, PointerLookup,
};
use std::cmp::Ordering;
use std::collections::HashMap;

macro_rules! define_check_ops {
    ($( $variant:ident => $name:literal ),+ $(,)?) => {
        /// All 16 canonical check operators admitted by the scenario compiler and evaluator.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum CheckOp {
            $( $variant, )+
        }

        impl CheckOp {
            pub const ALL: &'static [CheckOp] = &[
                $( CheckOp::$variant, )+
            ];

            pub fn from_canonical(op: &str) -> Option<Self> {
                match op {
                    $( $name => Some(Self::$variant), )+
                    _ => None,
                }
            }

            pub const fn as_str(self) -> &'static str {
                match self {
                    $( Self::$variant => $name, )+
                }
            }
        }

        pub const SUPPORTED_CHECK_OPS: &[&str] = &[
            $( $name, )+
        ];
    };
}

define_check_ops! {
    Equals => "equals",
    NotEquals => "not_equals",
    OneOf => "one_of",
    AllIn => "all_in",
    Contains => "contains",
    NotContains => "not_contains",
    EqualsIgnoreCase => "equals_ignore_case",
    Exists => "exists",
    Count => "count",
    AtLeast => "at_least",
    AtMost => "at_most",
    Lt => "lt",
    Lte => "lte",
    Gt => "gt",
    Gte => "gte",
    IntegerRelation => "integer_relation",
}

const SUPPORTED_TARGETS: &[&str] = &["result", "world", "calls", "error", "input"];

/// Decode a valid RFC 6901 JSON Pointer into unescaped path tokens.
/// Returns `Some(vec![])` for `""` (document root), `Some(vec![""])` for `"/"`,
/// and `None` for invalid pointers.
pub fn pointer_tokens(ptr: &str) -> Option<Vec<String>> {
    if !is_valid_json_pointer(ptr) {
        return None;
    }
    if ptr.is_empty() {
        return Some(Vec::new());
    }
    Some(
        ptr[1..]
            .split('/')
            .map(|seg| seg.replace("~1", "/").replace("~0", "~"))
            .collect(),
    )
}

/// Encode a single top-level JSON object key as a canonical RFC 6901 pointer (`"/<escaped>"`).
pub fn encode_root_key_pointer(key: &str) -> String {
    let escaped = key.replace('~', "~0").replace('/', "~1");
    format!("/{escaped}")
}

/// True when two valid RFC 6901 JSON Pointers refer to the same location or one is an
/// ancestor of the other (bidirectional overlap using decoded tokens).
///
/// - `""` (root) overlaps every valid pointer.
/// - `"/"` (empty-string top-level key) does NOT overlap `"/account"`.
/// - `"/a/"` does NOT overlap `"/a/b"`.
/// - `"/account/balance"` overlaps `"/account"` and `""` (descendant write affects ancestor read).
/// - `"/a~1b"` overlaps `"/a~1b/id"` and does NOT overlap `"/a/b"`.
pub fn pointers_overlap(a: &str, b: &str) -> bool {
    let (Some(ta), Some(tb)) = (pointer_tokens(a), pointer_tokens(b)) else {
        return false;
    };
    ta.iter().zip(tb.iter()).all(|(x, y)| x == y)
}

/// True when `ptr` addresses `/clock` or a descendant of `/clock`.
pub fn pointer_is_clock(ptr: &str) -> bool {
    pointer_tokens(ptr).is_some_and(|toks| toks.first().map(String::as_str) == Some("clock"))
}

/// True when `val` contains any dynamic `$step_result` or `$step` marker.
pub fn exact_contains_step_ref(val: &ExactValue) -> bool {
    match val {
        ExactValue::Array(arr) => arr.iter().any(exact_contains_step_ref),
        ExactValue::Object(entries) => {
            if entries
                .iter()
                .any(|(k, _)| k == "$step_result" || k == "$step")
            {
                return true;
            }
            entries.iter().any(|(_, v)| exact_contains_step_ref(v))
        }
        _ => false,
    }
}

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

mod casefold;
use casefold::casefold_unicode;

/// Return true if `value` contains any unresolved external or local seed marker
/// (`$seed`, `$use`, `$from`, or seed/step `$ref`) anywhere in its tree.
pub fn exact_contains_unresolved_seed(value: &ExactValue) -> bool {
    match value {
        ExactValue::Object(entries) => entries.iter().any(|(k, v)| {
            matches!(k.as_str(), "$seed" | "$use" | "$from")
                || (k == "$ref"
                    && v.as_str()
                        .is_some_and(|s| s.starts_with("$seed.") || s.starts_with("step:")))
                || exact_contains_unresolved_seed(v)
        }),
        ExactValue::Array(arr) => arr.iter().any(exact_contains_unresolved_seed),
        _ => false,
    }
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
    if CheckOp::from_canonical(op).is_none() {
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
    malformed: bool,
}

fn extract_ref_from_obj(obj: &ExactValue, allow_orphan_json_path: bool) -> Option<RefSpec<'_>> {
    let has_t = obj.has_key("ref_target");
    let has_p = obj.has_key("ref_path");
    let jp_val = obj
        .get("ref_json_path")
        .filter(|v| !matches!(v, ExactValue::Null));
    let has_jp = jp_val.is_some();
    if !has_t && !has_p && !(allow_orphan_json_path && has_jp) {
        return None;
    }
    let t_str = obj.get("ref_target").and_then(ExactValue::as_str);
    let p_str = obj.get("ref_path").and_then(ExactValue::as_str);
    let jp_str = jp_val.and_then(ExactValue::as_str);
    let malformed = (has_t && t_str.is_none())
        || (has_p && p_str.is_none())
        || (has_jp && jp_str.is_none())
        || (has_jp && !has_t && !has_p);
    Some(RefSpec {
        target: t_str.unwrap_or(""),
        path: p_str.unwrap_or(""),
        json_path: jp_str,
        malformed,
    })
}

fn extract_ref_spec(check: &ExactValue) -> Option<RefSpec<'_>> {
    if let Some(rs) = extract_ref_from_obj(check, true) {
        return Some(rs);
    }
    // Inside `check.value`, only treat an object as a reference when it carries `ref_target`
    // or `ref_path` so literal JSON objects like `{"ref_json_path":"/meta","name":"x"}` are
    // never mistaken for malformed references.
    if let Some(val) = check.get("value").filter(|v| v.is_object()) {
        if let Some(rs) = extract_ref_from_obj(val, false) {
            return Some(rs);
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

fn eval_int_expr(
    expr: &ExactValue,
    value: Option<&ExactValue>,
    obs: &StepObservation<'_>,
) -> IntRelEval {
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
        let Some(base) = value else {
            return IntRelEval::Invalid;
        };
        return match resolve_json_pointer(base, field) {
            PointerLookup::Found(v) => match v.as_exact_bigint() {
                Some(bi) => IntRelEval::Value(bi),
                None => IntRelEval::Invalid,
            },
            _ => IntRelEval::Invalid,
        };
    }
    if let Some(sum_arr) = expr.get("sum").and_then(ExactValue::as_array) {
        let mut total = BigInt::zero();
        let mut had_invalid = false;
        for child in sum_arr {
            match eval_int_expr(child, value, obs) {
                IntRelEval::Value(bi) => {
                    if !had_invalid {
                        total = total.add_exact(&bi);
                    }
                }
                IntRelEval::Unavailable(reason) => return IntRelEval::Unavailable(reason),
                IntRelEval::Invalid => had_invalid = true,
            }
        }
        return if had_invalid {
            IntRelEval::Invalid
        } else {
            IntRelEval::Value(total)
        };
    }
    if let Some(prod_arr) = expr.get("product").and_then(ExactValue::as_array) {
        let mut total = BigInt::from_u64(1);
        let mut had_invalid = false;
        for child in prod_arr {
            match eval_int_expr(child, value, obs) {
                IntRelEval::Value(bi) => {
                    if !had_invalid {
                        total = total.mul_exact(&bi);
                    }
                }
                IntRelEval::Unavailable(reason) => return IntRelEval::Unavailable(reason),
                IntRelEval::Invalid => had_invalid = true,
            }
        }
        return if had_invalid {
            IntRelEval::Invalid
        } else {
            IntRelEval::Value(total)
        };
    }
    IntRelEval::Invalid
}

fn evaluate_integer_relation(
    value: Option<&ExactValue>,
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
    let left_eval = eval_int_expr(left_expr, value, obs);
    let right_eval = eval_int_expr(right_expr, value, obs);
    if let IntRelEval::Unavailable(reason) = left_eval {
        return Err(Some(reason));
    }
    if let IntRelEval::Unavailable(reason) = right_eval {
        return Err(Some(reason));
    }
    if value.is_none() {
        return Ok(false);
    }
    let (IntRelEval::Value(left), IntRelEval::Value(right)) = (left_eval, right_eval) else {
        return Ok(false);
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
    let op_str = check.get("op").and_then(ExactValue::as_str).unwrap_or("");
    let Some(op) = CheckOp::from_canonical(op_str) else {
        return build_result(
            check,
            "not run",
            raw_expected,
            None,
            Some("A check is unsupported.".to_string()),
        );
    };

    let resolved = read_target_value(target, path, json_path, obs);
    if let TargetRead::Unavailable(reason) = resolved {
        return build_result(check, "not run", raw_expected, None, Some(reason));
    }

    let ref_spec = extract_ref_spec(check);
    let mut expected = if op == CheckOp::Exists && !check.has_key("value") {
        ExactValue::Bool(true)
    } else {
        raw_expected
    };
    let mut ref_found = true;
    if let Some(ref rs) = ref_spec {
        if op != CheckOp::IntegerRelation {
            if rs.malformed {
                ref_found = false;
            } else {
                match read_target_value(rs.target, rs.path, rs.json_path, obs) {
                    TargetRead::Unavailable(reason) => {
                        return build_result(check, "not run", expected, None, Some(reason));
                    }
                    TargetRead::Found(v) => expected = v,
                    _ => ref_found = false,
                }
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
        CheckOp::Exists => {
            let want = expected.truthy();
            let passed = ref_found && !invalid_json && present == want;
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
        CheckOp::Equals => {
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
        CheckOp::NotEquals => {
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
        CheckOp::OneOf => {
            let passed = present
                && ref_found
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
        CheckOp::AllIn => {
            let passed = present
                && ref_found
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
        CheckOp::Contains => {
            let passed = present
                && ref_found
                && value
                    .as_ref()
                    .and_then(ExactValue::as_str)
                    .zip(expected.as_str())
                    .is_some_and(|(v, e)| v.contains(e));
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        CheckOp::NotContains => {
            let passed = present
                && ref_found
                && value
                    .as_ref()
                    .and_then(ExactValue::as_str)
                    .zip(expected.as_str())
                    .is_some_and(|(v, e)| !v.contains(e));
            build_result(
                check,
                if passed { "passed" } else { "failed" },
                expected,
                Some(value.unwrap_or_else(missing_actual)),
                None,
            )
        }
        CheckOp::EqualsIgnoreCase => {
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
        CheckOp::Count => {
            let counted = value.as_ref().and_then(|v| count_value(v, target));
            let passed = ref_found
                && counted.as_ref().is_some_and(|c| {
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
        CheckOp::AtLeast
        | CheckOp::AtMost
        | CheckOp::Lt
        | CheckOp::Lte
        | CheckOp::Gt
        | CheckOp::Gte => {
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
                CheckOp::AtLeast | CheckOp::Gte => ord != Ordering::Less,
                CheckOp::AtMost | CheckOp::Lte => ord != Ordering::Greater,
                CheckOp::Gt => ord == Ordering::Greater,
                CheckOp::Lt => ord == Ordering::Less,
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
        CheckOp::IntegerRelation => {
            match evaluate_integer_relation(value.as_ref(), &expected, obs) {
                Ok(passed) => build_result(
                    check,
                    if passed { "passed" } else { "failed" },
                    expected,
                    Some(value.unwrap_or_else(missing_actual)),
                    None,
                ),
                Err(reason) => build_result(check, "not run", expected, None, reason),
            }
        }
    }
}

/// Three-state offline static verdict for evaluating a compiled world check against an
/// unchanged `initial_world` snapshot.
#[derive(Debug, Clone)]
pub enum StaticVerdict {
    /// The assertion already passes against the unchanged world snapshot.
    Holds,
    /// The assertion conclusively fails against the unchanged world snapshot.
    CannotHold { actual: ExactValue },
    /// Static evidence is incomplete or depends on runtime-only values; fail open.
    Unknown,
}

impl PartialEq for StaticVerdict {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Holds, Self::Holds) | (Self::Unknown, Self::Unknown) => true,
            (Self::CannotHold { actual: a }, Self::CannotHold { actual: b }) => exact_deep_eq(a, b),
            _ => false,
        }
    }
}

/// World-observation dependencies extracted from a compiled check.
#[derive(Debug, Clone, Default)]
pub struct WorldCheckDeps {
    pub world_pointers: Vec<String>,
    pub reads_clock: bool,
    pub has_unknown_ref: bool,
}

fn is_canonical_i64_literal(s: &str) -> bool {
    if s == "0" {
        return true;
    }
    let digits = s.strip_prefix('-').unwrap_or(s);
    let mut chars = digits.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !('1'..='9').contains(&first) || !chars.all(|c| c.is_ascii_digit()) {
        return false;
    }
    s.parse::<i64>().is_ok()
}

fn combine_pointer(base_path: &str, field_ptr: &str) -> String {
    if base_path.is_empty() {
        field_ptr.to_string()
    } else {
        format!("{base_path}{field_ptr}")
    }
}

fn collect_int_expr_world_deps(
    expr: &ExactValue,
    base_path: &str,
    step_input: Option<&ExactValue>,
    deps: &mut WorldCheckDeps,
    depth: usize,
    nodes: &mut usize,
) -> bool {
    if depth > 8 || *nodes >= 64 {
        deps.has_unknown_ref = true;
        return false;
    }
    *nodes += 1;
    let Some(entries) = expr.as_object() else {
        return false;
    };
    if entries.len() == 1 {
        let (k, v) = &entries[0];
        match k.as_str() {
            "field" => {
                let Some(fp) = v.as_str() else {
                    return false;
                };
                if !fp.starts_with('/') || !is_valid_json_pointer(fp) {
                    return false;
                }
                let combined = combine_pointer(base_path, fp);
                if pointer_is_clock(&combined) {
                    deps.reads_clock = true;
                }
                if !base_path.is_empty() || !combined.is_empty() {
                    deps.world_pointers.push(combined);
                }
                return true;
            }
            "integer" => {
                return v.as_str().is_some_and(is_canonical_i64_literal);
            }
            "sum" | "product" => {
                let Some(arr) = v.as_array() else {
                    return false;
                };
                if !(2..=8).contains(&arr.len()) {
                    return false;
                }
                for child in arr {
                    if !collect_int_expr_world_deps(
                        child,
                        base_path,
                        step_input,
                        deps,
                        depth + 1,
                        nodes,
                    ) {
                        return false;
                    }
                }
                return true;
            }
            _ => return false,
        }
    }
    if entries.len() == 2 && expr.has_key("ref_target") && expr.has_key("ref_path") {
        let Some(rt) = expr.get("ref_target").and_then(ExactValue::as_str) else {
            return false;
        };
        let Some(rp) = expr.get("ref_path").and_then(ExactValue::as_str) else {
            return false;
        };
        if !is_valid_json_pointer(rp) {
            return false;
        }
        match rt {
            "world" => {
                if pointer_is_clock(rp) || rp.is_empty() {
                    deps.reads_clock = true;
                }
                deps.world_pointers.push(rp.to_string());
                return true;
            }
            "input" => {
                if step_input.is_some_and(|inp| {
                    !exact_contains_step_ref(inp) && !exact_contains_unresolved_seed(inp)
                }) {
                    return true;
                }
                deps.has_unknown_ref = true;
                return false;
            }
            "result" => {
                deps.has_unknown_ref = true;
                return false;
            }
            _ => return false,
        }
    }
    false
}

/// Non-short-circuiting traversal collecting ALL world references inside an `integer_relation`
/// expression (even alongside `input`/`result` references) so seed-usage analysis never drops
/// world pointers after a non-world sibling.
fn collect_int_expr_all_world_refs(
    expr: &ExactValue,
    world_base_path: Option<&str>,
    out: &mut Vec<String>,
    depth: usize,
    nodes: &mut usize,
) {
    if depth > 8 || *nodes >= 64 {
        return;
    }
    *nodes += 1;
    if !expr.is_object() {
        return;
    }
    if let Some(bp) = world_base_path {
        if let Some(fp) = expr.get("field").and_then(ExactValue::as_str) {
            if fp.starts_with('/') && is_valid_json_pointer(fp) {
                out.push(combine_pointer(bp, fp));
            }
        }
    }
    if expr.get("ref_target").and_then(ExactValue::as_str) == Some("world") {
        if let Some(rp) = expr.get("ref_path").and_then(ExactValue::as_str) {
            if is_valid_json_pointer(rp) {
                out.push(rp.to_string());
            }
        }
    }
    for key in ["sum", "product"] {
        if let Some(arr) = expr.get(key).and_then(ExactValue::as_array) {
            for child in arr {
                collect_int_expr_all_world_refs(child, world_base_path, out, depth + 1, nodes);
            }
        }
    }
}

/// Extract all world pointer dependencies of any compiled check (including `ref_target: "world"`
/// on non-world checks and nested `integer_relation` references).
pub fn collect_check_world_pointers(check: &ExactValue) -> Vec<String> {
    let mut out = Vec::new();
    let target = check
        .get("target")
        .and_then(ExactValue::as_str)
        .unwrap_or("result");
    let base_path = check
        .get("path")
        .and_then(ExactValue::as_str)
        .filter(|p| is_valid_json_pointer(p))
        .unwrap_or("");
    if target == "world" {
        if let Some(path) = check.get("path").and_then(ExactValue::as_str) {
            if is_valid_json_pointer(path) {
                out.push(path.to_string());
            }
        }
    }
    if let Some(rs) = extract_ref_spec(check) {
        if rs.target == "world" && is_valid_json_pointer(rs.path) {
            out.push(rs.path.to_string());
        }
    }
    if check.get("op").and_then(ExactValue::as_str) == Some("integer_relation") {
        if let Some(rel) = check.get("value") {
            let bp = (target == "world").then_some(base_path);
            let mut nodes = 0usize;
            if let Some(left) = rel.get("left") {
                collect_int_expr_all_world_refs(left, bp, &mut out, 1, &mut nodes);
            }
            if let Some(right) = rel.get("right") {
                collect_int_expr_all_world_refs(right, bp, &mut out, 1, &mut nodes);
            }
        }
    }
    out
}

fn literal_operand_valid_for_op(op: CheckOp, check: &ExactValue) -> bool {
    if let Some(v) = check.get("value") {
        if exact_contains_step_ref(v) || exact_contains_unresolved_seed(v) {
            return false;
        }
    }
    match op {
        CheckOp::Equals | CheckOp::NotEquals => check.has_key("value"),
        CheckOp::Exists => match check.get("value") {
            None => true,
            Some(ExactValue::Bool(_)) => true,
            Some(_) => false,
        },
        CheckOp::OneOf | CheckOp::AllIn => {
            matches!(check.get("value"), Some(ExactValue::Array(_)))
        }
        CheckOp::Contains | CheckOp::NotContains | CheckOp::EqualsIgnoreCase => {
            matches!(check.get("value"), Some(ExactValue::String(_)))
        }
        CheckOp::Count => check
            .get("value")
            .and_then(ExactValue::as_exact_bigint)
            .is_some_and(|bi| bi.is_zero() || bi.is_positive()),
        CheckOp::AtLeast
        | CheckOp::AtMost
        | CheckOp::Lt
        | CheckOp::Lte
        | CheckOp::Gt
        | CheckOp::Gte => {
            matches!(
                check.get("value"),
                Some(ExactValue::Int(_)) | Some(ExactValue::Float(_))
            ) && !matches!(check.get("value"), Some(ExactValue::Float(f)) if !f.is_finite())
        }
        CheckOp::IntegerRelation => check.get("value").is_some_and(ExactValue::is_object),
    }
}

/// Extract static dependency facts for a compiled `target == "world"` check.
/// Returns `None` if the check is not a valid `world` check or has invalid operand shapes.
pub fn collect_world_check_dependencies(
    check: &ExactValue,
    step_input: Option<&ExactValue>,
) -> Option<WorldCheckDeps> {
    if check.get("target").and_then(ExactValue::as_str) != Some("world") {
        return None;
    }
    let path = check.get("path").and_then(ExactValue::as_str)?;
    if !is_valid_json_pointer(path) {
        return None;
    }
    let op = CheckOp::from_canonical(check.get("op").and_then(ExactValue::as_str)?)?;
    let json_path = match check.get("json_path") {
        None | Some(ExactValue::Null) => None,
        Some(v) => {
            let jp = v.as_str()?;
            if !is_valid_json_pointer(jp) {
                return None;
            }
            Some(jp)
        }
    };
    if let Some(measure) = check
        .get("measure")
        .filter(|v| !matches!(v, ExactValue::Null))
    {
        if !matches!(measure.as_str(), Some("value" | "length")) {
            return None;
        }
    }

    let mut deps = WorldCheckDeps::default();
    if pointer_is_clock(path) {
        deps.reads_clock = true;
    }
    if path.is_empty() {
        if let Some(jp) = json_path {
            if pointer_is_clock(jp) {
                deps.reads_clock = true;
            }
        } else if op != CheckOp::IntegerRelation {
            // Whole-world root read observes `/clock` (either seeded or runtime-populated).
            deps.reads_clock = true;
        }
    }
    deps.world_pointers.push(path.to_string());

    if let Some(rs) = extract_ref_spec(check) {
        if rs.malformed || matches!(op, CheckOp::IntegerRelation | CheckOp::Exists) {
            return None;
        }
        if !SUPPORTED_TARGETS.contains(&rs.target) || !is_valid_json_pointer(rs.path) {
            return None;
        }
        if let Some(rjp) = rs.json_path {
            if !is_valid_json_pointer(rjp) {
                return None;
            }
        }
        match rs.target {
            "world" => {
                if pointer_is_clock(rs.path)
                    || (rs.path.is_empty() && rs.json_path.is_none_or(pointer_is_clock))
                {
                    deps.reads_clock = true;
                }
                deps.world_pointers.push(rs.path.to_string());
            }
            "input" => {
                if !step_input.is_some_and(|inp| {
                    !exact_contains_step_ref(inp) && !exact_contains_unresolved_seed(inp)
                }) {
                    deps.has_unknown_ref = true;
                }
            }
            _ => {
                deps.has_unknown_ref = true;
            }
        }
    } else if !literal_operand_valid_for_op(op, check) {
        return None;
    }

    if op == CheckOp::IntegerRelation {
        let rel = check.get("value")?;
        let rel_entries = rel.as_object()?;
        if rel_entries.len() != 3 {
            return None;
        }
        let cmp = rel.get("compare").and_then(ExactValue::as_str)?;
        if !matches!(cmp, "eq" | "le" | "ge") {
            return None;
        }
        let left = rel.get("left")?;
        let right = rel.get("right")?;
        let mut nodes = 0usize;
        if !collect_int_expr_world_deps(left, path, step_input, &mut deps, 1, &mut nodes)
            || !collect_int_expr_world_deps(right, path, step_input, &mut deps, 1, &mut nodes)
        {
            return None;
        }
    }

    Some(deps)
}

fn int_expr_hits_string_leaf(
    expr: &ExactValue,
    base_val: Option<&ExactValue>,
    initial_world: &ExactValue,
    step_input: Option<&ExactValue>,
    depth: usize,
) -> bool {
    if depth > 8 {
        return false;
    }
    if let Some(fp) = expr.get("field").and_then(ExactValue::as_str) {
        if let Some(bv) = base_val {
            if matches!(
                resolve_json_pointer(bv, fp),
                PointerLookup::Found(ExactValue::String(_))
            ) {
                return true;
            }
        }
    }
    if let (Some(rt), Some(rp)) = (
        expr.get("ref_target").and_then(ExactValue::as_str),
        expr.get("ref_path").and_then(ExactValue::as_str),
    ) {
        let src = match rt {
            "world" => Some(initial_world),
            "input" => step_input,
            _ => None,
        };
        if let Some(root_val) = src {
            if matches!(
                resolve_json_pointer(root_val, rp),
                PointerLookup::Found(ExactValue::String(_))
            ) {
                return true;
            }
        }
    }
    for key in ["sum", "product"] {
        if let Some(arr) = expr.get(key).and_then(ExactValue::as_array) {
            if arr.iter().any(|c| {
                int_expr_hits_string_leaf(c, base_val, initial_world, step_input, depth + 1)
            }) {
                return true;
            }
        }
    }
    false
}

/// Evaluate a compiled `target == "world"` check statically against an unchanged
/// `initial_world` snapshot, returning `Holds`, `CannotHold`, or `Unknown`.
/// Always returns `Unknown` when the world contains unresolved seed/step markers,
/// when dynamic/non-world references (`result`, `error`, `calls`, or step `input` containing
/// `$step_result`/`$seed` markers; fully resolved literal step `input` refs are evaluated
/// statically) or `/clock` are involved, when `contains`/`not_contains` inspects a non-string
/// value, or when `integer_relation` hits a string leaf.
pub fn evaluate_world_check_static(
    check: &ExactValue,
    initial_world: &ExactValue,
    step_input: Option<&ExactValue>,
) -> StaticVerdict {
    if exact_contains_unresolved_seed(initial_world) || exact_contains_step_ref(initial_world) {
        return StaticVerdict::Unknown;
    }
    let Some(deps) = collect_world_check_dependencies(check, step_input) else {
        return StaticVerdict::Unknown;
    };
    if deps.reads_clock || deps.has_unknown_ref {
        return StaticVerdict::Unknown;
    }

    // Per `prompts/cli/code-checks.prompt.md`, local compiled `evaluate_code_check` accepts
    // strings only for `contains` and `not_contains`, whereas hosted Prompt Space `grade_check`
    // and `agent-judge.mjs` also accept arrays/objects (and missing/empty containers for
    // `not_contains`). Offline `evaluate_world_check_static` therefore fails open (`Unknown`)
    // whenever the resolved unchanged world value is not a plain string so Prompt Space
    // scenarios never receive false `CannotHold` warnings against hosted semantics.
    let op = check
        .get("op")
        .and_then(ExactValue::as_str)
        .and_then(CheckOp::from_canonical);
    if matches!(op, Some(CheckOp::Contains | CheckOp::NotContains)) {
        let path = check.get("path").and_then(ExactValue::as_str).unwrap_or("");
        let jp = check.get("json_path").and_then(ExactValue::as_str);
        let resolved = match resolve_json_pointer(initial_world, path) {
            PointerLookup::Found(v) => match jp {
                Some(inner) => match v.as_str().and_then(|s| parse_strict_exact_json(s).ok()) {
                    Some(parsed) => match resolve_json_pointer(&parsed, inner) {
                        PointerLookup::Found(iv) => Some(iv.clone()),
                        PointerLookup::Missing | PointerLookup::Invalid => None,
                    },
                    None => None,
                },
                None => Some(v.clone()),
            },
            PointerLookup::Missing | PointerLookup::Invalid => None,
        };
        if !matches!(resolved, Some(ExactValue::String(_))) {
            return StaticVerdict::Unknown;
        }
    }

    // Hosted judge `parseExactBigInt` accepts canonical decimal strings inside
    // `integer_relation` leaves, whereas local `evaluate_code_check` only accepts JSON numbers.
    // Fail open (`Unknown`) whenever any referenced `integer_relation` leaf resolves to a string.
    if op == Some(CheckOp::IntegerRelation) {
        let path = check.get("path").and_then(ExactValue::as_str).unwrap_or("");
        let jp = check.get("json_path").and_then(ExactValue::as_str);
        let base_val = match resolve_json_pointer(initial_world, path) {
            PointerLookup::Found(v) => match jp {
                Some(inner) => match v.as_str().and_then(|s| parse_strict_exact_json(s).ok()) {
                    Some(parsed) => match resolve_json_pointer(&parsed, inner) {
                        PointerLookup::Found(iv) => Some(iv.clone()),
                        PointerLookup::Missing | PointerLookup::Invalid => None,
                    },
                    None => None,
                },
                None => Some(v.clone()),
            },
            PointerLookup::Missing | PointerLookup::Invalid => None,
        };
        if let Some(rel) = check.get("value") {
            let left_str = rel.get("left").is_some_and(|e| {
                int_expr_hits_string_leaf(e, base_val.as_ref(), initial_world, step_input, 1)
            });
            let right_str = rel.get("right").is_some_and(|e| {
                int_expr_hits_string_leaf(e, base_val.as_ref(), initial_world, step_input, 1)
            });
            if left_str || right_str {
                return StaticVerdict::Unknown;
            }
        }
    }

    let empty_input = ExactValue::Object(Vec::new());
    let obs = StepObservation {
        result: None,
        error: None,
        has_error: false,
        input: step_input.unwrap_or(&empty_input),
        world: Some(initial_world),
        calls: None,
        world_available: true,
        calls_available: false,
    };
    let res = evaluate_code_check(check, &obs);
    match res.status.as_str() {
        "passed" => StaticVerdict::Holds,
        "failed" => StaticVerdict::CannotHold {
            actual: res.actual.unwrap_or(ExactValue::Null),
        },
        _ => StaticVerdict::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scenario::exact_json::parse_exact_json;

    #[test]
    fn pointer_overlap_honors_rfc6901_root_escapes_and_bidirectionality() {
        assert!(pointers_overlap("", "/account"));
        assert!(pointers_overlap("/account", ""));
        assert!(pointers_overlap("/account/balance", "/account"));
        assert!(pointers_overlap("/account", "/account/balance"));
        assert!(!pointers_overlap("/", "/account"));
        assert!(!pointers_overlap("/account", "/"));
        assert!(pointers_overlap("/", "/"));
        assert!(!pointers_overlap("/a/", "/a/b"));
        assert!(!pointers_overlap("/account", "/accounts"));
        assert!(pointers_overlap("/a~1b", "/a~1b/id"));
        assert!(!pointers_overlap("/a~1b", "/a/b"));
        assert!(!pointers_overlap("invalid", "/a"));
    }

    #[test]
    fn missing_ref_fails_one_of_all_in_and_count_even_when_literal_value_matches() {
        let world = parse_exact_json(r#"{"status":"ready","tags":["a"],"items":[1,2]}"#).unwrap();
        let empty_input = ExactValue::Object(Vec::new());
        let obs = StepObservation {
            result: None,
            error: None,
            has_error: false,
            input: &empty_input,
            world: Some(&world),
            calls: None,
            world_available: true,
            calls_available: false,
        };
        let cases = [
            r#"{"criterion_id":"c1","target":"world","path":"/status","op":"one_of","value":["ready"],"ref_target":"world","ref_path":"/missing"}"#,
            r#"{"criterion_id":"c2","target":"world","path":"/tags","op":"all_in","value":["a"],"ref_target":"world","ref_path":"/missing"}"#,
            r#"{"criterion_id":"c3","target":"world","path":"/items","op":"count","value":2,"ref_target":"world","ref_path":"/missing"}"#,
        ];
        for raw in cases {
            let check = parse_exact_json(raw).unwrap();
            let res = evaluate_code_check(&check, &obs);
            assert_eq!(res.status, "failed", "missing ref must fail check: {raw}");
            assert!(
                matches!(
                    evaluate_world_check_static(&check, &world, None),
                    StaticVerdict::CannotHold { .. }
                ),
                "missing ref must not return Holds in static check: {raw}"
            );
        }
    }

    #[test]
    fn static_verdict_returns_unknown_for_non_world_refs_and_clock() {
        let world = parse_exact_json(r#"{"a": 1, "clock": "2026-01-01T00:00:00Z"}"#).unwrap();
        let ref_result = parse_exact_json(
            r#"{"criterion_id":"c1","target":"world","path":"/a","op":"equals","ref_target":"result","ref_path":"/id"}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&ref_result, &world, None),
            StaticVerdict::Unknown
        );

        let clock_chk = parse_exact_json(
            r#"{"criterion_id":"c1","target":"world","path":"/clock","op":"equals","value":"2026-01-02T00:00:00Z"}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&clock_chk, &world, None),
            StaticVerdict::Unknown
        );

        let dynamic_input =
            parse_exact_json(r#"{"x": {"$step_result": {"step_id": "s1", "path": "/x"}}}"#)
                .unwrap();
        let ref_input = parse_exact_json(
            r#"{"criterion_id":"c1","target":"world","path":"/a","op":"equals","ref_target":"input","ref_path":"/x"}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&ref_input, &world, Some(&dynamic_input)),
            StaticVerdict::Unknown
        );
    }

    #[test]
    fn static_verdict_matches_evaluator_across_all_16_operators() {
        let world = parse_exact_json(
            r#"{
                "n": 5,
                "f": 5.0,
                "big": 18446744073709551616,
                "s": "Hello café",
                "arr": [1, 2],
                "empty": [],
                "null_val": null,
                "json_str": "{\"version\": \"1.0.0\", \"count\": 2}",
                "rel": {"a": 3, "b": 4, "total": 7}
            }"#,
        )
        .unwrap();

        let holds_cases = [
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"equals","value":5}"#,
            r#"{"criterion_id":"c","target":"world","path":"/f","op":"equals","value":5}"#,
            r#"{"criterion_id":"c","target":"world","path":"/big","op":"equals","value":18446744073709551616}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"not_equals","value":6}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"one_of","value":[4,5,6]}"#,
            r#"{"criterion_id":"c","target":"world","path":"/arr","op":"all_in","value":[1,2,3]}"#,
            r#"{"criterion_id":"c","target":"world","path":"/s","op":"contains","value":"café"}"#,
            r#"{"criterion_id":"c","target":"world","path":"/s","op":"not_contains","value":"secret"}"#,
            r#"{"criterion_id":"c","target":"world","path":"/s","op":"equals_ignore_case","value":"hello CAFÉ"}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"exists","value":true}"#,
            r#"{"criterion_id":"c","target":"world","path":"/missing","op":"exists","value":false}"#,
            r#"{"criterion_id":"c","target":"world","path":"/empty","op":"count","value":0}"#,
            r#"{"criterion_id":"c","target":"world","path":"/s","op":"count","value":10}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"at_least","measure":"value","value":5}"#,
            r#"{"criterion_id":"c","target":"world","path":"/arr","op":"at_least","measure":"length","value":2}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"at_most","measure":"value","value":5}"#,
            r#"{"criterion_id":"c","target":"world","path":"/arr","op":"at_most","measure":"length","value":2}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"lt","value":6}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"lte","value":5}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"gt","value":4}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"gte","value":5}"#,
            r#"{"criterion_id":"c","target":"world","path":"/json_str","json_path":"/version","op":"equals","value":"1.0.0"}"#,
            r#"{"criterion_id":"c","target":"world","path":"/rel","op":"integer_relation","value":{"compare":"eq","left":{"field":"/total"},"right":{"sum":[{"field":"/a"},{"field":"/b"}]}}}"#,
        ];
        for raw in holds_cases {
            let chk = parse_exact_json(raw).unwrap();
            assert_eq!(
                evaluate_world_check_static(&chk, &world, None),
                StaticVerdict::Holds,
                "expected Holds for {raw}"
            );
        }

        let cannot_hold_cases = [
            r#"{"criterion_id":"c","target":"world","path":"/big","op":"equals","value":18446744073709551617}"#,
            r#"{"criterion_id":"c","target":"world","path":"/null_val","op":"exists","value":false}"#,
            r#"{"criterion_id":"c","target":"world","path":"/empty","op":"count","value":1}"#,
            r#"{"criterion_id":"c","target":"world","path":"/arr","op":"at_least","measure":"length","value":3}"#,
            r#"{"criterion_id":"c","target":"world","path":"/n","op":"gt","value":5}"#,
        ];
        for raw in cannot_hold_cases {
            let chk = parse_exact_json(raw).unwrap();
            assert!(
                matches!(
                    evaluate_world_check_static(&chk, &world, None),
                    StaticVerdict::CannotHold { .. }
                ),
                "expected CannotHold for {raw}"
            );
        }
    }

    #[test]
    fn check_op_inventories_are_exact_bijection() {
        assert_eq!(CheckOp::ALL.len(), SUPPORTED_CHECK_OPS.len());
        let mut seen = std::collections::HashSet::new();
        for &op in CheckOp::ALL {
            let name = op.as_str();
            assert!(seen.insert(name), "duplicate CheckOp name {name}");
            assert_eq!(CheckOp::from_canonical(name), Some(op));
            assert!(SUPPORTED_CHECK_OPS.contains(&name));
        }
        for &name in SUPPORTED_CHECK_OPS {
            let op = CheckOp::from_canonical(name).expect("supported op must map to CheckOp");
            assert_eq!(op.as_str(), name);
        }
    }

    #[test]
    fn static_evaluator_fails_open_on_invalid_shapes_arrays_clock_and_unresolved_seeds() {
        let world = parse_exact_json(
            r#"{"tags":["vip"],"events":[],"clock":"2026-01-01T00:00:00Z","stock":{"base":5}}"#,
        )
        .unwrap();

        let arr_contains =
            parse_exact_json(r#"{"target":"world","path":"/tags","op":"contains","value":"vip"}"#)
                .unwrap();
        let arr_not_contains = parse_exact_json(
            r#"{"target":"world","path":"/events","op":"not_contains","value":"SECRET"}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&arr_contains, &world, None),
            StaticVerdict::Unknown
        );
        assert_eq!(
            evaluate_world_check_static(&arr_not_contains, &world, None),
            StaticVerdict::Unknown
        );

        let bad_one_of =
            parse_exact_json(r#"{"target":"world","path":"/tags","op":"one_of","value":7}"#)
                .unwrap();
        let bad_exists =
            parse_exact_json(r#"{"target":"world","path":"/tags","op":"exists","value":"yes"}"#)
                .unwrap();
        let bad_int_rel = parse_exact_json(
            r#"{"target":"world","path":"","op":"integer_relation","value":{"compare":"eq","left":{"field":"bad-pointer"},"right":{"sum":[{"integer":"1"}]}}}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&bad_one_of, &world, None),
            StaticVerdict::Unknown
        );
        assert_eq!(
            evaluate_world_check_static(&bad_exists, &world, None),
            StaticVerdict::Unknown
        );
        assert_eq!(
            evaluate_world_check_static(&bad_int_rel, &world, None),
            StaticVerdict::Unknown
        );

        let root_eq =
            parse_exact_json(r#"{"target":"world","path":"","op":"equals","value":{}}"#).unwrap();
        let root_clock_rel = parse_exact_json(
            r#"{"target":"world","path":"","op":"integer_relation","value":{"compare":"eq","left":{"field":"/clock"},"right":{"integer":"1"}}}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&root_eq, &world, None),
            StaticVerdict::Unknown
        );
        assert_eq!(
            evaluate_world_check_static(&root_clock_rel, &world, None),
            StaticVerdict::Unknown
        );

        let unresolved = parse_exact_json(r#"{"$seed":"missing.json"}"#).unwrap();
        let check_items =
            parse_exact_json(r#"{"target":"world","path":"/items","op":"count","value":1}"#)
                .unwrap();
        assert_eq!(
            evaluate_world_check_static(&check_items, &unresolved, None),
            StaticVerdict::Unknown
        );

        let mixed_rel = parse_exact_json(
            r#"{"target":"result","path":"/total","op":"integer_relation","value":{"compare":"eq","left":{"field":"/total"},"right":{"sum":[{"ref_target":"input","ref_path":"/qty"},{"ref_target":"world","ref_path":"/stock/base"}]}}}"#,
        )
        .unwrap();
        let ptrs = collect_check_world_pointers(&mixed_rel);
        assert_eq!(
            ptrs,
            vec!["/stock/base".to_string()],
            "result field /total must NOT be attributed to world: {ptrs:?}"
        );

        // Greek final sigma Unicode case folding (`ς` == `σ` == `Σ`).
        let greek_world = parse_exact_json(r#"{"word":"ΟΔΟΣ"}"#).unwrap();
        let greek_chk = parse_exact_json(
            r#"{"target":"world","path":"/word","op":"equals_ignore_case","value":"οδος"}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&greek_chk, &greek_world, None),
            StaticVerdict::Holds
        );
        // Full Unicode case folding: Armenian `և` == `եւ`, `ŉ` == `ʼn`, `ǰ` == `j\u{030c}`
        assert_eq!(casefold_unicode("և"), casefold_unicode("եւ"));
        assert_eq!(casefold_unicode("ŉ"), casefold_unicode("ʼn"));
        assert_eq!(casefold_unicode("ǰ"), casefold_unicode("j\u{030c}"));

        // Malformed ref_json_path / ref_path must fail open (`Unknown`)!
        let bad_ref_world = parse_exact_json(r#"{"a":1,"b":2}"#).unwrap();
        let bad_ref_jp = parse_exact_json(
            r#"{"target":"world","path":"/a","op":"equals","ref_target":"world","ref_path":"/b","ref_json_path":42}"#,
        )
        .unwrap();
        assert!(matches!(
            evaluate_world_check_static(&bad_ref_jp, &bad_ref_world, None),
            StaticVerdict::Unknown
        ));
        let bad_ref_p = parse_exact_json(
            r#"{"target":"world","path":"/a","op":"equals","ref_target":"world","ref_path":123}"#,
        )
        .unwrap();
        assert!(matches!(
            evaluate_world_check_static(&bad_ref_p, &bad_ref_world, None),
            StaticVerdict::Unknown
        ));

        // Missing primary value must NOT hide unavailable observation in integer_relation!
        let rel_missing_primary_unavail = parse_exact_json(
            r#"{"target":"result","path":"/missing","op":"integer_relation","value":{"compare":"eq","left":{"ref_target":"world","ref_path":"/x"},"right":{"integer":"1"}}}"#,
        )
        .unwrap();
        let empty_in_m = ExactValue::Object(Vec::new());
        let res_obj_m = parse_exact_json(r#"{}"#).unwrap();
        let obs_no_world_m = StepObservation {
            result: Some(&res_obj_m),
            error: None,
            has_error: false,
            input: &empty_in_m,
            world: None,
            calls: None,
            world_available: false,
            calls_available: false,
        };
        assert_eq!(
            evaluate_code_check(&rel_missing_primary_unavail, &obs_no_world_m).status,
            "not run"
        );

        // Operand-order-independent `integer_relation` observation availability:
        let empty_in = ExactValue::Object(Vec::new());
        let rel_missing_left_unavail_right = parse_exact_json(
            r#"{"target":"result","path":"","op":"integer_relation","value":{"compare":"eq","left":{"field":"/missing"},"right":{"ref_target":"world","ref_path":"/x"}}}"#,
        )
        .unwrap();
        let res_obj = parse_exact_json(r#"{}"#).unwrap();
        let obs_no_world = StepObservation {
            result: Some(&res_obj),
            error: None,
            has_error: false,
            input: &empty_in,
            world: None,
            calls: None,
            world_available: false,
            calls_available: false,
        };
        assert_eq!(
            evaluate_code_check(&rel_missing_left_unavail_right, &obs_no_world).status,
            "not run"
        );

        // Unresolved `$seed` inside step `input` must fail open (`Unknown`).
        let seeded_input =
            parse_exact_json(r#"{"limits":{"$seed":"contracts/limits.json"}}"#).unwrap();
        let cmp_input = parse_exact_json(
            r#"{"target":"world","path":"/stock/base","op":"equals","ref_target":"input","ref_path":"/limits/max"}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&cmp_input, &world, Some(&seeded_input)),
            StaticVerdict::Unknown
        );

        // Decimal string leaves in `integer_relation` must fail open (`Unknown`) to match hosted judge.
        let str_world = parse_exact_json(r#"{"a":"3","b":"4","total":"7"}"#).unwrap();
        let str_rel = parse_exact_json(
            r#"{"target":"world","path":"","op":"integer_relation","value":{"compare":"eq","left":{"field":"/total"},"right":{"sum":[{"field":"/a"},{"field":"/b"}]}}}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&str_rel, &str_world, None),
            StaticVerdict::Unknown
        );

        // Literal JSON object containing `"ref_json_path"` inside `check.value` must NOT be
        // misclassified as a malformed reference.
        let lit_world =
            parse_exact_json(r#"{"obj":{"ref_json_path":"/meta","name":"x"}}"#).unwrap();
        let lit_chk = parse_exact_json(
            r#"{"target":"world","path":"/obj","op":"equals","value":{"ref_json_path":"/meta","name":"x"}}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&lit_chk, &lit_world, None),
            StaticVerdict::Holds
        );

        // `exists` paired with a ref fails statically open (`Unknown`) and requires `ref_found` at runtime.
        let exists_ref = parse_exact_json(
            r#"{"target":"world","path":"/missing","op":"exists","ref_target":"world","ref_path":"/absent_flag"}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&exists_ref, &world, None),
            StaticVerdict::Unknown
        );
        let empty_inp = ExactValue::Object(Vec::new());
        let obs_world_only = StepObservation {
            result: None,
            error: None,
            has_error: false,
            input: &empty_inp,
            world: Some(&world),
            calls: None,
            world_available: true,
            calls_available: false,
        };
        assert_eq!(
            evaluate_code_check(&exists_ref, &obs_world_only).status,
            "failed"
        );

        // Dynamic `$step_result` / `$seed` inside check `value` must fail open (`Unknown`).
        let dyn_val_chk = parse_exact_json(
            r#"{"target":"world","path":"/stock/base","op":"equals","value":{"$step_result":"s1","path":"/n"}}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&dyn_val_chk, &world, None),
            StaticVerdict::Unknown
        );
        let seed_val_chk = parse_exact_json(
            r#"{"target":"world","path":"/stock/base","op":"equals","value":{"$seed":"contracts/x.json"}}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&seed_val_chk, &world, None),
            StaticVerdict::Unknown
        );

        // Explicit `"ref_json_path": null` on a valid ref check stays valid (matches runtime).
        let null_rjp = parse_exact_json(
            r#"{"target":"world","path":"/stock/base","op":"equals","ref_target":"world","ref_path":"/stock/base","ref_json_path":null}"#,
        )
        .unwrap();
        assert_eq!(
            evaluate_world_check_static(&null_rjp, &world, None),
            StaticVerdict::Holds
        );
    }
}

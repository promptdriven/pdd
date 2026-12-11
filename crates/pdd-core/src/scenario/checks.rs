// Prompt: prompts/cli/scenario-compile.prompt.md

use crate::scenario::exact_json::{
    stringify_scenario_exact_json as stringify_exact_json, ExactJson, ExactObj,
};
use pdd_infra::path::posix_basename;
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ScenarioRefusal {
    code: String,
    section: String,
    message: String,
    hint: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    step: Option<usize>,
}

impl ScenarioRefusal {
    pub fn new(
        code: impl Into<String>,
        section: impl Into<String>,
        message: impl Into<String>,
        hint: Option<String>,
        step: Option<usize>,
    ) -> Self {
        Self {
            code: code.into(),
            section: section.into(),
            message: message.into(),
            hint: hint.unwrap_or_else(|| {
                "Fix the compact scenario syntax, then run pdd lint.".to_string()
            }),
            step,
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn section(&self) -> &str {
        &self.section
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn hint(&self) -> &str {
        &self.hint
    }

    pub fn step(&self) -> Option<usize> {
        self.step
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PatchNullWarning {
    code: &'static str,
    path: String,
    section: String,
    step_id: Option<String>,
    step: Option<usize>,
    field_path: String,
    pointer: String,
    exists_on_target: bool,
    message: String,
}

impl PatchNullWarning {
    pub fn code(&self) -> &str {
        self.code
    }

    pub fn section(&self) -> &str {
        &self.section
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn field_path(&self) -> &str {
        &self.field_path
    }

    pub fn pointer(&self) -> &str {
        &self.pointer
    }
}

pub(crate) struct NormalizedOp {
    pub(crate) op: String,
    pub(crate) measure: Option<String>,
}

pub(crate) struct CriterionSpec {
    pub(crate) id: String,
    pub(crate) index: usize,
}

pub(crate) fn is_op_alias(op: &str) -> bool {
    matches!(
        op,
        "=" | "=="
            | "!="
            | ">="
            | "<="
            | "len>="
            | "length_at_least"
            | "len<="
            | "length_at_most"
            | ">"
            | "<"
    )
}

const INT_REL_MAX_DEPTH: usize = 8;
const INT_REL_MAX_NODES: usize = 64;

fn is_valid_rfc6901_pointer(ptr: &str) -> bool {
    if ptr.is_empty() {
        return true;
    }
    if !ptr.starts_with('/') {
        return false;
    }
    let bytes = ptr.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'~' {
            match bytes.get(i + 1) {
                Some(b'0' | b'1') => i += 2,
                _ => return false,
            }
        } else {
            i += 1;
        }
    }
    true
}

fn is_canonical_base10_int64(s: &str) -> Result<(), &'static str> {
    if s == "0" {
        return Ok(());
    }
    let digits = s.strip_prefix('-').unwrap_or(s);
    let bytes = digits.as_bytes();
    if bytes.is_empty()
        || !(b'1'..=b'9').contains(&bytes[0])
        || !bytes[1..].iter().all(u8::is_ascii_digit)
    {
        return Err("format");
    }
    s.parse::<i64>().map(|_| ()).map_err(|_| "bounds")
}

pub(crate) fn validate_integer_relation_exact(
    val: &ExactJson,
    section: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let json_val = crate::scenario::exact_json::to_serde_value(val);
    validate_integer_relation_value(&json_val, section, step)
}

pub fn validate_integer_relation_value(
    val: &Value,
    section: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let Some(obj) = val.as_object() else {
        return Err(ScenarioRefusal::new(
            "invalid-predicate",
            section,
            "integer_relation check value must be a JSON object with exact keys \"left\", \"compare\", and \"right\".",
            None,
            step,
        ));
    };
    let missing: Vec<&str> = ["left", "compare", "right"]
        .into_iter()
        .filter(|k| !obj.contains_key(*k))
        .collect();
    let extra_keys: Vec<&str> = obj
        .keys()
        .map(String::as_str)
        .filter(|k| !matches!(*k, "left" | "compare" | "right"))
        .collect();
    if !missing.is_empty() || !extra_keys.is_empty() {
        let mut msg =
            "integer_relation value must have exact keys \"left\", \"compare\", and \"right\""
                .to_string();
        if !missing.is_empty() {
            msg.push_str(&format!(" (missing: {})", missing.join(", ")));
        }
        if !extra_keys.is_empty() {
            msg.push_str(&format!(" (unexpected: {})", extra_keys.join(", ")));
        }
        msg.push('.');
        return Err(ScenarioRefusal::new(
            "invalid-predicate",
            section,
            msg,
            None,
            step,
        ));
    }
    match obj.get("compare").and_then(Value::as_str) {
        Some("eq" | "le" | "ge") => {}
        _ => {
            return Err(ScenarioRefusal::new(
                "invalid-predicate",
                format!("{section}.compare"),
                format!(
                    "integer_relation \"compare\" must be one of \"eq\", \"le\", or \"ge\", got {}.",
                    obj.get("compare").map(Value::to_string).unwrap_or_else(|| "null".into())
                ),
                None,
                step,
            ));
        }
    }
    fn check_expr(
        expr: &Value,
        expr_sec: &str,
        depth: usize,
        nodes: &mut usize,
        step: Option<usize>,
    ) -> Result<(), ScenarioRefusal> {
        if depth > INT_REL_MAX_DEPTH {
            return Err(ScenarioRefusal::new(
                "invalid-predicate",
                expr_sec,
                format!("integer_relation expression exceeds maximum nesting depth of {INT_REL_MAX_DEPTH}."),
                None,
                step,
            ));
        }
        *nodes += 1;
        if *nodes > INT_REL_MAX_NODES {
            return Err(ScenarioRefusal::new(
                "invalid-predicate",
                expr_sec,
                format!(
                    "integer_relation expression exceeds maximum of {INT_REL_MAX_NODES} AST nodes."
                ),
                None,
                step,
            ));
        }
        let Some(eobj) = expr.as_object() else {
            return Err(ScenarioRefusal::new(
                "invalid-predicate",
                expr_sec,
                "integer_relation operand must be a JSON object ({\"field\": \"/ptr\"}, {\"integer\": \"123\"}, {\"ref_target\": \"...\", \"ref_path\": \"/ptr\"}, {\"sum\": [...]}, or {\"product\": [...]}).",
                None,
                step,
            ));
        };
        if eobj.len() == 1 {
            if let Some(fv) = eobj.get("field") {
                if !fv.as_str().is_some_and(is_valid_rfc6901_pointer) {
                    let sample = fv.as_str().unwrap_or("count").trim_start_matches('/');
                    return Err(ScenarioRefusal::new(
                        "invalid-predicate",
                        format!("{expr_sec}.field"),
                        format!(
                            "integer_relation \"field\" operand {fv} must be an RFC 6901 JSON Pointer starting with \"/\" (for example \"/{sample}\")."
                        ),
                        None,
                        step,
                    ));
                }
                return Ok(());
            }
            if let Some(iv) = eobj.get("integer") {
                let Some(s) = iv.as_str() else {
                    return Err(ScenarioRefusal::new(
                        "invalid-predicate",
                        format!("{expr_sec}.integer"),
                        format!(
                            "integer_relation \"integer\" operand must be a base-10 string (for example \"{iv}\"), not a JSON number or other type."
                        ),
                        None,
                        step,
                    ));
                };
                match is_canonical_base10_int64(s) {
                    Ok(()) => return Ok(()),
                    Err("bounds") => {
                        return Err(ScenarioRefusal::new(
                            "invalid-predicate",
                            format!("{expr_sec}.integer"),
                            format!("integer_relation \"integer\" operand \"{s}\" is outside signed 64-bit integer bounds."),
                            None,
                            step,
                        ));
                    }
                    Err(_) => {
                        return Err(ScenarioRefusal::new(
                            "invalid-predicate",
                            format!("{expr_sec}.integer"),
                            format!("integer_relation \"integer\" operand \"{s}\" must be a canonical base-10 integer string (matching 0 or -?[1-9][0-9]*)."),
                            None,
                            step,
                        ));
                    }
                }
            }
            for op_key in ["sum", "product"] {
                if let Some(arr_val) = eobj.get(op_key) {
                    let Some(items) = arr_val.as_array() else {
                        return Err(ScenarioRefusal::new(
                            "invalid-predicate",
                            format!("{expr_sec}.{op_key}"),
                            format!("integer_relation \"{op_key}\" operand must be an array of 2 to 8 expressions."),
                            None,
                            step,
                        ));
                    };
                    if !(2..=8).contains(&items.len()) {
                        return Err(ScenarioRefusal::new(
                            "invalid-predicate",
                            format!("{expr_sec}.{op_key}"),
                            format!("integer_relation \"{op_key}\" operand must be an array of 2 to 8 expressions."),
                            None,
                            step,
                        ));
                    }
                    for (i, item) in items.iter().enumerate() {
                        check_expr(
                            item,
                            &format!("{expr_sec}.{op_key}[{i}]"),
                            depth + 1,
                            nodes,
                            step,
                        )?;
                    }
                    return Ok(());
                }
            }
        }
        if eobj.contains_key("ref_target") && eobj.contains_key("ref_path") {
            let bad: Vec<&str> = eobj
                .keys()
                .map(String::as_str)
                .filter(|k| !matches!(*k, "ref_target" | "ref_path"))
                .collect();
            if !bad.is_empty() {
                return Err(ScenarioRefusal::new(
                    "invalid-predicate",
                    expr_sec,
                    format!(
                        "integer_relation ref operand has unexpected keys: {}.",
                        bad.join(", ")
                    ),
                    None,
                    step,
                ));
            }
            if !matches!(
                eobj.get("ref_target").and_then(Value::as_str),
                Some("result" | "input" | "world")
            ) {
                return Err(ScenarioRefusal::new(
                    "invalid-predicate",
                    format!("{expr_sec}.ref_target"),
                    format!(
                        "integer_relation \"ref_target\" must be \"result\", \"input\", or \"world\", got {}.",
                        eobj.get("ref_target").map(Value::to_string).unwrap_or_else(|| "null".into())
                    ),
                    None,
                    step,
                ));
            }
            if !eobj
                .get("ref_path")
                .and_then(Value::as_str)
                .is_some_and(is_valid_rfc6901_pointer)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-predicate",
                    format!("{expr_sec}.ref_path"),
                    format!(
                        "integer_relation \"ref_path\" {} must be \"\" or an RFC 6901 JSON Pointer starting with \"/\".",
                        eobj.get("ref_path").map(Value::to_string).unwrap_or_else(|| "null".into())
                    ),
                    None,
                    step,
                ));
            }
            return Ok(());
        }
        let keys_desc: Vec<&str> = eobj.keys().map(String::as_str).collect();
        Err(ScenarioRefusal::new(
            "invalid-predicate",
            expr_sec,
            format!(
                "Invalid integer_relation expression keys ({}). Use one of: {{\"field\": \"/ptr\"}}, {{\"integer\": \"123\"}}, {{\"ref_target\": \"result\"|\"input\"|\"world\", \"ref_path\": \"/ptr\"}}, {{\"sum\": [...]}}, or {{\"product\": [...]}}.",
                if keys_desc.is_empty() { "none".to_string() } else { keys_desc.join(", ") }
            ),
            None,
            step,
        ))
    }

    let mut nodes = 0usize;
    check_expr(
        &obj["left"],
        &format!("{section}.left"),
        1,
        &mut nodes,
        step,
    )?;
    check_expr(
        &obj["right"],
        &format!("{section}.right"),
        1,
        &mut nodes,
        step,
    )?;
    Ok(())
}

pub fn validate_scenario_integer_relations(doc: &Value) -> Option<ScenarioRefusal> {
    let steps = doc.as_object()?.get("steps")?.as_array()?;
    for (si, step) in steps.iter().enumerate() {
        let Some(checks) = step
            .as_object()
            .and_then(|s| s.get("checks"))
            .and_then(Value::as_array)
        else {
            continue;
        };
        for (ci, chk) in checks.iter().enumerate() {
            if chk.get("op").and_then(Value::as_str) == Some("integer_relation") {
                let val = chk.get("value").unwrap_or(&Value::Null);
                if let Err(refusal) = validate_integer_relation_value(
                    val,
                    &format!("steps[{si}].checks[{ci}].value"),
                    Some(si + 1),
                ) {
                    return Some(refusal);
                }
            }
        }
    }
    None
}

pub(crate) fn normalize_op(
    raw_op: &ExactJson,
    section: &str,
    step: Option<usize>,
) -> Result<NormalizedOp, ScenarioRefusal> {
    let Some(s) = raw_op.as_str() else {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!(
                "Check operator must be a nonblank string, got {}.",
                stringify_exact_json(raw_op, None)
            ),
            None,
            step,
        ));
    };
    if s.is_empty() {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            "Check operator must be a nonblank string, got \"\".",
            None,
            step,
        ));
    }
    let aliased = match s {
        "=" | "==" => Some(("equals", None)),
        "!=" => Some(("not_equals", None)),
        ">=" => Some(("at_least", Some("value"))),
        "<=" => Some(("at_most", Some("value"))),
        "len>=" | "length_at_least" => Some(("at_least", Some("length"))),
        "len<=" | "length_at_most" => Some(("at_most", Some("length"))),
        ">" => Some(("gt", None)),
        "<" => Some(("lt", None)),
        _ => None,
    };
    if let Some((op, measure)) = aliased {
        return Ok(NormalizedOp {
            op: op.to_string(),
            measure: measure.map(String::from),
        });
    }
    let canonical = matches!(
        s,
        "equals"
            | "not_equals"
            | "contains"
            | "not_contains"
            | "count"
            | "exists"
            | "one_of"
            | "all_in"
            | "equals_ignore_case"
            | "at_least"
            | "at_most"
            | "lt"
            | "lte"
            | "gt"
            | "gte"
            | "integer_relation"
    );
    if canonical {
        let measure = if s == "at_least" || s == "at_most" {
            Some("value".to_string())
        } else {
            None
        };
        return Ok(NormalizedOp {
            op: s.to_string(),
            measure,
        });
    }
    Err(ScenarioRefusal::new(
        "invalid-check",
        section,
        format!(
            "Unknown check operator \"{s}\". Allowed operators: =, ==, !=, <, <=, >, >=, len>=, length_at_least, len<=, length_at_most, equals, not_equals, contains, not_contains, contains_all, includes_all, count, exists, one_of, all_in, equals_ignore_case, at_least, at_most, lt, lte, gt, gte, integer_relation."
        ),
        None,
        step,
    ))
}

fn normalize_quotes_and_space(text: &str) -> String {
    let replaced = text
        .replace(['\u{2018}', '\u{2019}'], "'")
        .replace(['\u{201c}', '\u{201d}'], "\"");
    replaced
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}

fn parse_positive_ascii_usize(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.is_empty() || bytes[0] < b'1' || bytes[0] > b'9' {
        return None;
    }
    if !bytes[1..].iter().all(u8::is_ascii_digit) {
        return None;
    }
    s.parse::<usize>().ok()
}

fn parse_ac_prefix_number(s: &str) -> Option<(usize, &str)> {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    if bytes.len() >= 2
        && bytes[0].eq_ignore_ascii_case(&b'a')
        && bytes[1].eq_ignore_ascii_case(&b'c')
    {
        i = 2;
        if bytes.get(i) == Some(&b'-') {
            i += 1;
        }
    }
    let num_start = i;
    if bytes.get(i).is_none_or(|&b| !(b'1'..=b'9').contains(&b)) {
        return None;
    }
    i += 1;
    while bytes.get(i).is_some_and(u8::is_ascii_digit) {
        i += 1;
    }
    let idx = s[num_start..i].parse::<usize>().ok()?;
    Some((idx, &s[i..]))
}

pub(crate) fn positional_index(raw: &ExactJson) -> usize {
    if let Some(n) = raw.as_u64() {
        if n >= 1 {
            return n as usize;
        }
        return 0;
    }
    if let Some(s) = raw.as_str() {
        let trimmed = s.trim();
        if let Some(n) = parse_positive_ascii_usize(trimmed) {
            return n;
        }
        if let Some((idx, rest)) = parse_ac_prefix_number(trimmed) {
            if rest.is_empty() {
                return idx;
            }
        }
    }
    0
}

pub(crate) fn is_numeric_or_labeled_id_str(s: &str) -> bool {
    let trimmed = s.trim();
    if parse_positive_ascii_usize(trimmed).is_some() {
        return true;
    }
    if let Some((_, rest)) = parse_ac_prefix_number(trimmed) {
        return rest.trim_start().starts_with(':');
    }
    false
}

pub(crate) fn is_numeric_or_labeled_id(raw: &Value) -> bool {
    if raw.is_number() {
        return true;
    }
    raw.as_str().is_some_and(is_numeric_or_labeled_id_str)
}

pub(crate) fn is_numeric_or_labeled_id_exact(raw: &ExactJson) -> bool {
    if raw.is_number() {
        return true;
    }
    raw.as_str().is_some_and(is_numeric_or_labeled_id_str)
}

pub(crate) fn parse_criterion_spec(
    raw: &ExactJson,
    story_items: &[String],
    section: &str,
    step: Option<usize>,
) -> Result<CriterionSpec, ScenarioRefusal> {
    if raw.is_number() {
        let Some(index) = raw.as_u64().filter(|&n| n >= 1).map(|n| n as usize) else {
            return Err(ScenarioRefusal::new(
                "invalid-criterion",
                section,
                format!(
                    "Criterion number {} must be a positive whole number.",
                    stringify_exact_json(raw, None)
                ),
                None,
                step,
            ));
        };
        if !story_items.is_empty() && index > story_items.len() {
            return Err(ScenarioRefusal::new(
                "unknown-criterion",
                section,
                format!(
                    "Criterion {index} exceeds the {} criteria in the Story.",
                    story_items.len()
                ),
                None,
                step,
            ));
        }
        return Ok(CriterionSpec {
            id: format!("AC{index}"),
            index,
        });
    }
    let Some(s) = raw.as_str() else {
        return Err(ScenarioRefusal::new(
            "invalid-criterion",
            section,
            "Criterion reference must be a nonblank string or positive integer.",
            None,
            step,
        ));
    };
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Err(ScenarioRefusal::new(
            "invalid-criterion",
            section,
            "Criterion reference must be a nonblank string or positive integer.",
            None,
            step,
        ));
    }

    if let Some((index, rest)) = parse_ac_prefix_number(trimmed) {
        if rest.is_empty() {
            if !story_items.is_empty() && index > story_items.len() {
                return Err(ScenarioRefusal::new(
                    "unknown-criterion",
                    section,
                    format!(
                        "Criterion AC{index} exceeds the {} criteria in the Story.",
                        story_items.len()
                    ),
                    None,
                    step,
                ));
            }
            return Ok(CriterionSpec {
                id: format!("AC{index}"),
                index,
            });
        }
        let after_ws = rest.trim_start();
        if let Some(after_colon) = after_ws.strip_prefix(':') {
            let label = after_colon.trim();
            if !label.is_empty() {
                if !story_items.is_empty() {
                    if index > story_items.len() {
                        return Err(ScenarioRefusal::new(
                            "unknown-criterion",
                            section,
                            format!(
                                "Criterion AC{index} exceeds the {} criteria in the Story.",
                                story_items.len()
                            ),
                            None,
                            step,
                        ));
                    }
                    let actual = normalize_quotes_and_space(&story_items[index - 1]);
                    let wanted = normalize_quotes_and_space(label);
                    if !wanted.is_empty() && !actual.contains(&wanted) {
                        return Err(ScenarioRefusal::new(
                            "story-criterion-mismatch",
                            section,
                            format!(
                                "Criterion \"{trimmed}\" does not match Story item {index} (\"{}\").",
                                story_items[index - 1]
                            ),
                            None,
                            step,
                        ));
                    }
                }
                return Ok(CriterionSpec {
                    id: format!("AC{index}"),
                    index,
                });
            }
        }
    }
    Ok(CriterionSpec {
        id: trimmed.to_string(),
        index: 0,
    })
}

pub(crate) fn merge_patch_in_place(target: &mut ExactJson, patch: &ExactJson) {
    let Some(patch_obj) = patch.as_object() else {
        *target = patch.clone();
        return;
    };
    if !target.is_object() {
        *target = ExactJson::Object(ExactObj::new());
    }
    let result = target.as_object_mut().expect("object");
    for (key, val) in patch_obj.js_ordered_entries() {
        if val.is_null() {
            result.remove(key);
        } else if let Some(existing) = result.get_mut(key) {
            merge_patch_in_place(existing, val);
        } else {
            let mut empty = ExactJson::Object(ExactObj::new());
            merge_patch_in_place(&mut empty, val);
            result.insert(key.to_string(), empty);
        }
    }
}

fn encode_pointer_token(key: &str) -> String {
    key.replace('~', "~0").replace('/', "~1")
}

fn format_json_pointer(keys: &[String]) -> String {
    keys.iter()
        .map(|k| format!("/{}", encode_pointer_token(k)))
        .collect::<String>()
}

fn format_patch_warning_location(section: &str, step_id: Option<&str>) -> String {
    static STEP_PATCH_RE: OnceLock<Regex> = OnceLock::new();
    static STEP_PREFIX_RE: OnceLock<Regex> = OnceLock::new();
    let sp_re = STEP_PATCH_RE.get_or_init(|| Regex::new(r"^steps\[\d+\]\.patch$").expect("valid"));
    let pref_re = STEP_PREFIX_RE.get_or_init(|| Regex::new(r"^steps\[\d+\]\.").expect("valid"));

    if let Some(sid) = step_id {
        if !sid.is_empty() {
            let sid_json = serde_json::to_string(sid).unwrap_or_else(|_| format!("\"{sid}\""));
            if sp_re.is_match(section) {
                return format!("step {sid_json}");
            }
            let sub = pref_re.replace(section, "");
            let sub_trimmed = sub.strip_suffix(".patch").unwrap_or(&sub);
            return if !sub_trimmed.is_empty() {
                format!("step {sid_json} ({sub_trimmed})")
            } else {
                format!("step {sid_json}")
            };
        }
    }
    let stripped = section.strip_suffix(".patch").unwrap_or(section);
    if stripped.is_empty() {
        section.to_string()
    } else {
        stripped.to_string()
    }
}

struct PatchWarnCtx<'a> {
    file_path: &'a str,
    section: &'a str,
    step_id: Option<&'a str>,
    step: Option<usize>,
}

pub(crate) fn collect_patch_null_warnings(
    target: &ExactJson,
    patch: &ExactJson,
    file_path: &str,
    section: &str,
    step_id: Option<&str>,
    step: Option<usize>,
    warnings: &mut Vec<PatchNullWarning>,
) {
    fn walk(
        cur_target: Option<&ExactJson>,
        cur_patch: &ExactObj,
        key_path: &mut Vec<String>,
        ctx: &PatchWarnCtx<'_>,
        warnings: &mut Vec<PatchNullWarning>,
    ) {
        for (key, val) in cur_patch.js_ordered_entries() {
            key_path.push(key.to_string());
            let has_target_key = cur_target
                .and_then(ExactJson::as_object)
                .is_some_and(|obj| obj.contains_key(key));
            if val.is_null() {
                let field_path = key_path.join(".");
                let pointer = format_json_pointer(key_path);
                let location = format_patch_warning_location(ctx.section, ctx.step_id);
                let effect_text = if has_target_key {
                    "deletes the existing key (RFC 7396 Merge Patch)"
                } else {
                    "omits/deletes the key instead of setting it to null (RFC 7396 Merge Patch; key is not on base)"
                };
                let fp_json = serde_json::to_string(&field_path)
                    .unwrap_or_else(|_| format!("\"{field_path}\""));
                let ptr_json =
                    serde_json::to_string(&pointer).unwrap_or_else(|_| format!("\"{pointer}\""));
                let message = format!(
                    "Warning: {} {location}: \"patch\" sets {fp_json} to null, which {effect_text}. Use \"set\": {{ {ptr_json}: null }} to set a nullable field to null.",
                    ctx.file_path
                );
                warnings.push(PatchNullWarning {
                    code: "patch-null-deletes-key",
                    path: ctx.file_path.to_string(),
                    section: ctx.section.to_string(),
                    step_id: ctx.step_id.map(String::from),
                    step: ctx.step,
                    field_path,
                    pointer,
                    exists_on_target: has_target_key,
                    message,
                });
            } else if let Some(nested_patch) = val.as_object() {
                let next_target = cur_target
                    .and_then(ExactJson::as_object)
                    .and_then(|obj| obj.get(key));
                walk(next_target, nested_patch, key_path, ctx, warnings);
            }
            key_path.pop();
        }
    }
    if let Some(patch_obj) = patch.as_object() {
        let mut key_path = Vec::new();
        let ctx = PatchWarnCtx {
            file_path,
            section,
            step_id,
            step,
        };
        walk(Some(target), patch_obj, &mut key_path, &ctx, warnings);
    }
}

fn decode_pointer_tokens(
    pointer: &str,
    section: &str,
    step: Option<usize>,
) -> Result<Vec<String>, ScenarioRefusal> {
    if !pointer.is_empty() && !pointer.starts_with('/') {
        return Err(ScenarioRefusal::new(
            "invalid-seed",
            section,
            format!(
                "Invalid JSON Pointer \"{pointer}\"; pointers must be \"\" or start with \"/\"."
            ),
            None,
            step,
        ));
    }
    if pointer.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for part in pointer[1..].split('/') {
        let bytes = part.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'~' {
                if i + 1 >= bytes.len() || !matches!(bytes[i + 1], b'0' | b'1') {
                    return Err(ScenarioRefusal::new(
                        "invalid-seed",
                        section,
                        format!("Invalid JSON Pointer escape in \"{pointer}\"."),
                        None,
                        step,
                    ));
                }
                i += 2;
            } else {
                i += 1;
            }
        }
        out.push(part.replace("~1", "/").replace("~0", "~"));
    }
    Ok(out)
}

pub(crate) fn apply_pointer_set_in_place(
    base: &mut ExactJson,
    set_val: &ExactJson,
    section: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let Some(set_map) = set_val.as_object() else {
        return Err(ScenarioRefusal::new(
            "invalid-seed",
            section,
            "\"set\" overrides must be a JSON object mapping JSON Pointers to values.",
            None,
            step,
        ));
    };
    for (raw_pointer, replacement) in set_map.js_ordered_entries() {
        let tokens = decode_pointer_tokens(raw_pointer, section, step)?;
        if tokens.is_empty() {
            *base = replacement.clone();
            continue;
        }
        let mut holder = &mut *base;
        for token in &tokens[..tokens.len() - 1] {
            match holder {
                ExactJson::Array(arr) => {
                    let idx = token
                        .parse::<usize>()
                        .ok()
                        .filter(|_| token.bytes().all(|b| b.is_ascii_digit()));
                    match idx {
                        Some(i) if i < arr.len() => holder = &mut arr[i],
                        _ => {
                            return Err(ScenarioRefusal::new(
                                "invalid-seed",
                                section,
                                format!(
                                    "JSON Pointer \"{raw_pointer}\" index \"{token}\" is out of bounds."
                                ),
                                None,
                                step,
                            ));
                        }
                    }
                }
                ExactJson::Object(obj) => {
                    if !obj.contains_key(token) {
                        obj.insert(token.clone(), ExactJson::Object(ExactObj::new()));
                    }
                    let entry = obj.get_mut(token).expect("inserted");
                    if !entry.is_object() && !entry.is_array() {
                        *entry = ExactJson::Object(ExactObj::new());
                    }
                    holder = entry;
                }
                _ => {
                    return Err(ScenarioRefusal::new(
                        "invalid-seed",
                        section,
                        format!(
                            "JSON Pointer \"{raw_pointer}\" cannot traverse scalar at \"{token}\"."
                        ),
                        None,
                        step,
                    ));
                }
            }
        }
        let last = tokens.last().expect("non-empty");
        match holder {
            ExactJson::Array(arr) => {
                if last == "-" {
                    arr.push(replacement.clone());
                } else {
                    let idx = last
                        .parse::<usize>()
                        .ok()
                        .filter(|_| last.bytes().all(|b| b.is_ascii_digit()));
                    match idx {
                        Some(i) if i < arr.len() => arr[i] = replacement.clone(),
                        Some(i) if i == arr.len() => arr.push(replacement.clone()),
                        _ => {
                            return Err(ScenarioRefusal::new(
                                "invalid-seed",
                                section,
                                format!(
                                    "JSON Pointer \"{raw_pointer}\" array index \"{last}\" is out of bounds."
                                ),
                                None,
                                step,
                            ));
                        }
                    }
                }
            }
            ExactJson::Object(obj) => {
                obj.insert(last.clone(), replacement.clone());
            }
            _ => {
                return Err(ScenarioRefusal::new(
                    "invalid-seed",
                    section,
                    format!(
                        "JSON Pointer \"{raw_pointer}\" target parent is not an object or array."
                    ),
                    None,
                    step,
                ));
            }
        }
    }
    Ok(())
}

fn parse_html_selector(
    spec: &ExactJson,
    section: &str,
    step: Option<usize>,
) -> Result<ExactJson, ScenarioRefusal> {
    static TAG_OBJ_RE: OnceLock<Regex> = OnceLock::new();
    static TAG_STR_RE: OnceLock<Regex> = OnceLock::new();
    static ID_RE: OnceLock<Regex> = OnceLock::new();
    static CLS_RE: OnceLock<Regex> = OnceLock::new();
    static ATTR_RE: OnceLock<Regex> = OnceLock::new();

    if let Some(obj) = spec.as_object() {
        let re = TAG_OBJ_RE.get_or_init(|| Regex::new(r"^[a-z][a-z0-9-]*$").expect("valid"));
        let valid_tag = obj
            .get("tag")
            .and_then(ExactJson::as_str)
            .is_some_and(|t| re.is_match(t));
        if !valid_tag {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "HTML selector object requires a lowercase \"tag\" name.",
                None,
                step,
            ));
        }
        return Ok(spec.clone());
    }
    let Some(raw_str) = spec.as_str() else {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            "HTML selector must be a tag string (such as \"button\" or \"button#start\") or selector object.",
            None,
            step,
        ));
    };
    let mut rest = raw_str.trim();
    if rest.is_empty() {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            "HTML selector must be a tag string (such as \"button\" or \"button#start\") or selector object.",
            None,
            step,
        ));
    }
    let tag_re = TAG_STR_RE.get_or_init(|| Regex::new(r"^([a-zA-Z][a-zA-Z0-9-]*)").expect("valid"));
    let Some(tag_cap) = tag_re.captures(rest) else {
        let example = if raw_str.starts_with('#') {
            format!("button{raw_str}")
        } else {
            "button#id".to_string()
        };
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!("HTML selector \"{raw_str}\" needs a tag name, such as \"{example}\"."),
            None,
            step,
        ));
    };
    let tag = tag_cap[1].to_ascii_lowercase();
    rest = &rest[tag_cap[0].len()..];

    let id_re = ID_RE.get_or_init(|| Regex::new(r"^#([A-Za-z0-9_:-]+)").expect("valid"));
    let cls_re = CLS_RE.get_or_init(|| Regex::new(r"^\.([A-Za-z0-9_:-]+)").expect("valid"));
    let attr_re = ATTR_RE.get_or_init(|| {
        Regex::new(r#"^\[([a-zA-Z_:][a-zA-Z0-9_.:-]*)=("([^"]*)"|'([^']*)'|([^\]]*))\]"#)
            .expect("valid")
    });

    let mut attrs = ExactObj::new();
    while !rest.is_empty() {
        if rest.starts_with('#') {
            let Some(cap) = id_re.captures(rest) else {
                return Err(ScenarioRefusal::new(
                    "invalid-check",
                    section,
                    format!("Invalid #id in HTML selector \"{raw_str}\"."),
                    None,
                    step,
                ));
            };
            attrs.insert("id".to_string(), ExactJson::Str(cap[1].to_string()));
            rest = &rest[cap[0].len()..];
            continue;
        }
        if rest.starts_with('.') {
            let Some(cap) = cls_re.captures(rest) else {
                return Err(ScenarioRefusal::new(
                    "invalid-check",
                    section,
                    format!("Invalid .class in HTML selector \"{raw_str}\"."),
                    None,
                    step,
                ));
            };
            let next_cls = match attrs.get("class").and_then(ExactJson::as_str) {
                Some(prev) => format!("{prev} {}", &cap[1]),
                None => cap[1].to_string(),
            };
            attrs.insert("class".to_string(), ExactJson::Str(next_cls));
            rest = &rest[cap[0].len()..];
            continue;
        }
        if rest.starts_with('[') {
            let Some(cap) = attr_re.captures(rest) else {
                return Err(ScenarioRefusal::new(
                    "invalid-check",
                    section,
                    format!("Invalid [attr=value] in HTML selector \"{raw_str}\"."),
                    None,
                    step,
                ));
            };
            let val = cap
                .get(3)
                .or_else(|| cap.get(4))
                .or_else(|| cap.get(5))
                .map(|m| m.as_str())
                .unwrap_or("");
            attrs.insert(cap[1].to_string(), ExactJson::Str(val.to_string()));
            rest = &rest[cap[0].len()..];
            continue;
        }
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!(
                "Unsupported HTML selector syntax \"{rest}\" in \"{raw_str}\". Selectors match one element only (tag, tag#id, or tag[attr=val] — no CSS combinators like >, spaces, or :not(); use html_attr for multi-class elements)."
            ),
            None,
            step,
        ));
    }

    let mut out = ExactObj::new();
    out.insert("tag".to_string(), ExactJson::Str(tag));
    if !attrs.is_empty() {
        out.insert("attributes".to_string(), ExactJson::Object(attrs));
    }
    Ok(ExactJson::Object(out))
}

fn normalize_calls_path(
    raw_path: &ExactJson,
    entry_path: &str,
    section: &str,
    step: Option<usize>,
) -> Result<String, ScenarioRefusal> {
    let Some(s) = raw_path.as_str() else {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            "A calls check needs a nonblank path such as \"/resources/node-store-save\" or \"store.save\".",
            None,
            step,
        ));
    };
    let path = s.trim();
    if path.is_empty() {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            "A calls check needs a nonblank path such as \"/resources/node-store-save\" or \"store.save\".",
            None,
            step,
        ));
    }
    if path.starts_with('/') {
        return Ok(path.to_string());
    }
    if let Some(rest) = path.strip_prefix("internal:") {
        let node = rest.trim();
        if node.is_empty() {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                format!("Invalid internal call target \"{s}\"."),
                None,
                step,
            ));
        }
        return Ok(format!("/internal/{node}"));
    }
    let parts: Vec<&str> = path.split('.').collect();
    if parts.len() == 3 && parts.iter().all(|p| !p.is_empty()) {
        return Ok(format!("/resources/{}-{}-{}", parts[0], parts[1], parts[2]));
    }
    if parts.len() == 2 && parts.iter().all(|p| !p.is_empty()) {
        if let Some(stem) = posix_basename(entry_path).strip_suffix(".prompt.md") {
            return Ok(format!("/resources/{stem}-{}-{}", parts[0], parts[1]));
        }
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!(
                "Cannot infer prompt node for calls shorthand \"{s}\" without a .prompt.md entry_path."
            ),
            None,
            step,
        ));
    }
    Err(ScenarioRefusal::new(
        "invalid-check",
        section,
        format!(
            "Invalid calls path \"{s}\". Use \"/resources/<node>-<resource>-<op>\", \"/internal/<node>\", \"<resource>.<op>\", or \"internal:<node>\"."
        ),
        None,
        step,
    ))
}

fn validate_html_path<'a>(
    raw: Option<&'a ExactJson>,
    head: &str,
    section: &str,
    step: Option<usize>,
) -> Result<&'a str, ScenarioRefusal> {
    let Some(val) = raw else {
        return Ok("/html");
    };
    let Some(s) = val.as_str() else {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!("htmlPath in {head} must be a JSON Pointer such as \"/html\"."),
            None,
            step,
        ));
    };
    if !s.starts_with('/') {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!("htmlPath in {head} must be a JSON Pointer such as \"/html\"."),
            None,
            step,
        ));
    }
    Ok(s)
}

pub(crate) fn expand_tuple_checks<F>(
    tuple: &[ExactJson],
    criterion_id: &str,
    entry_path: &str,
    section: &str,
    step: Option<usize>,
    expand_val: &mut F,
) -> Result<Vec<ExactJson>, ScenarioRefusal>
where
    F: FnMut(&ExactJson, &str) -> Result<ExactJson, ScenarioRefusal>,
{
    if tuple.len() < 2 {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            "A Short JSON check tuple needs at least 2 items.",
            None,
            step,
        ));
    }
    let head = tuple[0].as_str().unwrap_or("");
    if head == "error" && tuple.len() == 3 {
        let norm = normalize_op(&tuple[1], section, step)?;
        let val = expand_val(&tuple[2], &format!("{section}[2]"))?;
        let mut obj = ExactObj::new();
        obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
        obj.insert("target".into(), ExactJson::Str("error".into()));
        obj.insert("path".into(), ExactJson::Str("/code".into()));
        obj.insert("op".into(), ExactJson::Str(norm.op));
        obj.insert("value".into(), val);
        return Ok(vec![ExactJson::Object(obj)]);
    }
    if head == "html_exists" {
        if !(2..=4).contains(&tuple.len()) {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "html_exists tuple takes [\"html_exists\", selector, boolValue?, htmlPath?].",
                None,
                step,
            ));
        }
        let selector = parse_html_selector(&tuple[1], section, step)?;
        let bool_val = if tuple.len() >= 3 {
            tuple[2].js_truthy()
        } else {
            true
        };
        let html_path = validate_html_path(tuple.get(3), "html_exists", section, step)?;
        let mut html = ExactObj::new();
        html.insert("selector".into(), selector);
        html.insert("kind".into(), ExactJson::Str("element".into()));
        let mut obj = ExactObj::new();
        obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
        obj.insert("target".into(), ExactJson::Str("result".into()));
        obj.insert("path".into(), ExactJson::Str(html_path.into()));
        obj.insert("op".into(), ExactJson::Str("exists".into()));
        obj.insert("value".into(), ExactJson::Bool(bool_val));
        obj.insert("html".into(), ExactJson::Object(html));
        return Ok(vec![ExactJson::Object(obj)]);
    }
    if head == "html_text" {
        if !(3..=5).contains(&tuple.len()) {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "html_text tuple takes [\"html_text\", selector, op, value?, htmlPath?].",
                None,
                step,
            ));
        }
        let selector = parse_html_selector(&tuple[1], section, step)?;
        let norm = normalize_op(&tuple[2], section, step)?;
        let val = if tuple.len() >= 4 {
            expand_val(&tuple[3], &format!("{section}[3]"))?
        } else {
            ExactJson::Bool(true)
        };
        if norm.op == "integer_relation" {
            validate_integer_relation_exact(&val, &format!("{section}[3]"), step)?;
        }
        let html_path = validate_html_path(tuple.get(4), "html_text", section, step)?;
        let mut html = ExactObj::new();
        html.insert("selector".into(), selector);
        html.insert("kind".into(), ExactJson::Str("text".into()));
        let mut obj = ExactObj::new();
        obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
        obj.insert("target".into(), ExactJson::Str("result".into()));
        obj.insert("path".into(), ExactJson::Str(html_path.into()));
        obj.insert("op".into(), ExactJson::Str(norm.op));
        if let Some(m) = norm.measure {
            obj.insert("measure".into(), ExactJson::Str(m));
        }
        obj.insert("value".into(), val);
        obj.insert("html".into(), ExactJson::Object(html));
        return Ok(vec![ExactJson::Object(obj)]);
    }
    if head == "html_attr" {
        if !(4..=6).contains(&tuple.len()) {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "html_attr tuple takes [\"html_attr\", selector, attribute, op, value?, htmlPath?].",
                None,
                step,
            ));
        }
        let selector = parse_html_selector(&tuple[1], section, step)?;
        let Some(attribute) = tuple[2].as_str().filter(|s| !s.trim().is_empty()) else {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "html_attr requires a nonblank attribute name.",
                None,
                step,
            ));
        };
        let norm = normalize_op(&tuple[3], section, step)?;
        let val = if tuple.len() >= 5 {
            expand_val(&tuple[4], &format!("{section}[4]"))?
        } else {
            ExactJson::Bool(true)
        };
        if norm.op == "integer_relation" {
            validate_integer_relation_exact(&val, &format!("{section}[4]"), step)?;
        }
        let html_path = validate_html_path(tuple.get(5), "html_attr", section, step)?;
        let mut html = ExactObj::new();
        html.insert("selector".into(), selector);
        html.insert("kind".into(), ExactJson::Str("attribute".into()));
        html.insert("attribute".into(), ExactJson::Str(attribute.into()));
        let mut obj = ExactObj::new();
        obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
        obj.insert("target".into(), ExactJson::Str("result".into()));
        obj.insert("path".into(), ExactJson::Str(html_path.into()));
        obj.insert("op".into(), ExactJson::Str(norm.op));
        if let Some(m) = norm.measure {
            obj.insert("measure".into(), ExactJson::Str(m));
        }
        obj.insert("value".into(), val);
        obj.insert("html".into(), ExactJson::Object(html));
        return Ok(vec![ExactJson::Object(obj)]);
    }
    if head == "html_count" {
        if !(4..=5).contains(&tuple.len()) {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "html_count tuple takes [\"html_count\", cssSelector, op, value, htmlPath?].",
                None,
                step,
            ));
        }
        let Some(css) = tuple[1].as_str().map(str::trim).filter(|s| !s.is_empty()) else {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "html_count requires a nonblank CSS selector string.",
                None,
                step,
            ));
        };
        let norm = normalize_op(&tuple[2], section, step)?;
        let count_op = if norm.op == "equals" {
            "count".to_string()
        } else {
            norm.op
        };
        if !matches!(
            count_op.as_str(),
            "count" | "at_least" | "at_most" | "gt" | "gte" | "lt" | "lte"
        ) {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                format!(
                    "html_count does not support operator \"{count_op}\"; use count (=), at_least (>=), at_most (<=), gt (>), or lt (<)."
                ),
                None,
                step,
            ));
        }
        let val = expand_val(&tuple[3], &format!("{section}[3]"))?;
        let non_neg_int = match &val {
            ExactJson::Int(n) => *n >= 0,
            ExactJson::Float(f) => f.is_finite() && *f >= 0.0 && f.fract() == 0.0,
            _ => false,
        };
        if !non_neg_int {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                format!("{section}[3]"),
                "html_count expected value must be a non-negative integer.",
                None,
                step,
            ));
        }
        let html_path = validate_html_path(tuple.get(4), "html_count", section, step)?;
        let mut html = ExactObj::new();
        html.insert("selector".into(), ExactJson::Str(css.to_string()));
        html.insert("kind".into(), ExactJson::Str("element".into()));
        let mut obj = ExactObj::new();
        obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
        obj.insert("target".into(), ExactJson::Str("result".into()));
        obj.insert("path".into(), ExactJson::Str(html_path.into()));
        obj.insert("op".into(), ExactJson::Str(count_op.clone()));
        if matches!(count_op.as_str(), "at_least" | "at_most") {
            obj.insert("measure".into(), ExactJson::Str("value".into()));
        }
        obj.insert("value".into(), val);
        obj.insert("html".into(), ExactJson::Object(html));
        return Ok(vec![ExactJson::Object(obj)]);
    }
    if head == "html" {
        if !(4..=5).contains(&tuple.len()) || tuple[2].as_str() != Some("labels_include") {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "html helper tuple takes [\"html\", selector, \"labels_include\", [\"Label1\", ...], htmlPath?] (only labels_include is supported, not count; use html_exists, html_text, or html_attr with single-element selectors tag, tag#id, or tag[attr=val] — no >, spaces, or :not()).",
                None,
                step,
            ));
        }
        let selector = parse_html_selector(&tuple[1], section, step)?;
        let labels_val = expand_val(&tuple[3], &format!("{section}[3]"))?;
        let html_path = validate_html_path(tuple.get(4), "html", section, step)?;
        let Some(labels) = labels_val.as_array() else {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "labels_include requires a nonempty array of nonempty strings.",
                None,
                step,
            ));
        };
        if labels.is_empty()
            || labels
                .iter()
                .any(|item| item.as_str().is_none_or(str::is_empty))
        {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                "labels_include requires a nonempty array of nonempty strings.",
                None,
                step,
            ));
        }
        let mut html = ExactObj::new();
        html.insert("selector".into(), selector);
        html.insert("kind".into(), ExactJson::Str("element".into()));
        let mut first = ExactObj::new();
        first.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
        first.insert("target".into(), ExactJson::Str("result".into()));
        first.insert("path".into(), ExactJson::Str(html_path.into()));
        first.insert("op".into(), ExactJson::Str("exists".into()));
        first.insert("value".into(), ExactJson::Bool(true));
        first.insert("html".into(), ExactJson::Object(html));
        let mut out = vec![ExactJson::Object(first)];
        for label in labels {
            let mut item = ExactObj::new();
            item.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
            item.insert("target".into(), ExactJson::Str("result".into()));
            item.insert("path".into(), ExactJson::Str(html_path.into()));
            item.insert("op".into(), ExactJson::Str("contains".into()));
            item.insert("value".into(), label.clone());
            out.push(ExactJson::Object(item));
        }
        return Ok(out);
    }

    if !matches!(head, "result" | "world" | "calls" | "error") {
        let head_disp = tuple[0]
            .as_str()
            .map(String::from)
            .unwrap_or_else(|| stringify_exact_json(&tuple[0], None));
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!(
                "Unknown check target \"{head_disp}\". Allowed targets: result, world, calls, error, html, html_exists, html_text, html_attr, html_count."
            ),
            None,
            step,
        ));
    }
    if !(3..=4).contains(&tuple.len()) {
        let head_json = serde_json::to_string(head).unwrap_or_else(|_| format!("\"{head}\""));
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!("Check tuple for \"{head}\" takes [{head_json}, path, op, value]."),
            None,
            step,
        ));
    }
    let (path, json_path): (String, Option<String>) = if head == "calls" {
        (
            normalize_calls_path(&tuple[1], entry_path, section, step)?,
            None,
        )
    } else {
        match tuple[1].as_str() {
            Some(s) if s.contains("#json:") => {
                let (outer, inner) = s.split_once("#json:").expect("checked");
                if !is_valid_rfc6901_pointer(outer) || !is_valid_rfc6901_pointer(inner) {
                    return Err(ScenarioRefusal::new(
                        "invalid-check",
                        section,
                        format!(
                            "Check path \"{s}\" must use valid RFC 6901 JSON Pointers on both sides of \"#json:\"."
                        ),
                        None,
                        step,
                    ));
                }
                if head == "error" {
                    return Err(ScenarioRefusal::new(
                        "invalid-check",
                        section,
                        "\"#json:\" json_path shorthand is supported on \"result\" and \"world\" targets, not \"error\".",
                        None,
                        step,
                    ));
                }
                (outer.to_string(), Some(inner.to_string()))
            }
            Some(s) if s.is_empty() || s.starts_with('/') => (s.to_string(), None),
            _ => {
                return Err(ScenarioRefusal::new(
                    "invalid-check",
                    section,
                    format!(
                        "Check path \"{}\" must be \"\" or a JSON Pointer starting with \"/\".",
                        stringify_exact_json(&tuple[1], None)
                    ),
                    None,
                    step,
                ));
            }
        }
    };
    let raw_op_str = tuple[2].as_str().unwrap_or("");
    if raw_op_str == "contains_all" || raw_op_str == "includes_all" {
        if head != "result" && head != "world" {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                format!("{raw_op_str} is supported only on \"result\" or \"world\" string paths."),
                None,
                step,
            ));
        }
        if tuple.len() != 4 {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                format!("{raw_op_str} requires an array of substrings as its 4th element."),
                None,
                step,
            ));
        }
        let items_val = expand_val(&tuple[3], &format!("{section}[3]"))?;
        let Some(items) = items_val.as_array() else {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                format!("{raw_op_str} requires a nonempty array of nonempty strings."),
                None,
                step,
            ));
        };
        if items.is_empty() || items.iter().any(|i| i.as_str().is_none_or(str::is_empty)) {
            return Err(ScenarioRefusal::new(
                "invalid-check",
                section,
                format!("{raw_op_str} requires a nonempty array of nonempty strings."),
                None,
                step,
            ));
        }
        return Ok(items
            .iter()
            .map(|sub| {
                let mut obj = ExactObj::new();
                obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
                obj.insert("target".into(), ExactJson::Str(head.into()));
                obj.insert("path".into(), ExactJson::Str(path.clone()));
                if let Some(ref jp) = json_path {
                    obj.insert("json_path".into(), ExactJson::Str(jp.clone()));
                }
                obj.insert("op".into(), ExactJson::Str("contains".into()));
                obj.insert("value".into(), sub.clone());
                ExactJson::Object(obj)
            })
            .collect());
    }

    let norm = normalize_op(&tuple[2], section, step)?;
    if norm.op == "exists" && tuple.len() == 3 {
        let mut obj = ExactObj::new();
        obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
        obj.insert("target".into(), ExactJson::Str(head.into()));
        obj.insert("path".into(), ExactJson::Str(path));
        if let Some(jp) = json_path {
            obj.insert("json_path".into(), ExactJson::Str(jp));
        }
        obj.insert("op".into(), ExactJson::Str("exists".into()));
        obj.insert("value".into(), ExactJson::Bool(true));
        return Ok(vec![ExactJson::Object(obj)]);
    }
    if tuple.len() != 4 {
        return Err(ScenarioRefusal::new(
            "invalid-check",
            section,
            format!(
                "Operator \"{}\" requires a 4th expected value in check tuple.",
                norm.op
            ),
            None,
            step,
        ));
    }
    let val = expand_val(&tuple[3], &format!("{section}[3]"))?;
    if norm.op == "integer_relation" {
        validate_integer_relation_exact(&val, &format!("{section}[3]"), step)?;
    }
    let mut obj = ExactObj::new();
    obj.insert("criterion_id".into(), ExactJson::Str(criterion_id.into()));
    obj.insert("target".into(), ExactJson::Str(head.into()));
    obj.insert("path".into(), ExactJson::Str(path));
    if let Some(jp) = json_path {
        obj.insert("json_path".into(), ExactJson::Str(jp));
    }
    obj.insert("op".into(), ExactJson::Str(norm.op));
    if let Some(m) = norm.measure {
        obj.insert("measure".into(), ExactJson::Str(m));
    }
    obj.insert("value".into(), val);
    Ok(vec![ExactJson::Object(obj)])
}

fn is_py_space(ch: char) -> bool {
    ch.is_whitespace() || matches!(ch, '\x1c'..='\x1f' | '\u{0085}')
}

fn py_strip(text: &str) -> &str {
    text.trim_matches(is_py_space)
}

fn py_words(text: &str) -> String {
    text.split(is_py_space)
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn py_split_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let bytes = text.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < text.len() {
        let ch = text[i..].chars().next().expect("char");
        let is_break = matches!(
            ch,
            '\n' | '\r'
                | '\x0b'
                | '\x0c'
                | '\x1c'
                | '\x1d'
                | '\x1e'
                | '\u{0085}'
                | '\u{2028}'
                | '\u{2029}'
        );
        if is_break {
            lines.push(&text[start..i]);
            if ch == '\r' && bytes.get(i + 1) == Some(&b'\n') {
                i += 2;
            } else {
                i += ch.len_utf8();
            }
            start = i;
        } else {
            i += ch.len_utf8();
        }
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

fn ac_heading_level(line: &str) -> Option<usize> {
    let (level, rest) = if let Some(r) = line.strip_prefix("###") {
        (3usize, r)
    } else {
        let r = line.strip_prefix("##")?;
        (2usize, r)
    };
    let trimmed = rest.trim_start_matches([' ', '\t']);
    if trimmed.len() == rest.len() {
        return None;
    }
    let clean = trimmed
        .trim_end_matches([' ', '\t'])
        .strip_suffix(':')
        .unwrap_or(trimmed.trim_end_matches([' ', '\t']))
        .trim_end_matches([' ', '\t']);
    let mut parts = clean.split([' ', '\t']).filter(|p| !p.is_empty());
    let first = parts.next()?;
    if !first.eq_ignore_ascii_case("acceptance") {
        return None;
    }
    match parts.next() {
        None => Some(level),
        Some(second) if second.eq_ignore_ascii_case("criteria") && parts.next().is_none() => {
            Some(level)
        }
        _ => None,
    }
}

fn find_ac_heading_end_with_level(source: &str) -> Option<(usize, usize)> {
    let mut offset = 0usize;
    for raw_line in source.split_inclusive('\n') {
        let no_nl = raw_line.strip_suffix('\n').unwrap_or(raw_line);
        let line = no_nl.strip_suffix('\r').unwrap_or(no_nl);
        if let Some(level) = ac_heading_level(line) {
            return Some((offset + line.len(), level));
        }
        offset += raw_line.len();
    }
    None
}

fn find_ac_heading_end(source: &str) -> Option<usize> {
    find_ac_heading_end_with_level(source).map(|(end, _)| end)
}

fn parse_numbered_item_line(line: &str) -> Option<(usize, &str)> {
    let bytes = line.as_bytes();
    if bytes.is_empty() || !(b'1'..=b'9').contains(&bytes[0]) {
        return None;
    }
    let mut i = 1usize;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i >= bytes.len() || (bytes[i] != b'.' && bytes[i] != b')') {
        return None;
    }
    let n = line[..i].parse::<usize>().ok()?;
    i += 1;
    let ws_start = i;
    while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
        i += 1;
    }
    if i == ws_start || i >= bytes.len() {
        return None;
    }
    Some((n, &line[i..]))
}

pub fn normalize_line_endings(text: &str) -> String {
    if text.is_empty() {
        return String::new();
    }
    let without_bom = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    if !without_bom.contains('\r') {
        return without_bom.to_string();
    }
    without_bom.replace("\r\n", "\n").replace('\r', "\n")
}

pub fn has_acceptance_heading(text: &str) -> bool {
    let normalized = normalize_line_endings(text);
    if normalized.is_empty() {
        return false;
    }
    find_ac_heading_end(&normalized).is_some()
}

pub fn numbered_story_criteria(source: Option<&str>, require_heading: bool) -> Vec<String> {
    let Some(src) = source else {
        return Vec::new();
    };
    let normalized = normalize_line_endings(src);
    if normalized.is_empty() {
        return Vec::new();
    }
    let heading_end = find_ac_heading_end(&normalized);
    if require_heading && heading_end.is_none() {
        return Vec::new();
    }
    let body = match heading_end {
        Some(idx) => &normalized[idx..],
        None => normalized.as_str(),
    };

    let mut result = Vec::new();
    let mut current: Option<Vec<&str>> = None;
    let mut expected = 1usize;

    for line in py_split_lines(body) {
        if let Some((n, rest)) = parse_numbered_item_line(line) {
            if n != expected {
                if !result.is_empty() || current.is_some() {
                    break;
                }
                continue;
            }
            if let Some(prev) = current.take() {
                result.push(prev.join(" "));
            }
            current = Some(vec![py_strip(rest)]);
            expected += 1;
        } else if let Some(ref mut cur) = current {
            let stripped = py_strip(line);
            if stripped.is_empty() || line.starts_with('#') {
                result.push(cur.join(" "));
                current = None;
            } else {
                cur.push(stripped);
            }
        }
    }
    if let Some(cur) = current {
        result.push(cur.join(" "));
    }
    result
}

fn find_next_heading_offset(body: &str, max_level: usize) -> Option<usize> {
    let mut offset = 0usize;
    for raw_line in body.split_inclusive('\n') {
        let bytes = raw_line.as_bytes();
        let mut hashes = 0usize;
        while hashes < bytes.len() && bytes[hashes] == b'#' {
            hashes += 1;
        }
        if hashes >= 1
            && hashes <= max_level
            && hashes < bytes.len()
            && (bytes[hashes] == b' ' || bytes[hashes] == b'\t')
        {
            return Some(offset);
        }
        offset += raw_line.len();
    }
    None
}

fn parse_bullet_line(line: &str) -> Option<&str> {
    let trimmed = line.trim_start_matches([' ', '\t']);
    let after_marker = trimmed
        .strip_prefix('-')
        .or_else(|| trimmed.strip_prefix('*'))?;
    let rest = after_marker.trim_start_matches([' ', '\t']);
    if rest.len() == after_marker.len() || rest.is_empty() {
        return None;
    }
    Some(rest)
}

pub fn extract_story_criteria(source: Option<&str>) -> Vec<String> {
    let Some(src) = source else {
        return Vec::new();
    };
    let normalized = normalize_line_endings(src);
    if normalized.is_empty() {
        return Vec::new();
    }
    let numbered = numbered_story_criteria(Some(&normalized), false);
    if !numbered.is_empty() {
        return numbered;
    }
    let Some((heading_end, level)) = find_ac_heading_end_with_level(&normalized) else {
        return Vec::new();
    };
    let body = &normalized[heading_end..];
    let section = match find_next_heading_offset(body, level) {
        Some(idx) => &body[..idx],
        None => body,
    };

    let mut bullets: Vec<String> = Vec::new();
    for raw_line in section.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(rest) = parse_bullet_line(line) {
            bullets.push(rest.to_string());
        } else if let Some(last) = bullets.last_mut() {
            last.push('\n');
            last.push_str(line);
        }
    }
    bullets
        .into_iter()
        .map(|item| py_words(&item))
        .filter(|s| !s.is_empty())
        .collect()
}

// Prompt: prompts/pdd-core/discovery.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::core::paths::canonical_repo_path_checked;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreflightRefusal {
    pub path: String,
    pub code: String,
    pub section: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step: Option<usize>,
}

impl PreflightRefusal {
    pub fn simple(
        path: impl Into<String>,
        code: impl Into<String>,
        section: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            path: path.into(),
            code: code.into(),
            section: section.into(),
            message: message.into(),
            hint: None,
            step: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScenarioPreflight {
    pub entry_paths: Vec<String>,
    pub app_maps: Vec<String>,
    pub refusals: Vec<PreflightRefusal>,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AppMapPreflight {
    pub screens: Vec<String>,
    pub refusals: Vec<PreflightRefusal>,
    pub warnings: Vec<String>,
}

const VALID_SHORT_TOP_KEYS: &[&str] = &[
    "schema_version",
    "entry_path",
    "entry_paths",
    "story_path",
    "seeds",
    "initial_world",
    "simulation",
    "$simulation",
    "check_exemptions",
    "context",
    "context_byte_budget",
    "criteria_scope",
    "prompt_mappings",
    "steps",
    "app_maps",
    "description",
    "name",
    "title",
    "id",
    "criteria",
];

const VALID_SHORT_STEP_KEYS: &[&str] = &[
    "id",
    "step_id",
    "op",
    "operation",
    "entry_path",
    "from",
    "input",
    "patch",
    "set",
    "error",
    "expected_error",
    "simulation_overrides",
    "model",
    "checks",
    "description",
    "note",
];

const VALID_CHECK_OPS: &[&str] = &[
    "=",
    "==",
    "!=",
    "<",
    "<=",
    ">",
    ">=",
    "equals",
    "not_equals",
    "equals_ignore_case",
    "contains",
    "contains_all",
    "not_contains",
    "matches",
    "count",
    "len",
    "len>=",
    "len<=",
    "len>",
    "len<",
    "length_at_least",
    "length_at_most",
    "at_least",
    "at_most",
    "lt",
    "lte",
    "gt",
    "gte",
    "integer_relation",
    "exists",
    "not_exists",
    "one_of",
    "all_in",
    "subset",
    "in",
    "type",
    "starts_with",
    "ends_with",
];

fn refusal(path: &str, code: &str, section: &str, message: impl Into<String>) -> PreflightRefusal {
    PreflightRefusal {
        path: path.to_string(),
        code: code.to_string(),
        section: section.to_string(),
        message: message.into(),
        hint: None,
        step: None,
    }
}

fn is_valid_json_pointer(ptr: &str) -> bool {
    if ptr.is_empty() {
        return true;
    }
    if !ptr.starts_with('/') {
        return false;
    }
    let bytes = ptr.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'~' {
            if i + 1 >= bytes.len() || !matches!(bytes[i + 1], b'0' | b'1') {
                return false;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    true
}

fn expand_seed_value(
    val: &Value,
    seeds: &Map<String, Value>,
    visiting: &mut BTreeSet<String>,
    path: &str,
    refusals: &mut Vec<PreflightRefusal>,
) -> Value {
    match val {
        Value::Object(obj) => {
            if obj.len() == 1 {
                for macro_key in ["$use", "$seed", "$from"] {
                    if let Some(target) = obj.get(macro_key).and_then(Value::as_str) {
                        if !visiting.insert(target.to_string()) {
                            refusals.push(refusal(
                                path,
                                "seed-cycle",
                                "seeds",
                                format!("Cycle detected expanding seed \"{target}\""),
                            ));
                            return Value::Null;
                        }
                        let expanded = match seeds.get(target) {
                            Some(seed_val) => {
                                expand_seed_value(seed_val, seeds, visiting, path, refusals)
                            }
                            None => {
                                refusals.push(refusal(
                                    path,
                                    "invalid-document",
                                    "seeds",
                                    format!("Unknown seed reference \"{target}\""),
                                ));
                                Value::Null
                            }
                        };
                        visiting.remove(target);
                        return expanded;
                    }
                }
                if let Some(raw_json) = obj.get("$json").and_then(Value::as_str) {
                    return match serde_json::from_str::<Value>(raw_json) {
                        Ok(v) => v,
                        Err(e) => {
                            refusals.push(refusal(
                                path,
                                "invalid-document",
                                "macros",
                                format!("Invalid $json macro payload: {e}"),
                            ));
                            Value::Null
                        }
                    };
                }
                if obj.contains_key("$step") {
                    return val.clone();
                }
            }
            let mut out = Map::new();
            for (k, v) in obj {
                out.insert(
                    k.clone(),
                    expand_seed_value(v, seeds, visiting, path, refusals),
                );
            }
            Value::Object(out)
        }
        Value::Array(arr) => Value::Array(
            arr.iter()
                .map(|item| expand_seed_value(item, seeds, visiting, path, refusals))
                .collect(),
        ),
        _ => val.clone(),
    }
}

fn validate_check_entry(
    check: &Value,
    path: &str,
    step_label: &str,
    refusals: &mut Vec<PreflightRefusal>,
) {
    if value_contains_step_ref(check) {
        refusals.push(refusal(
            path,
            "invalid-document",
            step_label,
            "$step references are not allowed inside checks; assert expected values directly",
        ));
    }
    if let Some(arr) = check.as_array() {
        if arr.len() < 2 {
            refusals.push(refusal(
                path,
                "invalid-document",
                step_label,
                "Check tuple must have at least 2 elements",
            ));
            return;
        }
        let Some(target) = arr[0].as_str() else {
            refusals.push(refusal(
                path,
                "invalid-document",
                step_label,
                "Check target must be a string",
            ));
            return;
        };
        if matches!(target, "html_exists" | "html_text" | "html_attr" | "html") {
            let op_idx = match target {
                "html_text" => Some(2),
                "html_attr" => Some(3),
                _ => None,
            };
            if let Some(idx) = op_idx {
                if let Some(op) = arr.get(idx).and_then(Value::as_str) {
                    if !VALID_CHECK_OPS.contains(&op) {
                        refusals.push(refusal(
                            path,
                            "invalid-document",
                            step_label,
                            format!("Unknown check operator \"{op}\""),
                        ));
                    }
                }
            }
            return;
        }
        if target == "error" && arr.len() == 3 {
            let Some(op) = arr[1].as_str() else {
                refusals.push(refusal(
                    path,
                    "invalid-document",
                    step_label,
                    "Check operator must be a string",
                ));
                return;
            };
            if !VALID_CHECK_OPS.contains(&op) {
                refusals.push(refusal(
                    path,
                    "invalid-document",
                    step_label,
                    format!("Unknown check operator \"{op}\""),
                ));
            }
            return;
        }
        if arr.len() < 3 || arr.len() > 4 {
            refusals.push(refusal(
                path,
                "invalid-document",
                step_label,
                "Check tuple must have 3 or 4 elements",
            ));
            return;
        }
        let Some(selector) = arr[1].as_str() else {
            refusals.push(refusal(
                path,
                "invalid-document",
                step_label,
                "Check pointer/selector must be a string",
            ));
            return;
        };
        if matches!(target, "result" | "world" | "error") && !is_valid_json_pointer(selector) {
            refusals.push(refusal(
                path,
                "invalid-document",
                step_label,
                format!("Invalid JSON pointer \"{selector}\""),
            ));
        }
        let Some(op) = arr[2].as_str() else {
            refusals.push(refusal(
                path,
                "invalid-document",
                step_label,
                "Check operator must be a string",
            ));
            return;
        };
        if !VALID_CHECK_OPS.contains(&op) {
            refusals.push(refusal(
                path,
                "invalid-document",
                step_label,
                format!("Unknown check operator \"{op}\""),
            ));
        }
    } else if let Some(obj) = check.as_object() {
        if let Some(ptr) = obj.get("pointer").and_then(Value::as_str) {
            if !is_valid_json_pointer(ptr) {
                refusals.push(refusal(
                    path,
                    "invalid-document",
                    step_label,
                    format!("Invalid JSON pointer \"{ptr}\""),
                ));
            }
        }
        if let Some(op) = obj
            .get("op")
            .or_else(|| obj.get("operator"))
            .and_then(Value::as_str)
        {
            if !VALID_CHECK_OPS.contains(&op) {
                refusals.push(refusal(
                    path,
                    "invalid-document",
                    step_label,
                    format!("Unknown check operator \"{op}\""),
                ));
            }
        }
    } else {
        refusals.push(refusal(
            path,
            "invalid-document",
            step_label,
            "Check entry must be a tuple array or object",
        ));
    }
}

pub fn preflight_scenario_json(
    path: &str,
    raw_text: &str,
    story_path: Option<&str>,
    _story_text: Option<&str>,
    visible_files: &BTreeSet<String>,
) -> ScenarioPreflight {
    let mut entry_paths_set = BTreeSet::new();
    let mut app_maps_set = BTreeSet::new();
    let mut refusals = Vec::new();
    let mut warnings = Vec::new();

    let parsed: Value = match serde_json::from_str(raw_text) {
        Ok(v) => v,
        Err(e) => {
            refusals.push(refusal(
                path,
                "invalid-json",
                "parse",
                format!("Invalid JSON: {e}"),
            ));
            return ScenarioPreflight {
                entry_paths: Vec::new(),
                app_maps: Vec::new(),
                refusals,
                warnings,
            };
        }
    };

    let Some(root) = parsed.as_object() else {
        refusals.push(refusal(
            path,
            "invalid-document",
            "root",
            "Scenario root must be a JSON object",
        ));
        return ScenarioPreflight {
            entry_paths: Vec::new(),
            app_maps: Vec::new(),
            refusals,
            warnings,
        };
    };

    let schema_ver = root.get("schema_version").and_then(Value::as_str);
    let has_v1_required = root.contains_key("schema_version")
        || root.contains_key("criteria")
        || root.contains_key("initial_world")
        || root.contains_key("steps");
    if !has_v1_required {
        refusals.push(refusal(
            path,
            "invalid-document",
            "scenario",
            "The test has no \"schema_version\", \"criteria\", \"initial_world\", \"steps\".",
        ));
        return ScenarioPreflight {
            entry_paths: Vec::new(),
            app_maps: Vec::new(),
            refusals,
            warnings,
        };
    }
    let is_short = schema_ver.is_none() || schema_ver == Some("pdd.scenario.short.v1");
    let is_v1 = schema_ver == Some("prompt-runtime.program-scenario.v1");

    if !is_short && !is_v1 {
        refusals.push(refusal(
            path,
            "invalid-document",
            "schema_version",
            format!(
                "Unsupported schema_version \"{}\"",
                schema_ver.unwrap_or("<non-string>")
            ),
        ));
        return ScenarioPreflight {
            entry_paths: Vec::new(),
            app_maps: Vec::new(),
            refusals,
            warnings,
        };
    }

    if let Some(declared_story) = root.get("story_path").and_then(Value::as_str) {
        if let Some(expected_story) = story_path {
            if declared_story != expected_story {
                refusals.push(refusal(
                    path,
                    "story-mismatch",
                    "story_path",
                    format!(
                        "story_path \"{declared_story}\" does not match paired Story \"{expected_story}\""
                    ),
                ));
            }
        }
    }

    if let Some(am_arr) = root.get("app_maps").and_then(Value::as_array) {
        for item in am_arr {
            if let Some(s) = item.as_str() {
                if canonical_repo_path_checked(s).is_ok() {
                    app_maps_set.insert(s.to_string());
                }
            }
        }
    }

    if let Some(ep) = root.get("entry_path").and_then(Value::as_str) {
        entry_paths_set.insert(ep.to_string());
    }

    let empty_seeds = Map::new();
    let seeds = root
        .get("seeds")
        .and_then(Value::as_object)
        .unwrap_or(&empty_seeds);

    if is_short {
        for key in root.keys() {
            if !VALID_SHORT_TOP_KEYS.contains(&key.as_str()) {
                refusals.push(refusal(
                    path,
                    "invalid-document",
                    "root",
                    format!("Unknown top-level key \"{key}\""),
                ));
            }
        }
        for (seed_name, seed_val) in seeds {
            let mut visiting = BTreeSet::new();
            visiting.insert(seed_name.clone());
            let _ = expand_seed_value(seed_val, seeds, &mut visiting, path, &mut refusals);
        }
        if let Some(iw) = root.get("initial_world") {
            let mut visiting = BTreeSet::new();
            let _ = expand_seed_value(iw, seeds, &mut visiting, path, &mut refusals);
        }
    }

    match root.get("steps").and_then(Value::as_array) {
        None => {
            refusals.push(refusal(
                path,
                "invalid-document",
                "steps",
                "Scenario must include a non-empty steps array",
            ));
        }
        Some(steps) if steps.is_empty() => {
            refusals.push(refusal(
                path,
                "invalid-document",
                "steps",
                "Scenario steps array must not be empty",
            ));
        }
        Some(steps) => {
            for (idx, step) in steps.iter().enumerate() {
                let step_label = format!("steps[{idx}]");
                let Some(s_obj) = step.as_object() else {
                    refusals.push(refusal(
                        path,
                        "invalid-document",
                        &step_label,
                        "Step must be a JSON object",
                    ));
                    continue;
                };
                if let Some(ep) = s_obj.get("entry_path").and_then(Value::as_str) {
                    entry_paths_set.insert(ep.to_string());
                }
                if is_short {
                    for key in s_obj.keys() {
                        if !VALID_SHORT_STEP_KEYS.contains(&key.as_str()) {
                            refusals.push(refusal(
                                path,
                                "invalid-document",
                                &step_label,
                                format!("Unknown step key \"{key}\""),
                            ));
                        }
                    }
                    if s_obj.contains_key("from") && s_obj.contains_key("input") {
                        refusals.push(refusal(
                            path,
                            "invalid-document",
                            &step_label,
                            "Step cannot specify both \"from\" and \"input\"",
                        ));
                    }
                    if let Some(from_seed) = s_obj.get("from").and_then(Value::as_str) {
                        if !seeds.contains_key(from_seed) {
                            refusals.push(refusal(
                                path,
                                "invalid-document",
                                &step_label,
                                format!("Step references unknown seed \"{from_seed}\""),
                            ));
                        }
                    }
                    if let Some(inp) = s_obj.get("input") {
                        let mut visiting = BTreeSet::new();
                        let _ = expand_seed_value(inp, seeds, &mut visiting, path, &mut refusals);
                    }
                    if let Some(patch) = s_obj.get("patch").and_then(Value::as_object) {
                        for (pk, pv) in patch {
                            if pv.is_null() {
                                warnings.push(format!(
                                    "{path} {step_label}: [patch-null-deletes-key] patch sets \"{pk}\" to null (deletes key)"
                                ));
                            }
                        }
                    }
                    if let Some(checks_val) = s_obj.get("checks") {
                        if let Some(c_obj) = checks_val.as_object() {
                            for (_cid, list) in c_obj {
                                if let Some(arr) = list.as_array() {
                                    for c in arr {
                                        validate_check_entry(c, path, &step_label, &mut refusals);
                                    }
                                } else {
                                    refusals.push(refusal(
                                        path,
                                        "invalid-document",
                                        &step_label,
                                        "Checks criterion entry must be an array",
                                    ));
                                }
                            }
                        } else if let Some(c_arr) = checks_val.as_array() {
                            for c in c_arr {
                                validate_check_entry(c, path, &step_label, &mut refusals);
                            }
                        } else {
                            refusals.push(refusal(
                                path,
                                "invalid-document",
                                &step_label,
                                "Step checks must be an object or array",
                            ));
                        }
                    }
                }
            }
        }
    }

    let mut valid_entry_paths = BTreeSet::new();
    for ep in &entry_paths_set {
        let ok_canon = canonical_repo_path_checked(ep).is_ok();
        let is_prompt = ep.to_ascii_lowercase().ends_with(".prompt.md");
        if !ok_canon || !is_prompt || !visible_files.contains(ep) {
            refusals.push(refusal(
                path,
                "entry-missing",
                "entry_path",
                format!("Entry prompt \"{ep}\" is not a Git-visible .prompt.md file"),
            ));
        } else {
            valid_entry_paths.insert(ep.clone());
        }
    }

    warnings.sort();
    warnings.dedup();

    ScenarioPreflight {
        entry_paths: valid_entry_paths.into_iter().collect(),
        app_maps: app_maps_set.into_iter().collect(),
        refusals,
        warnings,
    }
}

fn pointer_resolves_in_schema(ptr: &str, state_schema: &Map<String, Value>) -> Option<String> {
    let rest = ptr.strip_prefix("/state/")?;
    let parts: Vec<&str> = rest.split('/').collect();
    let mut current: Option<&Value> = state_schema.get("properties");
    let mut cur_map = if let Some(Value::Object(props)) = current {
        props
    } else {
        state_schema
    };
    let mut last_val: Option<&Value> = None;
    for (i, seg) in parts.iter().enumerate() {
        let val = cur_map.get(*seg)?;
        last_val = Some(val);
        if i + 1 < parts.len() {
            if let Some(Value::Object(next_props)) = val.get("properties") {
                cur_map = next_props;
            } else if let Some(Value::Object(next_obj)) =
                Some(val).and_then(|v| v.as_object().map(|_| v))
            {
                cur_map = next_obj;
            } else {
                return None;
            }
        }
        current = Some(val);
    }
    let _ = current;
    last_val
        .and_then(|v| v.get("type").and_then(Value::as_str))
        .map(str::to_string)
        .or_else(|| Some("any".to_string()))
}

pub fn preflight_app_map_json(
    path: &str,
    raw_text: &str,
    visible_files: &BTreeSet<String>,
) -> AppMapPreflight {
    let mut screens_out = Vec::new();
    let mut refusals = Vec::new();
    let warnings = Vec::new();

    let parsed: Value = match serde_json::from_str(raw_text) {
        Ok(v) => v,
        Err(e) => {
            refusals.push(refusal(
                path,
                "invalid-json",
                "parse",
                format!("Invalid app-map JSON: {e}"),
            ));
            return AppMapPreflight {
                screens: screens_out,
                refusals,
                warnings,
            };
        }
    };

    let Some(root) = parsed.as_object() else {
        refusals.push(refusal(
            path,
            "invalid-document",
            "root",
            "App-map root must be a JSON object",
        ));
        return AppMapPreflight {
            screens: screens_out,
            refusals,
            warnings,
        };
    };

    let schema_ver = root.get("schema_version").and_then(Value::as_str);
    let valid_ver = schema_ver.is_none()
        || schema_ver == Some("prompt-runtime.app-map.v1")
        || schema_ver == Some("prompt-runtime.app-map.v2");
    if !valid_ver {
        refusals.push(refusal(
            path,
            "invalid-document",
            "schema_version",
            format!(
                "Unsupported app-map schema_version \"{}\"",
                schema_ver.unwrap_or("<non-string>")
            ),
        ));
        return AppMapPreflight {
            screens: screens_out,
            refusals,
            warnings,
        };
    }

    let state_schema_obj = match root.get("state_schema") {
        None | Some(Value::Null) => None,
        Some(Value::Object(obj)) => Some(obj),
        Some(_) => {
            refusals.push(refusal(
                path,
                "invalid-document",
                "state_schema",
                "state_schema must be a JSON object",
            ));
            None
        }
    };

    match root.get("screens").and_then(Value::as_array) {
        Some(screens) if !screens.is_empty() => {
            for (idx, screen) in screens.iter().enumerate() {
                let sec = format!("screens[{idx}]");
                let Some(s_obj) = screen.as_object() else {
                    refusals.push(refusal(
                        path,
                        "invalid-document",
                        &sec,
                        "Screen entry must be an object",
                    ));
                    continue;
                };
                match s_obj.get("prompt_path").and_then(Value::as_str) {
                    Some(pp)
                        if canonical_repo_path_checked(pp).is_ok()
                            && visible_files.contains(pp) =>
                    {
                        screens_out.push(pp.to_string());
                    }
                    Some(pp) => {
                        refusals.push(refusal(
                            path,
                            "entry-missing",
                            &sec,
                            format!("Screen prompt_path \"{pp}\" is not in Git-visible files"),
                        ));
                    }
                    None => {
                        refusals.push(refusal(
                            path,
                            "invalid-document",
                            &sec,
                            "Screen entry missing prompt_path",
                        ));
                    }
                }
                if let Some(schema) = state_schema_obj {
                    let mut state_ptrs = Vec::new();
                    collect_state_pointers(screen, &mut state_ptrs);
                    for sp in state_ptrs {
                        if pointer_resolves_in_schema(&sp, schema).is_none() {
                            refusals.push(refusal(
                                path,
                                "invalid-document",
                                &sec,
                                format!("State pointer \"{sp}\" does not resolve in state_schema"),
                            ));
                        }
                    }
                }
            }
        }
        _ => {
            refusals.push(refusal(
                path,
                "invalid-document",
                "screens",
                "App-map must declare a non-empty screens array",
            ));
        }
    }

    if let Some(timers_val) = root.get("timers") {
        if !timers_val.is_null() {
            match timers_val.as_array() {
                None => refusals.push(refusal(
                    path,
                    "invalid-document",
                    "timers",
                    "timers must be an array",
                )),
                Some(timers) => {
                    if timers.len() > 16 {
                        refusals.push(refusal(
                            path,
                            "invalid-document",
                            "timers",
                            "timers exceeds maximum of 16 entries",
                        ));
                    }
                    for (idx, timer) in timers.iter().enumerate() {
                        let sec = format!("timers[{idx}]");
                        let Some(t_obj) = timer.as_object() else {
                            refusals.push(refusal(
                                path,
                                "invalid-document",
                                &sec,
                                "Timer entry must be an object",
                            ));
                            continue;
                        };
                        match t_obj.get("interval_ms").and_then(Value::as_i64) {
                            Some(ms) if (1_000..=3_600_000).contains(&ms) => {}
                            _ => refusals.push(refusal(
                                path,
                                "invalid-document",
                                &sec,
                                "Timer interval_ms must be an integer in 1000..=3600000",
                            )),
                        }
                        if let Some(ep) = t_obj.get("enabled_pointer").and_then(Value::as_str) {
                            if !is_valid_json_pointer(ep) {
                                refusals.push(refusal(
                                    path,
                                    "invalid-document",
                                    &sec,
                                    format!("Invalid enabled_pointer \"{ep}\""),
                                ));
                            } else if let Some(schema) = state_schema_obj {
                                if ep.starts_with("/state/") {
                                    match pointer_resolves_in_schema(ep, schema).as_deref() {
                                        Some("boolean") | Some("any") => {}
                                        _ => refusals.push(refusal(
                                            path,
                                            "invalid-document",
                                            &sec,
                                            format!("enabled_pointer \"{ep}\" must resolve to boolean in state_schema"),
                                        )),
                                    }
                                }
                            }
                        }
                        if let Some(gp) = t_obj.get("generation_pointer").and_then(Value::as_str) {
                            if !is_valid_json_pointer(gp) {
                                refusals.push(refusal(
                                    path,
                                    "invalid-document",
                                    &sec,
                                    format!("Invalid generation_pointer \"{gp}\""),
                                ));
                            } else if let Some(schema) = state_schema_obj {
                                if gp.starts_with("/state/") {
                                    match pointer_resolves_in_schema(gp, schema).as_deref() {
                                        Some("integer") | Some("number") | Some("any") => {}
                                        _ => refusals.push(refusal(
                                            path,
                                            "invalid-document",
                                            &sec,
                                            format!("generation_pointer \"{gp}\" must resolve to integer in state_schema"),
                                        )),
                                    }
                                }
                            }
                        }
                        let handler_prompt = t_obj
                            .get("prompt_path")
                            .or_else(|| t_obj.get("handler").and_then(|h| h.get("prompt_path")))
                            .and_then(Value::as_str);
                        match handler_prompt {
                            Some(hp)
                                if canonical_repo_path_checked(hp).is_ok()
                                    && visible_files.contains(hp) => {}
                            Some(hp) => refusals.push(refusal(
                                path,
                                "entry-missing",
                                &sec,
                                format!("Timer handler prompt_path \"{hp}\" is not in Git-visible files"),
                            )),
                            None => refusals.push(refusal(
                                path,
                                "invalid-document",
                                &sec,
                                "Timer missing handler prompt_path",
                            )),
                        }
                    }
                }
            }
        }
    }

    screens_out.sort();
    screens_out.dedup();
    AppMapPreflight {
        screens: screens_out,
        refusals,
        warnings,
    }
}

fn collect_state_pointers(val: &Value, out: &mut Vec<String>) {
    match val {
        Value::String(s) if s.starts_with("/state/") => out.push(s.clone()),
        Value::Array(arr) => {
            for v in arr {
                collect_state_pointers(v, out);
            }
        }
        Value::Object(obj) => {
            for v in obj.values() {
                collect_state_pointers(v, out);
            }
        }
        _ => {}
    }
}

pub fn discover_app_map_paths(
    visible_files: &BTreeSet<String>,
    scenario_app_maps: &BTreeSet<String>,
) -> Vec<String> {
    let mut out = BTreeSet::new();
    for f in visible_files {
        if crate::core::discovery::is_fixture_project_path(f) {
            continue;
        }
        if f == "app-map.json" || (f.starts_with("app/maps/") && f.ends_with(".json")) {
            out.insert(f.clone());
        }
    }
    for f in scenario_app_maps {
        if visible_files.contains(f) && !crate::core::discovery::is_fixture_project_path(f) {
            out.insert(f.clone());
        }
    }
    out.into_iter().collect()
}

pub fn sort_and_dedup_refusals(refusals: &mut Vec<PreflightRefusal>) {
    refusals.sort_by(|a, b| {
        (&a.path, &a.code, &a.section, &a.message).cmp(&(&b.path, &b.code, &b.section, &b.message))
    });
    refusals.dedup();
}

pub fn build_story_text_map(entries: Vec<(String, String)>) -> BTreeMap<String, String> {
    entries.into_iter().collect()
}

fn value_contains_step_ref(v: &Value) -> bool {
    match v {
        Value::String(s) => s.starts_with("$step.") || s == "$step",
        Value::Array(arr) => arr.iter().any(value_contains_step_ref),
        Value::Object(map) => map
            .iter()
            .any(|(k, val)| k == "$step" || value_contains_step_ref(val)),
        _ => false,
    }
}

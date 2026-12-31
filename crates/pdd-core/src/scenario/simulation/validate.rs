// Prompt: prompts/cli/scenario-compile.prompt.md

use super::adapter::validate_adapter_binding_offline;
use super::sql::validate_sql_binding_offline;
use super::{
    first_nonfinite_float, format_field_list, lookup_world_value, normalize_port_write_binding,
    require_pointer, validate_result_slot, validate_template_value, world_has_unresolved_seed,
    BindingKind, FileReader, OpExtractor, BLOB_FIELDS, COMPUTE_FIELDS, FIXTURE_FIELDS,
    OVERRIDE_FIELDS, PORT_FIELDS, STATE_FIELDS, UNUSED_PORT_POINTERS,
};
use crate::scenario::checks::ScenarioRefusal;
use crate::scenario::exact_json::{ExactJson, ExactObj};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::OnceLock;

fn validate_binding_fields(
    fields: &Map<String, Value>,
    kind: BindingKind,
    indexed: bool,
    action: &str,
    section: &str,
    legacy_reason: bool,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let mut expected = match kind {
        BindingKind::Compute | BindingKind::Clock => COMPUTE_FIELDS.to_vec(),
        BindingKind::Fixture => FIXTURE_FIELDS.to_vec(),
        BindingKind::Blob => BLOB_FIELDS.to_vec(),
        BindingKind::Port => PORT_FIELDS.to_vec(),
        _ => STATE_FIELDS.to_vec(),
    };
    if indexed {
        expected.push("world_pointer");
        if fields.contains_key("log_world_pointer") {
            expected.push("log_world_pointer");
        }
    }
    let mut extra = Vec::new();
    for (name, value) in fields {
        if (legacy_reason && name == "bypass_reason")
            || (kind == BindingKind::Port
                && value.is_null()
                && UNUSED_PORT_POINTERS.contains(&name.as_str()))
        {
            continue;
        }
        if !expected.contains(&name.as_str()) {
            extra.push(name.as_str());
        }
    }
    let mut missing: Vec<&str> = expected
        .iter()
        .copied()
        .filter(|key| !fields.contains_key(*key))
        .collect();
    if extra.is_empty() && missing.is_empty() {
        return Ok(());
    }
    extra.sort_unstable();
    missing.sort_unstable();
    let guidance = match kind {
        BindingKind::Port => {
            " port.write accepts action, world_pointer and result_template; unused key/value/item/result pointer fields must be absent or null."
        }
        BindingKind::Fixture => {
            " fixture.lookup requires action, cases, result_template and result_value_pointer (plus world_pointer when indexed); use result_template null and result_value_pointer \"\" for a complete root reply."
        }
        _ => "",
    };
    Err(ScenarioRefusal::new(
        "invalid-simulation-binding",
        section,
        format!(
            "{action} binding has unexpected fields {} and missing fields {}.{guidance}",
            format_field_list(&extra),
            format_field_list(&missing),
        ),
        None,
        step,
    ))
}

pub fn is_valid_clock_instant(value: &Value) -> bool {
    if let Some(text) = value.as_str() {
        static UTC_RE: OnceLock<Regex> = OnceLock::new();
        let re = UTC_RE.get_or_init(|| {
            Regex::new(
                r"\A([0-9]{4})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-5][0-9])(?:\.[0-9]{1,6})?(?:Z|\+00:00)\z",
            )
            .expect("fixed UTC timestamp regex")
        });
        let Some(caps) = re.captures(text) else {
            return false;
        };
        let year: u32 = caps[1].parse().unwrap_or(0);
        let month: u32 = caps[2].parse().unwrap_or(0);
        let day: u32 = caps[3].parse().unwrap_or(0);
        let hour: u32 = caps[4].parse().unwrap_or(99);
        let minute: u32 = caps[5].parse().unwrap_or(99);
        let second: u32 = caps[6].parse().unwrap_or(99);
        let leap =
            (year.is_multiple_of(4) && !year.is_multiple_of(100)) || year.is_multiple_of(400);
        let max_day = match month {
            1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
            4 | 6 | 9 | 11 => 30,
            2 if leap => 29,
            2 => 28,
            _ => return false,
        };
        (1..=9999).contains(&year)
            && (1..=max_day).contains(&day)
            && hour <= 23
            && minute <= 59
            && second <= 59
    } else if let Some(raw) = value.as_f64().filter(|v| v.is_finite()) {
        (-62_135_596_801.0..=253_402_300_800.0).contains(&raw)
    } else {
        false
    }
}

fn validate_world_container(
    world: Option<&Value>,
    ptr: &str,
    section: &str,
    field: &str,
    description: &str,
    predicate: impl Fn(&Value) -> bool,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    let Some(world) = world else {
        return Ok(());
    };
    if !world.is_object() {
        return Ok(());
    }
    let unresolved_seed = world_has_unresolved_seed(world);
    match lookup_world_value(world, ptr) {
        Some(val) if predicate(val) => Ok(()),
        Some(_) => Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.{field}"),
            format!("initial_world at \"{ptr}\" must be {description}."),
            None,
            step,
        )),
        None if unresolved_seed => Ok(()),
        None => Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.{field}"),
            format!("initial_world is missing \"{ptr}\" (must be {description})."),
            None,
            step,
        )),
    }
}

fn validate_fixture_cases_offline(
    cases: &Value,
    indexed: bool,
    section: &str,
    step: Option<usize>,
) -> Result<(), ScenarioRefusal> {
    const MAX_CASES: usize = 1024;
    let Some(rows) = cases.as_array() else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.cases"),
            "fixture.lookup \"cases\" must be a JSON array.",
            None,
            step,
        ));
    };
    if rows.len() > MAX_CASES {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.cases"),
            format!("fixture.lookup \"cases\" exceeds maximum of {MAX_CASES} entries."),
            None,
            step,
        ));
    }
    let required: &[&str] = if indexed {
        &["args", "call_index", "result"]
    } else {
        &["args", "result"]
    };
    let mut seen_indices: HashSet<u64> = HashSet::new();
    let mut seen_args: Vec<&Value> = Vec::with_capacity(rows.len());
    for (idx, row) in rows.iter().enumerate() {
        let place = format!("{section}.cases[{idx}]");
        let Some(fields) = row.as_object() else {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                place,
                format!(
                    "cases[{idx}] must be a JSON object with fields {}.",
                    format_field_list(required)
                ),
                None,
                step,
            ));
        };
        if indexed && !fields.contains_key("call_index") {
            return Err(super::missing_call_index(section, idx, step));
        }
        let mut extra: Vec<&str> = fields
            .keys()
            .map(String::as_str)
            .filter(|k| !required.contains(k))
            .collect();
        let mut missing: Vec<&str> = required
            .iter()
            .copied()
            .filter(|k| !fields.contains_key(*k))
            .collect();
        if !extra.is_empty() || !missing.is_empty() {
            extra.sort_unstable();
            missing.sort_unstable();
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                place,
                format!(
                    "cases[{idx}] has unexpected fields {} and missing fields {}.",
                    format_field_list(&extra),
                    format_field_list(&missing),
                ),
                None,
                step,
            ));
        }
        if !row["args"].is_object() {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{place}.args"),
                format!("cases[{idx}].args must be a JSON object."),
                None,
                step,
            ));
        }
        if let Some(nf) = first_nonfinite_float(&row["args"]) {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{place}.args"),
                format!("Out of range float values are not JSON compliant: {nf}"),
                None,
                step,
            ));
        }
        if let Some(nf) = first_nonfinite_float(&row["result"]) {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{place}.result"),
                format!("Out of range float values are not JSON compliant: {nf}"),
                None,
                step,
            ));
        }
        if indexed {
            let Some(ci) = row["call_index"]
                .as_u64()
                .filter(|n| (1..=MAX_CASES as u64).contains(n))
            else {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{place}.call_index"),
                    format!(
                        "cases[{idx}].call_index must be a one-based integer between 1 and {MAX_CASES}."
                    ),
                    None,
                    step,
                ));
            };
            if !seen_indices.insert(ci) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{place}.call_index"),
                    format!("Duplicate fixture.lookup call_index {ci}."),
                    None,
                    step,
                ));
            }
        } else {
            if seen_args.iter().any(|prev| *prev == &row["args"]) {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{place}.args"),
                    format!("Duplicate fixture.lookup case args at cases[{idx}]."),
                    None,
                    step,
                ));
            }
            seen_args.push(&row["args"]);
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_structural_binding_offline(
    operation: &str,
    raw_binding: &Value,
    world: Option<&Value>,
    section: &str,
    step: Option<usize>,
    read_file: Option<&mut FileReader<'_>>,
    extract_ops: Option<&OpExtractor<'_>>,
    declared_deps: Option<&BTreeSet<String>>,
) -> Result<(), ScenarioRefusal> {
    let normalized = normalize_port_write_binding(raw_binding);
    let binding = &normalized;
    let Some(fields) = binding.as_object() else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!("{section}: simulation binding must be a JSON object."),
            None,
            step,
        ));
    };

    let action_opt = binding.get("action").and_then(Value::as_str);
    if fields.contains_key("bypass_reason") {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.bypass_reason"),
            "Global bypass_reason is unsupported; use a criterion-scoped step simulation_override for deliberate failure simulation.",
            None,
            step,
        ));
    }

    let Some(action) = action_opt else {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!("{section}: simulation binding requires a string \"action\"."),
            None,
            step,
        ));
    };

    let kind = BindingKind::from_action(action);
    match kind {
        BindingKind::Unknown => {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.action"),
                format!(
                    "Unknown simulation action \"{action}\". Supported actions: prompt.mapping-required, fake.prompt, http.prompt, port.prompt, service.prompt, compute, clock.now, fixture.lookup, sql.execute, blob.read|write|stat, port.write, world.read|write, collection.get|get-or-null|merge, key-value.get|put."
                ),
                None,
                step,
            ));
        }
        BindingKind::MappingRequired => {
            let valid_msg = binding
                .get("message")
                .and_then(Value::as_str)
                .is_some_and(|t| !t.trim().is_empty() && t.chars().count() <= 8192);
            if fields.len() != 2 || !valid_msg {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "prompt.mapping-required requires only \"action\" and a non-empty \"message\" up to 8192 characters.",
                    None,
                    step,
                ));
            }
            return Ok(());
        }
        BindingKind::Adapter => {
            return validate_adapter_binding_offline(
                action,
                binding,
                fields,
                section,
                step,
                read_file,
                extract_ops,
            );
        }
        BindingKind::Service => {
            if fields.len() != 1 {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    "service.prompt accepts only the \"action\" field.",
                    None,
                    step,
                ));
            }
            return Ok(());
        }
        BindingKind::Sql => {
            return validate_sql_binding_offline(
                binding,
                fields,
                world,
                section,
                step,
                read_file,
                declared_deps,
            );
        }
        _ => {}
    }

    let indexed = kind == BindingKind::Fixture && fields.contains_key("world_pointer");
    validate_binding_fields(fields, kind, indexed, action, section, false, step)?;

    match kind {
        BindingKind::Compute => {
            if !operation.starts_with("compute.") {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    section,
                    format!(
                        "Simulation action \"compute\" can only bind a \"compute.*\" operation (got \"{operation}\")."
                    ),
                    None,
                    step,
                ));
            }
        }
        BindingKind::Clock => {
            if binding
                .get("result_value_pointer")
                .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.result_value_pointer"),
                    "clock.now requires a non-null result_value_pointer.",
                    None,
                    step,
                ));
            }
            if let Some(clock_val) = world.and_then(|w| w.get("clock")) {
                let valid_clock = clock_val
                    .as_object()
                    .is_some_and(|co| co.get("now").is_none_or(is_valid_clock_instant));
                if !valid_clock {
                    return Err(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        "initial_world.clock",
                        "initial_world.clock must be an object whose optional \"now\" is an ISO-8601 UTC timestamp string or finite epoch seconds.",
                        Some("Set initial_world.clock to {\"now\": \"2026-01-01T00:00:00Z\"} (or {\"now\": <epoch seconds>}).".to_string()),
                        step,
                    ));
                }
            }
        }
        BindingKind::Fixture => {
            validate_fixture_cases_offline(&binding["cases"], indexed, section, step)?;
            if binding
                .get("result_value_pointer")
                .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.result_value_pointer"),
                    "fixture.lookup requires a non-null string result_value_pointer (use \"\" with result_template: null for a complete root reply).",
                    None,
                    step,
                ));
            }
            if indexed {
                let wp = require_pointer(binding, section, "world_pointer", step)?;
                validate_world_container(
                    world,
                    wp,
                    section,
                    "world_pointer",
                    "an integer fixture counter between 0 and 1000",
                    |v| v.as_i64().is_some_and(|n| (0..=1000).contains(&n)),
                    step,
                )?;
                if fields.contains_key("log_world_pointer") {
                    let lwp = require_pointer(binding, section, "log_world_pointer", step)?;
                    validate_world_container(
                        world,
                        lwp,
                        section,
                        "log_world_pointer",
                        "a JSON array",
                        Value::is_array,
                        step,
                    )?;
                }
            }
        }
        BindingKind::Port => {
            let wp = require_pointer(binding, section, "world_pointer", step)?;
            validate_world_container(
                world,
                wp,
                section,
                "world_pointer",
                "a JSON array for port.write",
                Value::is_array,
                step,
            )?;
        }
        BindingKind::Blob => {
            let wp = require_pointer(binding, section, "world_pointer", step)?;
            validate_world_container(
                world,
                wp,
                section,
                "world_pointer",
                "a JSON object for blob storage",
                Value::is_object,
                step,
            )?;
            let path_ptr = require_pointer(binding, section, "path_argument_pointer", step)?;
            if path_ptr.is_empty() {
                return Err(ScenarioRefusal::new(
                    "invalid-pointer",
                    format!("{section}.path_argument_pointer"),
                    "blob path_argument_pointer must be a non-empty RFC 6901 pointer (e.g. \"/path\").",
                    None,
                    step,
                ));
            }
            let content = binding
                .get("content_argument_pointer")
                .unwrap_or(&Value::Null);
            if (action == "blob.write") == content.is_null() {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.content_argument_pointer"),
                    if action == "blob.write" {
                        "blob.write requires a non-null content_argument_pointer."
                    } else {
                        "blob.read/blob.stat require content_argument_pointer to be null."
                    },
                    None,
                    step,
                ));
            }
            if action == "blob.write" {
                require_pointer(binding, section, "content_argument_pointer", step)?;
            } else if binding
                .get("result_value_pointer")
                .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.result_value_pointer"),
                    format!("{action} requires a non-null result_value_pointer."),
                    None,
                    step,
                ));
            }
        }
        BindingKind::World | BindingKind::Collection | BindingKind::KeyValue => {
            require_pointer(binding, section, "world_pointer", step)?;
            if kind != BindingKind::World
                || binding
                    .get("key_argument_pointer")
                    .is_some_and(|v| !v.is_null())
            {
                require_pointer(binding, section, "key_argument_pointer", step)?;
            }
            for field in [
                "value_argument_pointer",
                "item_key_pointer",
                "item_value_pointer",
            ] {
                if binding.get(field).is_some_and(|v| !v.is_null()) {
                    require_pointer(binding, section, field, step)?;
                }
            }
            if kind == BindingKind::Collection
                && binding.get("item_key_pointer").is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.item_key_pointer"),
                    format!("{action} requires a non-null item_key_pointer."),
                    None,
                    step,
                ));
            }
            if matches!(action, "collection.merge" | "key-value.put")
                && binding
                    .get("value_argument_pointer")
                    .is_none_or(Value::is_null)
            {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.value_argument_pointer"),
                    format!("{action} requires a non-null value_argument_pointer."),
                    None,
                    step,
                ));
            }
        }
        _ => {}
    }

    validate_result_slot(binding, section, step)?;

    if let Some(template) = binding.get("result_template") {
        validate_template_value(template, format!("{section}.result_template"), step)?;
    }

    Ok(())
}

#[derive(Clone, Copy)]
struct ResourceReq<'a> {
    operation: &'a str,
    action: &'a str,
    kinds: &'static [&'static str],
    unindexed_fixture: bool,
}

fn required_resource_kinds(action: &str, has_world_pointer: bool) -> &'static [&'static str] {
    match action {
        "world.read" | "world.write" => &["key-value"],
        a if a.starts_with("key-value.") => &["key-value", "port"],
        a if a.starts_with("collection.") => &["collection", "port"],
        "clock.now" | "port.write" | "port.prompt" => &["port"],
        "blob.read" | "blob.write" | "blob.stat" => &["blob"],
        "sql.execute" => &["sql"],
        "http.prompt" => &["http"],
        "service.prompt" => &["command", "http", "model", "port"],
        "prompt.mapping-required" => &["http", "port"],
        "fixture.lookup" if has_world_pointer => &["command", "port"],
        "fixture.lookup" => &["blob", "command", "http", "model"],
        _ => &[],
    }
}

fn is_port_only_action(action: &str) -> bool {
    matches!(action, "port.write" | "port.prompt" | "clock.now")
}

fn build_resource_kind_conflict(
    resource: &str,
    mut entries: Vec<ResourceReq<'_>>,
) -> Option<ScenarioRefusal> {
    if entries.len() < 2
        || entries[0]
            .kinds
            .iter()
            .any(|k| entries.iter().all(|e| e.kinds.contains(k)))
    {
        return None;
    }
    entries.sort_unstable_by_key(|e| e.operation);
    let mut conflict = None;
    for (i, left) in entries.iter().enumerate() {
        if let Some(right) = entries[i + 1..]
            .iter()
            .find(|right| !left.kinds.iter().any(|k| right.kinds.contains(k)))
        {
            conflict = Some((*left, *right));
            break;
        }
    }
    let (first, second) = conflict.unwrap_or((entries[0], entries[1]));
    let unindexed_fixture_vs_port = ((first.unindexed_fixture
        && is_port_only_action(second.action))
        || (second.unindexed_fixture && is_port_only_action(first.action)))
        && entries
            .iter()
            .all(|e| e.unindexed_fixture || e.kinds.contains(&"port"));
    let (advice, hint) = if unindexed_fixture_vs_port {
        let fixture_op = if first.unindexed_fixture {
            first.operation
        } else {
            second.operation
        };
        (
            format!(
                "use indexed fixture.lookup on simulation.{fixture_op} (seed a 0 counter in initial_world, set world_pointer, and add an explicit one-based call_index per case) to share port resource '{resource}', or use separate resource prefixes."
            ),
            Some(format!(
                "Convert simulation.{fixture_op} to indexed fixture.lookup (seed a 0 counter in initial_world, set world_pointer, and add an explicit one-based call_index per case) to share kind 'port' on '{resource}', or use separate resource prefixes."
            )),
        )
    } else {
        (
            "use separate resource prefixes or matching simulation action families.".to_string(),
            Some(format!(
                "Use separate resource prefixes for incompatible operations on '{resource}' or bind them with matching simulation action families."
            )),
        )
    };
    Some(ScenarioRefusal::new(
        "invalid-simulation-binding",
        format!("simulation.{}", first.operation),
        format!(
            "simulation.{} ({}, requires kind '{}') conflicts with simulation.{} ({}, requires kind '{}') on resource '{resource}'; {advice}",
            first.operation,
            first.action,
            first.kinds.join("'|'"),
            second.operation,
            second.action,
            second.kinds.join("'|'"),
        ),
        hint,
        None,
    ))
}

fn collect_resource_kind_conflicts<'a>(
    entries: impl IntoIterator<Item = (&'a str, &'a str, bool)>,
) -> Vec<ScenarioRefusal> {
    let mut grouped = BTreeMap::<&'a str, Vec<ResourceReq<'a>>>::new();
    for (operation, action, has_world_pointer) in entries {
        let Some((resource, _)) = operation.split_once('.') else {
            continue;
        };
        let kinds = required_resource_kinds(action, has_world_pointer);
        if !resource.is_empty() && !kinds.is_empty() {
            grouped.entry(resource).or_default().push(ResourceReq {
                operation,
                action,
                kinds,
                unindexed_fixture: action == "fixture.lookup" && !has_world_pointer,
            });
        }
    }
    grouped
        .into_iter()
        .filter_map(|(resource, reqs)| build_resource_kind_conflict(resource, reqs))
        .collect()
}

#[derive(Clone)]
struct StepResourceReq<'a> {
    operation: &'a str,
    action: &'a str,
    kinds: &'static [&'static str],
    unindexed_fixture: bool,
    section: String,
    overridden_in_step: bool,
}

fn check_step_override_resource_kind_conflicts(
    bindings: &BTreeMap<String, (Value, String, bool)>,
    step_num: usize,
    errors: &mut Vec<ScenarioRefusal>,
) {
    let mut grouped = BTreeMap::<&str, Vec<StepResourceReq<'_>>>::new();
    for (operation, (binding, section, overridden_in_step)) in bindings {
        if let (Some((resource, _)), Some(action)) = (
            operation.split_once('.'),
            binding.get("action").and_then(Value::as_str),
        ) {
            let has_world_pointer = binding
                .get("world_pointer")
                .and_then(Value::as_str)
                .is_some();
            let kinds = required_resource_kinds(action, has_world_pointer);
            if !resource.is_empty() && !kinds.is_empty() {
                grouped.entry(resource).or_default().push(StepResourceReq {
                    operation: operation.as_str(),
                    action,
                    kinds,
                    unindexed_fixture: action == "fixture.lookup" && !has_world_pointer,
                    section: section.clone(),
                    overridden_in_step: *overridden_in_step,
                });
            }
        }
    }

    for (resource, mut entries) in grouped {
        if entries.len() < 2
            || entries[0]
                .kinds
                .iter()
                .any(|k| entries.iter().all(|e| e.kinds.contains(k)))
            || !entries.iter().any(|e| e.overridden_in_step)
        {
            continue;
        }
        entries.sort_unstable_by_key(|e| e.operation);
        let mut conflict = None;
        for (i, left) in entries.iter().enumerate() {
            if let Some(right) = entries[i + 1..]
                .iter()
                .find(|right| !left.kinds.iter().any(|k| right.kinds.contains(k)))
            {
                if left.overridden_in_step || right.overridden_in_step {
                    conflict = Some((left.clone(), right.clone()));
                    break;
                }
            }
        }
        let scope_label = format!("step {step_num} effective simulation");
        if let Some((first, second)) = conflict {
            let report_section = if first.overridden_in_step {
                first.section.clone()
            } else {
                second.section.clone()
            };
            let unindexed_fixture_vs_port = ((first.unindexed_fixture
                && is_port_only_action(second.action))
                || (second.unindexed_fixture && is_port_only_action(first.action)))
                && entries
                    .iter()
                    .all(|e| e.unindexed_fixture || e.kinds.contains(&"port"));
            let hint = if unindexed_fixture_vs_port {
                let fixture_op = if first.unindexed_fixture {
                    first.operation
                } else {
                    second.operation
                };
                format!(
                    "Convert '{fixture_op}' to indexed fixture.lookup (seed a 0 counter in initial_world, set \"world_pointer\": \"/{resource}_calls\", and add 1-based \"call_index\" per case) to share kind 'port' on '{resource}', or use separate resource prefixes."
                )
            } else {
                format!(
                    "Give '{}' ({}) and '{}' ({}) separate resource prefixes, or change both bindings on '{resource}' to actions that share a compatible resource kind.",
                    first.operation, first.action, second.operation, second.action
                )
            };
            errors.push(ScenarioRefusal::new(
                "invalid-simulation-binding",
                report_section,
                format!(
                    "{scope_label}: {} ({}, requires kind '{}') conflicts with {} ({}, requires kind '{}') on resource '{resource}'; use separate resource prefixes or matching simulation action families.",
                    first.operation,
                    first.action,
                    first.kinds.join("'|'"),
                    second.operation,
                    second.action,
                    second.kinds.join("'|'"),
                ),
                Some(hint),
                Some(step_num),
            ));
        } else {
            let report_section = entries
                .iter()
                .find(|e| e.overridden_in_step)
                .unwrap_or(&entries[0])
                .section
                .clone();
            let summary: Vec<String> = entries
                .iter()
                .map(|e| {
                    format!(
                        "{} ({}, requires '{}')",
                        e.operation,
                        e.action,
                        e.kinds.join("'|'")
                    )
                })
                .collect();
            errors.push(ScenarioRefusal::new(
                "invalid-simulation-binding",
                report_section,
                format!(
                    "{scope_label}: bindings on resource '{resource}' share no common compatible resource kind: {}; use separate resource prefixes or matching simulation action families.",
                    summary.join(", "),
                ),
                Some(format!(
                    "Use separate resource prefixes or change bindings on '{resource}' to share one compatible resource kind."
                )),
                Some(step_num),
            ));
        }
    }
}

pub(crate) fn check_simulation_resource_kind_conflicts_exact(
    sim: &ExactObj,
) -> Result<(), ScenarioRefusal> {
    let conflicts =
        collect_resource_kind_conflicts(sim.js_ordered_entries().into_iter().filter_map(
            |(operation, binding)| {
                let obj = binding.as_object()?;
                let action = obj.get("action").and_then(ExactJson::as_str)?;
                let has_world_pointer = match obj.get("world_pointer") {
                    Some(val) if action == "fixture.lookup" => {
                        // Non-string world_pointer (e.g. null) is structurally invalid and handled
                        // by validate_structural_binding_offline; do not misclassify as unindexed.
                        val.as_str()?;
                        true
                    }
                    Some(val) => val.as_str().is_some(),
                    None => false,
                };
                Some((operation, action, has_world_pointer))
            },
        ));
    if let Some(first) = conflicts.into_iter().next() {
        return Err(first);
    }
    Ok(())
}

pub(super) fn has_simulation_resource_kind_conflict_exact(sim: &ExactObj) -> bool {
    check_simulation_resource_kind_conflicts_exact(sim).is_err()
}

pub(super) fn has_simulation_resource_kind_conflict_val(sim: &Map<String, Value>) -> bool {
    !collect_resource_kind_conflicts(sim.iter().filter_map(|(operation, binding)| {
        let obj = binding.as_object()?;
        let action = obj.get("action").and_then(Value::as_str)?;
        let has_world_pointer = match obj.get("world_pointer") {
            Some(val) if action == "fixture.lookup" => {
                val.as_str()?;
                true
            }
            Some(val) => val.as_str().is_some(),
            None => false,
        };
        Some((operation.as_str(), action, has_world_pointer))
    }))
    .is_empty()
}

/// Validate all top-level `simulation.*` bindings, `initial_world` container shapes,
/// `steps[].simulation_overrides[]`, and bare `{"$step_result": ...}` step inputs (`scalar-input`)
/// offline against `prompt-runtime`'s exact rules.
pub fn validate_scenario_simulation(doc: &Value) -> Vec<ScenarioRefusal> {
    validate_scenario_simulation_inner(doc, None, None, None)
}

/// Same as [`validate_scenario_simulation`], plus repository file resolution for adapter
/// `target`/`operation` existence and SQL `schema_paths` existence/DDL validation.
pub fn validate_scenario_simulation_with_files<F, O>(
    doc: &Value,
    mut read_file: F,
    extract_ops: O,
) -> Vec<ScenarioRefusal>
where
    F: FnMut(&str) -> Option<String>,
    O: Fn(&str) -> BTreeSet<String>,
{
    validate_scenario_simulation_inner(doc, Some(&mut read_file), Some(&extract_ops), None)
}

/// Same as [`validate_scenario_simulation_with_files`], plus checking that SQL `schema_paths`
/// entries are declared in the prompt closure's `## Dependencies`.
pub fn validate_scenario_simulation_with_context<F, O>(
    doc: &Value,
    mut read_file: F,
    extract_ops: O,
    declared_deps: Option<&BTreeSet<String>>,
) -> Vec<ScenarioRefusal>
where
    F: FnMut(&str) -> Option<String>,
    O: Fn(&str) -> BTreeSet<String>,
{
    validate_scenario_simulation_inner(doc, Some(&mut read_file), Some(&extract_ops), declared_deps)
}

fn validate_scenario_simulation_inner(
    doc: &Value,
    mut read_file: Option<&mut FileReader<'_>>,
    extract_ops: Option<&OpExtractor<'_>>,
    declared_deps: Option<&BTreeSet<String>>,
) -> Vec<ScenarioRefusal> {
    let mut errors = Vec::new();
    let Some(root) = doc.as_object() else {
        return errors;
    };
    let world = root.get("initial_world");
    let mut top_valid_bindings = BTreeMap::<String, (Value, String, bool)>::new();

    if let Some(sim_val) = root.get("simulation") {
        let Some(sim_map) = sim_val.as_object() else {
            errors.push(ScenarioRefusal::new(
                "invalid-simulation-binding",
                "simulation",
                "Top-level \"simulation\" must be a JSON object mapping operation names to bindings.",
                None,
                None,
            ));
            return errors;
        };

        let mut valid_reqs: Vec<(&str, &str, bool)> = Vec::new();
        for (operation, binding) in sim_map {
            let section = format!("simulation.{operation}");
            if let Err(err) = validate_structural_binding_offline(
                operation,
                binding,
                world,
                &section,
                None,
                read_file.as_deref_mut(),
                extract_ops,
                declared_deps,
            ) {
                errors.push(err);
                continue;
            }
            top_valid_bindings.insert(operation.clone(), (binding.clone(), section, false));
            if let Some(action) = binding.get("action").and_then(Value::as_str) {
                let has_world_pointer = binding
                    .get("world_pointer")
                    .and_then(Value::as_str)
                    .is_some();
                valid_reqs.push((operation.as_str(), action, has_world_pointer));
            }
        }

        errors.extend(collect_resource_kind_conflicts(valid_reqs));
    }

    if let Some(steps) = root.get("steps").and_then(Value::as_array) {
        for (step_idx, step_val) in steps.iter().enumerate() {
            let step_num = Some(step_idx + 1);
            let Some(step_obj) = step_val.as_object() else {
                continue;
            };
            if let Some(input_val) = step_obj.get("input") {
                if input_val
                    .as_object()
                    .is_some_and(|o| o.contains_key("$step_result"))
                {
                    errors.push(ScenarioRefusal::new(
                        "scalar-input",
                        format!("steps[{step_idx}].input"),
                        "Step \"input\" cannot be a bare \"$step\" / \"$step_result\" reference; pass an object whose field values reference \"$step\".",
                        Some("Wrap the step reference inside a named input field, e.g. {\"id\": {\"$step\": \"s1#/id\"}}.".into()),
                        step_num,
                    ));
                }
            }
            let Some(ov_val) = step_obj.get("simulation_overrides") else {
                continue;
            };
            let ov_sec = format!("steps[{step_idx}].simulation_overrides");
            let Some(overrides) = ov_val.as_array() else {
                errors.push(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    ov_sec,
                    "Step \"simulation_overrides\" must be a JSON array of override objects.",
                    None,
                    step_num,
                ));
                continue;
            };
            let mut seen_ops: HashSet<&str> = HashSet::new();
            let mut effective_bindings = top_valid_bindings.clone();
            let mut step_override_valid = false;
            for (ov_idx, row) in overrides.iter().enumerate() {
                let row_sec = format!("{ov_sec}[{ov_idx}]");
                let Some(fields) = row.as_object() else {
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        row_sec,
                        format!("simulation_overrides[{ov_idx}] must be a JSON object."),
                        None,
                        step_num,
                    ));
                    continue;
                };
                let mut extra: Vec<&str> = fields
                    .keys()
                    .map(String::as_str)
                    .filter(|k| !OVERRIDE_FIELDS.contains(k))
                    .collect();
                let mut missing: Vec<&str> = OVERRIDE_FIELDS
                    .iter()
                    .copied()
                    .filter(|k| !fields.contains_key(*k))
                    .collect();
                if !extra.is_empty() || !missing.is_empty() {
                    extra.sort_unstable();
                    missing.sort_unstable();
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        row_sec,
                        format!(
                            "simulation_overrides[{ov_idx}] has unexpected fields {} and missing fields {}.",
                            format_field_list(&extra),
                            format_field_list(&missing),
                        ),
                        None,
                        step_num,
                    ));
                    continue;
                }
                let Some(operation) = row
                    .get("operation")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty())
                else {
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{row_sec}.operation"),
                        format!(
                            "simulation_overrides[{ov_idx}].operation must be a non-empty string."
                        ),
                        None,
                        step_num,
                    ));
                    continue;
                };
                if !seen_ops.insert(operation) {
                    errors.push(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        row_sec.clone(),
                        format!(
                            "duplicate simulation_overrides entry for \"{operation}\" in the same step."
                        ),
                        None,
                        step_num,
                    ));
                }
                for text_field in ["criterion_id", "failure_quote", "reason"] {
                    if !row
                        .get(text_field)
                        .and_then(Value::as_str)
                        .is_some_and(|s| !s.trim().is_empty())
                    {
                        errors.push(ScenarioRefusal::new(
                            "invalid-simulation-binding",
                            format!("{row_sec}.{text_field}"),
                            format!(
                                "simulation_overrides[{ov_idx}].{text_field} must be a non-empty string."
                            ),
                            None,
                            step_num,
                        ));
                    }
                }
                let bind_sec = format!("{row_sec}.binding");
                if let Err(err) = validate_structural_binding_offline(
                    operation,
                    &row["binding"],
                    world,
                    &bind_sec,
                    step_num,
                    read_file.as_deref_mut(),
                    extract_ops,
                    declared_deps,
                ) {
                    errors.push(err);
                } else {
                    effective_bindings.insert(
                        operation.to_string(),
                        (row["binding"].clone(), bind_sec, true),
                    );
                    step_override_valid = true;
                }
            }
            if step_override_valid {
                check_step_override_resource_kind_conflicts(
                    &effective_bindings,
                    step_idx + 1,
                    &mut errors,
                );
            }
        }
    }

    errors
}

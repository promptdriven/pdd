// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Deterministic offline runtime-parity guards operating exclusively on typed
//! compiled v1 scenarios using `pdd-core`'s canonical evaluator, world-seed
//! provenance resolver, HTML selector parser, and simulation binding effect model.

use crate::rules::directives::{markdown_suppresses_code, scenario_list_suppresses_code};
use crate::rules::registry::rule_default_severity;
pub use crate::rules::scenario_takes_parity::CODE_MOCKED_PORT_OWNER_MISMATCH;
use crate::rules::scenario_takes_parity::{
    collect_mocked_port_takes_findings, extract_interface_required_return_keys,
    normalize_prompt_path, prompt_matches_part_prefix, prompt_part_dir, FixtureArgCheck,
};
use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::{
    extract_prose_operations, parse_plain_markdown_calls, parse_plain_markdown_ports,
    DEFAULT_STATE_PORTS,
};
use pdd_core::prompt_meta::{is_native_only_prompt, scan_markdown_lines_and_fences};
use pdd_core::scenario::evaluate::{
    collect_check_world_pointers, collect_world_check_dependencies, evaluate_world_check_static,
    pointer_is_clock, pointers_overlap, StaticVerdict,
};
use pdd_core::scenario::exact_json::{resolve_json_pointer, ExactValue, PointerLookup};
use pdd_core::scenario::world_seed::{ResolvedWorld, WorldAvailability};
use pdd_core::scenario::{
    analyze_compiled_binding, extract_html_selector_id, BindingEffects, BindingKind,
};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::OnceLock;

pub const CODE_SELF_BOUND_PORT_PROMPT: &str = "self-bound-port-prompt";
pub const CODE_PORT_PROMPT_CYCLE: &str = "port-prompt-recursion-cycle";
pub const CODE_UNBACKED_WORLD_MUTATION: &str = "unbacked-world-mutation";
pub const CODE_UNBACKED_WORLD_SEED: &str = "unbacked-world-seed";
pub const CODE_UNDECLARED_HTML_SELECTOR: &str = "undeclared-html-selector";
pub const CODE_UNDECLARED_SCREEN_ACTION: &str = "undeclared-screen-action";
pub const CODE_MOCKED_PORT_OWNER_SHADOW: &str = "mocked-port-owner-shadow";
pub const CODE_MOCKED_PORT_OWNER_RETURN_SHAPE: &str = "mocked-port-return-shape";

/// Typed input built from a compiled v1 scenario and its resolved world snapshot.
/// Authored Short JSON must be compiled by `pdd-core` before entering parity analysis.
pub(crate) struct CompiledScenarioParityInput<'a> {
    pub(crate) rel_path: &'a str,
    pub(crate) compiled_exact: &'a ExactValue,
    pub(crate) compiled_value: &'a Value,
    pub(crate) resolved_world: &'a ResolvedWorld,
    pub(crate) lint_suppress: &'a [String],
    pub(crate) simulation_valid: bool,
    pub(crate) has_dollar_simulation: bool,
    pub(crate) visible_set: &'a HashSet<String>,
    pub(crate) declared_deps: Option<&'a BTreeSet<String>>,
}

struct PromptTextCache<'a, F> {
    read_file: &'a mut F,
    cache: HashMap<String, Option<String>>,
}

impl<'a, F: FnMut(&str) -> Option<String>> PromptTextCache<'a, F> {
    fn new(read_file: &'a mut F) -> Self {
        Self {
            read_file,
            cache: HashMap::new(),
        }
    }

    fn get(&mut self, path: &str) -> Option<String> {
        if let Some(cached) = self.cache.get(path) {
            return cached.clone();
        }
        let loaded = (self.read_file)(path);
        self.cache.insert(path.to_string(), loaded.clone());
        loaded
    }
}

fn step_id_of(step: &Value, idx: usize) -> String {
    step.get("step_id")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .unwrap_or_else(|| format!("step[{idx}]"))
}

fn default_top_entry(doc: &Value) -> Option<String> {
    doc.get("entry_paths")
        .and_then(Value::as_array)
        .and_then(|arr| arr.first())
        .and_then(Value::as_str)
        .or_else(|| doc.get("entry_path").and_then(Value::as_str))
        .map(normalize_prompt_path)
}

fn step_entry_of(step: &Value, fallback: Option<&str>) -> Option<String> {
    step.get("entry_path")
        .and_then(Value::as_str)
        .map(normalize_prompt_path)
        .or_else(|| fallback.map(str::to_string))
}

fn step_op_of(step: &Value) -> Option<String> {
    step.get("operation")
        .and_then(Value::as_str)
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
}

/// Extract compiled v1 `simulation_overrides` array entries (`{ operation, binding }`).
fn collect_compiled_step_overrides(step: &Value) -> Vec<(String, BindingEffects)> {
    let mut out = Vec::new();
    let Some(arr) = step.get("simulation_overrides").and_then(Value::as_array) else {
        return out;
    };
    for item in arr {
        let Some(port) = item.get("operation").and_then(Value::as_str) else {
            continue;
        };
        let Some(binding_val) = item.get("binding") else {
            continue;
        };
        if let Some(effects) = analyze_compiled_binding(binding_val) {
            out.push((port.to_string(), effects));
        }
    }
    out
}

/// Build effective bindings for a single step by overlaying compiled `simulation_overrides`
/// onto the top-level `simulation` map.
fn effective_step_bindings(
    top_bindings: &BTreeMap<String, BindingEffects>,
    step_overrides: &[(String, BindingEffects)],
) -> BTreeMap<String, BindingEffects> {
    let mut eff = top_bindings.clone();
    for (port, effects) in step_overrides {
        eff.insert(port.clone(), effects.clone());
    }
    eff
}

/// Extract declared call targets (`module.operation`) for `target_op` using `pdd-core`'s
/// canonical `parse_plain_markdown_calls` (covering `## Interface`, `## Calls`,
/// `### Calls from <op>`, `## Commands`, and escaped pipes).
fn operation_declared_calls(prompt_text: &str, target_op: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for call in parse_plain_markdown_calls(prompt_text) {
        if !call.valid || call.full.is_empty() {
            continue;
        }
        match call.source_operation() {
            Some(src) if src == target_op => {
                out.insert(call.full);
            }
            None => {
                out.insert(call.full);
            }
            _ => {}
        }
    }
    out
}

/// Return true if `(entry_prompt, entry_op)` can reach `target_port` via declared calls
/// and the step's effective adapter bindings.
fn operation_reaches_port<F>(
    entry_prompt: &str,
    entry_op: &str,
    target_port: &str,
    eff_bindings: &BTreeMap<String, BindingEffects>,
    cache: &mut PromptTextCache<'_, F>,
) -> bool
where
    F: FnMut(&str) -> Option<String>,
{
    let mut visited: HashSet<(String, String)> = HashSet::new();
    let mut stack: Vec<(String, String)> = vec![(entry_prompt.to_string(), entry_op.to_string())];
    while let Some((cur_prompt, cur_op)) = stack.pop() {
        if !visited.insert((cur_prompt.clone(), cur_op.clone())) || visited.len() > 64 {
            continue;
        }
        let Some(text) = cache.get(&cur_prompt) else {
            continue;
        };
        let calls = operation_declared_calls(&text, &cur_op);
        if calls.contains(target_port) {
            return true;
        }
        for called_port in calls {
            if let Some(binding) = eff_bindings.get(&called_port) {
                if binding.kind == BindingKind::Adapter {
                    if let Some((next_p, next_op)) = &binding.adapter_target {
                        stack.push((next_p.clone(), next_op.clone()));
                    }
                }
            }
        }
    }
    false
}

/// Iterative bounded DFS from `(start_prompt, start_op)` returning the full cycle path
/// (`A#x -> B#y -> A#x`) if a cycle is reachable through `eff_bindings`.
fn find_reachable_adapter_cycle<F>(
    start_prompt: &str,
    start_op: &str,
    eff_bindings: &BTreeMap<String, BindingEffects>,
    cache: &mut PromptTextCache<'_, F>,
) -> Option<String>
where
    F: FnMut(&str) -> Option<String>,
{
    const MAX_DEPTH: usize = 64;
    let start = (start_prompt.to_string(), start_op.to_string());
    let mut visited_done: HashSet<(String, String)> = HashSet::new();
    let mut on_path: Vec<(String, String)> = vec![start.clone()];
    let mut on_path_set: HashSet<(String, String)> = [start.clone()].into();

    let neighbors_of =
        |node: &(String, String), cache: &mut PromptTextCache<'_, F>| -> Vec<(String, String)> {
            let Some(text) = cache.get(&node.0) else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for called_port in operation_declared_calls(&text, &node.1) {
                if let Some(binding) = eff_bindings.get(&called_port) {
                    if binding.kind == BindingKind::Adapter {
                        if let Some(target) = &binding.adapter_target {
                            if target != node {
                                // Direct self-loops are handled by Guard 1a (`self-bound-port-prompt`).
                                out.push(target.clone());
                            }
                        }
                    }
                }
            }
            out
        };

    type NodeKey = (String, String);
    type DfsFrame = (NodeKey, Vec<NodeKey>, usize);
    let init_nbrs = neighbors_of(&start, cache);
    let mut frames: Vec<DfsFrame> = vec![(start, init_nbrs, 0)];

    while let Some((node, nbrs, idx)) = frames.last_mut() {
        if *idx < nbrs.len() {
            let next = nbrs[*idx].clone();
            *idx += 1;
            if on_path_set.contains(&next) {
                if let Some(pos) = on_path.iter().position(|n| n == &next) {
                    let mut parts: Vec<String> = on_path[pos..]
                        .iter()
                        .map(|(p, o)| format!("{p}#{o}"))
                        .collect();
                    parts.push(format!("{}#{}", next.0, next.1));
                    return Some(parts.join(" -> "));
                }
            }
            if !visited_done.contains(&next) && on_path.len() < MAX_DEPTH {
                on_path.push(next.clone());
                on_path_set.insert(next.clone());
                let next_nbrs = neighbors_of(&next, cache);
                frames.push((next, next_nbrs, 0));
            }
        } else {
            let finished = node.clone();
            frames.pop();
            on_path.pop();
            on_path_set.remove(&finished);
            visited_done.insert(finished);
        }
    }
    None
}

fn prompt_calls_unbound_default_state_writer(
    prompt_text: &str,
    eff_bindings: &BTreeMap<String, BindingEffects>,
) -> bool {
    let writers = ["kv.put", "world.write"];
    for call in parse_plain_markdown_calls(prompt_text) {
        if call.valid
            && writers.contains(&call.full.as_str())
            && !eff_bindings.contains_key(&call.full)
        {
            return true;
        }
    }
    let ports = parse_plain_markdown_ports(prompt_text);
    writers
        .iter()
        .any(|p| ports.contains(*p) && !eff_bindings.contains_key(*p))
}

fn prompt_uses_any_default_state_port(prompt_text: &str) -> bool {
    for call in parse_plain_markdown_calls(prompt_text) {
        if call.valid && DEFAULT_STATE_PORTS.contains(&call.full.as_str()) {
            return true;
        }
    }
    let ports = parse_plain_markdown_ports(prompt_text);
    DEFAULT_STATE_PORTS.iter().any(|p| ports.contains(*p))
}

fn prompt_declares_shared_state(prompt_text: &str) -> bool {
    let scan = scan_markdown_lines_and_fences(prompt_text);
    scan.prose_lines().iter().any(|item| {
        let trimmed = item.text().trim();
        trimmed.starts_with("## ")
            && trimmed
                .trim_start_matches('#')
                .trim()
                .eq_ignore_ascii_case("shared state")
    })
}

fn is_empty_seed_container(val: &ExactValue) -> bool {
    match val {
        ExactValue::Null => true,
        ExactValue::String(s) => s.is_empty(),
        ExactValue::Array(arr) => arr.is_empty(),
        ExactValue::Object(entries) => {
            entries.is_empty() || entries.iter().all(|(_, v)| is_empty_seed_container(v))
        }
        // Booleans (`false`) and numbers (`0`) carry real domain meaning; never treat as empty.
        ExactValue::Bool(_) | ExactValue::Int(_) | ExactValue::Float(_) => false,
    }
}

fn scenario_has_zero_call_negative_probe(steps: &[ExactValue]) -> bool {
    for step in steps {
        let Some(checks) = step.get("checks").and_then(ExactValue::as_array) else {
            continue;
        };
        for chk in checks {
            if chk.get("target").and_then(ExactValue::as_str) == Some("calls")
                && chk.get("op").and_then(ExactValue::as_str) == Some("equals")
                && chk
                    .get("value")
                    .and_then(ExactValue::as_exact_bigint)
                    .is_some_and(|bi| bi.is_zero())
            {
                return true;
            }
        }
    }
    false
}

/// Declared element IDs extracted from a UI screen prompt (literals + parameterized templates).
#[derive(Debug, Default)]
struct DeclaredUiIds {
    is_ui_prompt: bool,
    literals: HashSet<String>,
    templates: Vec<Regex>,
}

impl DeclaredUiIds {
    fn matches(&self, id: &str) -> bool {
        if self.literals.contains(id) {
            return true;
        }
        self.templates.iter().any(|re| re.is_match(id))
    }

    fn add_raw_id(&mut self, raw: &str) {
        let cleaned = raw.trim().trim_end_matches(['.', ',', ';', ':', ')']);
        if cleaned.is_empty() {
            return;
        }
        // Strip trailing CSS classes if present outside placeholders (`save.primary` -> `save`).
        let id_part = if !cleaned.contains('<') && !cleaned.contains('{') && !cleaned.contains('*')
        {
            cleaned.split('.').next().unwrap_or(cleaned)
        } else {
            cleaned
        };
        if id_part.is_empty() {
            return;
        }
        if id_part.contains('<') || id_part.contains('{') || id_part.contains('*') {
            if let Some(re) = compile_template_id_regex(id_part) {
                self.templates.push(re);
            }
        } else {
            self.literals.insert(id_part.to_string());
        }
    }
}

fn compile_template_id_regex(raw: &str) -> Option<Regex> {
    // Convert `item-<id>`, `open-<ticket id>`, `row-{slug}`, or `cell-*` into regex.
    let mut pattern = String::from("^");
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0;
    let mut has_wildcard = false;
    while i < chars.len() {
        if chars[i] == '<' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '>') {
                pattern.push_str("[A-Za-z0-9_.:-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '{' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '}') {
                pattern.push_str("[A-Za-z0-9_.:-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '*' {
            pattern.push_str("[A-Za-z0-9_.:-]*");
            has_wildcard = true;
            i += 1;
            continue;
        }
        pattern.push_str(&regex::escape(&chars[i].to_string()));
        i += 1;
    }
    if !has_wildcard {
        return None;
    }
    pattern.push('$');
    Regex::new(&pattern).ok()
}

fn extract_ui_ids_from_text(text: &str, out: &mut DeclaredUiIds, detect_ui_marker: bool) {
    static TAG_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static BACKTICK_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static BACKTICK_TMPL_ID_RE: OnceLock<Regex> = OnceLock::new();
    static HTML_ID_ATTR_RE: OnceLock<Regex> = OnceLock::new();
    static BRACKET_ID_RE: OnceLock<Regex> = OnceLock::new();
    static NUMERIC_RANGE_RE: OnceLock<Regex> = OnceLock::new();
    static CTRL_HEADING_RE: OnceLock<Regex> = OnceLock::new();

    // Support ANY valid HTML/SVG tag name (including `iframe`, `rect`, `circle`, etc.),
    // valid HTML IDs starting with digits/underscore/hyphen, stop before `.class`, and
    // allow spaces inside `<ticket id>` / `{slug}` template placeholders.
    let tag_hash_re = TAG_HASH_RE.get_or_init(|| {
        Regex::new(
            r"(?i)\b[a-z][a-z0-9-]*#((?:<[A-Za-z0-9_ .:-]+>|\{[A-Za-z0-9_ .:-]+\}|[A-Za-z0-9_:*\-])+)",
        )
        .expect("re")
    });
    let backtick_hash_re = BACKTICK_HASH_RE.get_or_init(|| {
        Regex::new(r"`#((?:<[A-Za-z0-9_ .:-]+>|\{[A-Za-z0-9_ .:-]+\}|[A-Za-z0-9_:*\-])+)`")
            .expect("re")
    });
    let backtick_tmpl_id_re = BACKTICK_TMPL_ID_RE.get_or_init(|| {
        Regex::new(
            r"`([A-Za-z0-9_-]+(?:<[A-Za-z0-9_ .:-]+>|\{[A-Za-z0-9_ .:-]+\})[A-Za-z0-9_:<>{}-]*)`",
        )
        .expect("re")
    });
    let html_id_re = HTML_ID_ATTR_RE.get_or_init(|| {
        Regex::new(
            r#"\bid\s*=\s*["']((?:<[A-Za-z0-9_ .:-]+>|\{[A-Za-z0-9_ .:-]+\}|[A-Za-z0-9_:*\-])+)["']"#,
        )
        .expect("re")
    });
    let bracket_id_re = BRACKET_ID_RE.get_or_init(|| {
        Regex::new(r#"\[\s*id\s*=\s*["']?([A-Za-z0-9_:-]+)["']?\s*\]"#).expect("re")
    });
    // Documented range forms:
    //   `button#cell-0` .. `button#cell-8`
    //   `button#stage-1` through `button#stage-7`
    //   `button#stage-1` – `button#stage-7`
    let range_re = NUMERIC_RANGE_RE.get_or_init(|| {
        Regex::new(
            r"(?i)`?[a-z][a-z0-9-]*#([A-Za-z0-9_:-]*?)([0-9]+)`?\s*(?:\.\.|…|through|to|–|—|-)\s*`?(?:[a-z][a-z0-9-]*#)?([A-Za-z0-9_:-]*?)([0-9]+)`?",
        )
        .expect("re")
    });
    let ctrl_heading_re = CTRL_HEADING_RE.get_or_init(|| {
        Regex::new(r"(?i)^##\s+(?:Controls|Screen|Layout|Views|Appearance)\b").expect("re")
    });

    if detect_ui_marker {
        let ops = extract_prose_operations(text);
        if ops.contains("render") || ops.contains("handle_event") {
            out.is_ui_prompt = true;
        }
    }

    // Scan ONLY prose lines outside fenced code blocks!
    let scan = scan_markdown_lines_and_fences(text);
    for item in scan.prose_lines() {
        let line = item.text();
        if detect_ui_marker && ctrl_heading_re.is_match(line.trim()) {
            out.is_ui_prompt = true;
        }
        for cap in range_re.captures_iter(line) {
            let p1 = &cap[1];
            let p2 = &cap[3];
            if p1 == p2 || p2.is_empty() {
                if let (Ok(start), Ok(end)) = (cap[2].parse::<usize>(), cap[4].parse::<usize>()) {
                    if start <= end && end - start <= 256 {
                        for n in start..=end {
                            out.literals.insert(format!("{p1}{n}"));
                        }
                    }
                }
            }
        }
        for cap in tag_hash_re.captures_iter(line) {
            out.add_raw_id(&cap[1]);
        }
        for cap in backtick_hash_re.captures_iter(line) {
            out.add_raw_id(&cap[1]);
        }
        for cap in backtick_tmpl_id_re.captures_iter(line) {
            out.add_raw_id(&cap[1]);
        }
        for cap in html_id_re.captures_iter(line) {
            out.add_raw_id(&cap[1]);
        }
        for cap in bracket_id_re.captures_iter(line) {
            out.add_raw_id(&cap[1]);
        }
    }
}

fn collect_declared_ui_ids<F>(
    entry_prompt: &str,
    visible_set: &HashSet<String>,
    cache: &mut PromptTextCache<'_, F>,
) -> Option<DeclaredUiIds>
where
    F: FnMut(&str) -> Option<String>,
{
    let entry_text = cache.get(entry_prompt)?;
    let mut out = DeclaredUiIds::default();
    extract_ui_ids_from_text(&entry_text, &mut out, true);
    if !out.is_ui_prompt {
        return Some(out);
    }
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    visited.insert(entry_prompt.to_string());
    queue.push_back((entry_prompt.to_string(), entry_text));
    while let Some((path, text)) = queue.pop_front() {
        for dep in markdown_context_paths(&text, &path, visible_set) {
            if !visited.insert(dep.clone()) {
                continue;
            }
            if dep.ends_with(".prompt.md") {
                if let Some(dep_text) = cache.get(&dep) {
                    extract_ui_ids_from_text(&dep_text, &mut out, false);
                    queue.push_back((dep, dep_text));
                }
            } else if dep.ends_with(".md") && dep.contains("contracts/") {
                if let Some(dep_text) = cache.get(&dep) {
                    extract_ui_ids_from_text(&dep_text, &mut out, false);
                }
            }
        }
    }
    Some(out)
}

fn strip_target_id(raw: &str) -> String {
    let trimmed = raw.trim();
    if let Some((_tag, id)) = trimmed.split_once('#') {
        id.trim().split('.').next().unwrap_or("").trim().to_string()
    } else {
        trimmed.trim_start_matches('#').to_string()
    }
}

/// True when a compiled HTML check asserts element ABSENCE (negative polarity):
/// - `html.kind == "exists"` with `equals false` or `not_equals true`
/// - `html.kind == "count"` with `equals 0`, `at_most`/`lte 0`, or `lt 1`
fn is_negative_html_check(check: &Value, html_obj: &Map<String, Value>) -> bool {
    let kind = html_obj.get("kind").and_then(Value::as_str).unwrap_or("");
    let op = check.get("op").and_then(Value::as_str).unwrap_or("equals");
    let val = check.get("value");
    let num = val.and_then(|v| v.as_i64().or_else(|| v.as_u64().map(|u| u as i64)));
    // Compiled `html_exists` and `html_count` both emit `html.kind == "element"`, with
    // `op == "exists"` (bool value) or `op == "count" | "at_most" | "lte" | "lt"` (numeric).
    if matches!(kind, "element" | "exists" | "count") {
        if op == "exists" && val == Some(&Value::Bool(false)) {
            return true;
        }
        if (op == "equals" && val == Some(&Value::Bool(false)))
            || (op == "not_equals" && val == Some(&Value::Bool(true)))
        {
            return true;
        }
        if matches!(
            (op, num),
            ("count", Some(0))
                | ("equals", Some(0))
                | ("at_most", Some(0))
                | ("lte", Some(0))
                | ("lt", Some(1))
        ) {
            return true;
        }
    }
    false
}

fn step_expects_error(step: &Value) -> bool {
    if step
        .get("expected_error")
        .is_some_and(|v| !v.is_null() && v != &Value::Bool(false))
    {
        return true;
    }
    step.get("checks")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            arr.iter()
                .any(|c| c.get("target").and_then(Value::as_str) == Some("error"))
        })
}

fn reply_looks_like_error_envelope(ret_obj: &Map<String, Value>) -> bool {
    if ret_obj
        .get("error")
        .is_some_and(|e| !e.is_null() && e != &Value::Bool(false))
    {
        return true;
    }
    if ret_obj.get("ok") == Some(&Value::Bool(false)) {
        return true;
    }
    if ret_obj
        .get("status")
        .and_then(Value::as_i64)
        .is_some_and(|code| code >= 400)
    {
        return true;
    }
    false
}

/// Run all deterministic offline runtime-parity guards on a typed compiled v1 scenario.
pub(crate) fn collect_scenario_parity_findings<F>(
    input: &CompiledScenarioParityInput<'_>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let doc = input.compiled_value;
    let rel_path = input.rel_path;
    let visible_set = input.visible_set;
    let mut cache = PromptTextCache::new(read_file);

    let fallback_entry = default_top_entry(doc);
    let steps = doc
        .get("steps")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let exact_steps = input
        .compiled_exact
        .get("steps")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[]);

    // Collect all entry prompts referenced by this scenario (for scenario-wide suppression & analysis).
    let mut all_entry_prompts: BTreeSet<String> = BTreeSet::new();
    if let Some(ref ep) = fallback_entry {
        all_entry_prompts.insert(ep.clone());
    }
    for step in steps {
        if let Some(ep) = step_entry_of(step, fallback_entry.as_deref()) {
            all_entry_prompts.insert(ep);
        }
    }

    let scenario_or_any_entry_suppressed =
        |code: &str, cache: &mut PromptTextCache<'_, F>| -> bool {
            if scenario_list_suppresses_code(input.lint_suppress, code) {
                return true;
            }
            for ep in &all_entry_prompts {
                if let Some(text) = cache.get(ep) {
                    if markdown_suppresses_code(&text, code) {
                        return true;
                    }
                }
            }
            false
        };

    let step_suppressed =
        |code: &str, step_entry: Option<&str>, cache: &mut PromptTextCache<'_, F>| -> bool {
            if scenario_list_suppresses_code(input.lint_suppress, code) {
                return true;
            }
            if let Some(ep) = step_entry {
                if let Some(text) = cache.get(ep) {
                    if markdown_suppresses_code(&text, code) {
                        return true;
                    }
                }
            }
            false
        };

    // Parse all top-level compiled simulation bindings using `pdd-core` exclusively.
    let mut top_bindings: BTreeMap<String, BindingEffects> = BTreeMap::new();
    if let Some(sim_obj) = doc.get("simulation").and_then(Value::as_object) {
        for (port, val) in sim_obj {
            if let Some(effects) = analyze_compiled_binding(val) {
                top_bindings.insert(port.clone(), effects);
            }
        }
    }

    // Pre-parse per-step overrides once (avoids reparsing inside every guard).
    let step_overrides: Vec<Vec<(String, BindingEffects)>> =
        steps.iter().map(collect_compiled_step_overrides).collect();
    let has_any_binding =
        !top_bindings.is_empty() || step_overrides.iter().any(|ovs| !ovs.is_empty());

    // =========================================================================
    // GUARD 1a: `self-bound-port-prompt` (warn, uncounted preview)
    // Only fires when the entered operation's declared `Calls` actually reach
    // the self-bound adapter port.
    // =========================================================================
    {
        let mut reported_self_bound: HashSet<(String, String)> = HashSet::new();
        for (idx, step) in steps.iter().enumerate() {
            let step_id = step_id_of(step, idx);
            let step_entry = step_entry_of(step, fallback_entry.as_deref());
            let step_op = step_op_of(step);
            let (Some(entry), Some(op)) = (step_entry, step_op) else {
                continue;
            };
            if step_suppressed(CODE_SELF_BOUND_PORT_PROMPT, Some(&entry), &mut cache) {
                continue;
            }
            let eff = effective_step_bindings(&top_bindings, &step_overrides[idx]);
            for (port, pb) in &eff {
                if pb.kind != BindingKind::Adapter {
                    continue;
                }
                let Some((tp, to)) = &pb.adapter_target else {
                    continue;
                };
                if tp == &entry
                    && to == &op
                    && operation_reaches_port(&entry, &op, port, &eff, &mut cache)
                    && reported_self_bound.insert((step_id.clone(), port.clone()))
                {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            11,
                            CODE_SELF_BOUND_PORT_PROMPT,
                            "scenario",
                            rule_default_severity(CODE_SELF_BOUND_PORT_PROMPT),
                            format!(
                                "(steps.{step_id}) Step directly enters `{entry}#{op}` whose declared calls reach `{port}`, which binds `{}` back to `{entry}#{op}` (`max-stack-depth-exceeded` risk).",
                                pb.action
                            ),
                            Some(format!(
                                "Move direct unit steps for `{entry}#{op}` into a scenario without a self-bound `port.prompt` on `{port}`, or override `{port}` with a `fixture.lookup` binding (with `failure_quote`) for fault branches."
                            )),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
            }
        }
    }

    // =========================================================================
    // GUARD 1b: `port-prompt-recursion-cycle` (warn, uncounted preview)
    // Reachable from scenario entry steps under per-step effective bindings;
    // prints full cycle path.
    // =========================================================================
    {
        let mut reported_cycles: HashSet<String> = HashSet::new();
        for (idx, step) in steps.iter().enumerate() {
            let step_id = step_id_of(step, idx);
            let step_entry = step_entry_of(step, fallback_entry.as_deref());
            let step_op = step_op_of(step);
            let (Some(entry), Some(op)) = (step_entry, step_op) else {
                continue;
            };
            if step_suppressed(CODE_PORT_PROMPT_CYCLE, Some(&entry), &mut cache) {
                continue;
            }
            let eff = effective_step_bindings(&top_bindings, &step_overrides[idx]);
            let has_adapters = eff.values().any(|b| b.kind == BindingKind::Adapter);
            if !has_adapters {
                continue;
            }
            if let Some(cycle_path) = find_reachable_adapter_cycle(&entry, &op, &eff, &mut cache) {
                if reported_cycles.insert(cycle_path.clone()) {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            11,
                            CODE_PORT_PROMPT_CYCLE,
                            "scenario",
                            rule_default_severity(CODE_PORT_PROMPT_CYCLE),
                            format!(
                                "(steps.{step_id}) Adapter `port.prompt` bindings reachable from `{entry}#{op}` form a static call cycle ({cycle_path})."
                            ),
                            Some(
                                "Break the adapter cycle by mocking one boundary with `fixture.lookup` or removing the recursive `port.prompt` binding."
                                    .to_string(),
                            ),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
            }
        }
    }

    // =========================================================================
    // GUARD 2a: `unbacked-world-mutation` (warn, uncounted preview)
    // Uses `pdd-core` 16-operator `StaticVerdict` on `ExactValue`, per-step
    // monotonic writes, and bidirectional RFC 6901 pointer overlap.
    // =========================================================================
    if input.resolved_world.availability == WorldAvailability::Known
        && input.simulation_valid
        && !input.has_dollar_simulation
    {
        // When `simulation` is completely omitted/empty and any entry prompt is unreadable or
        // declares `## Shared state` (such as `pdd vector export` traces), fail open (`Unknown`).
        let unbacked_env_unknown = !has_any_binding
            && (all_entry_prompts.is_empty()
                || all_entry_prompts.iter().any(|ep| {
                    cache.get(ep).is_none_or(|t| {
                        prompt_declares_shared_state(&t) || prompt_uses_any_default_state_port(&t)
                    })
                }));

        if !unbacked_env_unknown {
            let mut prior_writes: Vec<String> = Vec::new();
            let mut reported_mut: HashSet<(String, String, Option<String>)> = HashSet::new();

            for (idx, step) in steps.iter().enumerate() {
                let step_id = step_id_of(step, idx);
                let step_entry = step_entry_of(step, fallback_entry.as_deref());
                let eff = effective_step_bindings(&top_bindings, &step_overrides[idx]);

                if eff.values().any(|b| b.has_unknown_effects) {
                    break;
                }
                // Check if entry prompt or any adapted prompt calls an unbound default state writer.
                let mut step_prompts_to_check: Vec<String> = Vec::new();
                if let Some(ref ep) = step_entry {
                    step_prompts_to_check.push(ep.clone());
                }
                for b in eff.values() {
                    if b.kind == BindingKind::Adapter {
                        if let Some((tp, _)) = &b.adapter_target {
                            step_prompts_to_check.push(tp.clone());
                        }
                    }
                }
                let has_unbound_writer = step_prompts_to_check.iter().any(|p| {
                    cache
                        .get(p)
                        .is_some_and(|text| prompt_calls_unbound_default_state_writer(&text, &eff))
                });
                if has_unbound_writer {
                    break;
                }

                let step_writes: Vec<String> = eff
                    .values()
                    .flat_map(|b| b.write_pointers.iter().cloned())
                    .collect();

                if !step_suppressed(
                    CODE_UNBACKED_WORLD_MUTATION,
                    step_entry.as_deref(),
                    &mut cache,
                ) {
                    if let Some(exact_step) = exact_steps.get(idx) {
                        let step_input = exact_step.get("input");
                        if let Some(checks) =
                            exact_step.get("checks").and_then(ExactValue::as_array)
                        {
                            for chk in checks {
                                let Some(deps) = collect_world_check_dependencies(chk, step_input)
                                else {
                                    continue;
                                };
                                if deps.reads_clock || deps.has_unknown_ref {
                                    continue;
                                }
                                let covered = deps.world_pointers.iter().any(|read_ptr| {
                                    prior_writes
                                        .iter()
                                        .chain(step_writes.iter())
                                        .any(|write_ptr| pointers_overlap(write_ptr, read_ptr))
                                });
                                if covered {
                                    continue;
                                }
                                if let StaticVerdict::CannotHold { .. } =
                                    evaluate_world_check_static(
                                        chk,
                                        &input.resolved_world.exact,
                                        step_input,
                                    )
                                {
                                    let ptr =
                                        chk.get("path").and_then(ExactValue::as_str).unwrap_or("");
                                    let jp = chk
                                        .get("json_path")
                                        .and_then(ExactValue::as_str)
                                        .map(String::from);
                                    let op = chk
                                        .get("op")
                                        .and_then(ExactValue::as_str)
                                        .unwrap_or("equals");
                                    if reported_mut.insert((
                                        step_id.clone(),
                                        ptr.to_string(),
                                        jp.clone(),
                                    )) {
                                        let target_label = match &jp {
                                            Some(inner) => format!("{ptr}#json:{inner}"),
                                            None => ptr.to_string(),
                                        };
                                        findings.push(
                                            RawFinding::new(
                                                rel_path,
                                                1,
                                                12,
                                                CODE_UNBACKED_WORLD_MUTATION,
                                                "scenario",
                                                rule_default_severity(CODE_UNBACKED_WORLD_MUTATION),
                                                format!(
                                                    "(steps.{step_id}) World path `{target_label}` is asserted to change (`{op}`), but no write-capable storage port in `simulation` covers `{ptr}` up through this step."
                                                ),
                                                Some(format!(
                                                    "Bind a write-capable storage port covering `{ptr}` (such as `world.write`, `kv.put`, `collection.merge`, or `port.write`) in `simulation` and declare it in the owning prompt."
                                                )),
                                            )
                                            .with_rerun("pdd lint"),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }

                prior_writes.extend(step_writes);
            }
        }
    }

    // =========================================================================
    // GUARD 2b: `unbacked-world-seed` (default `off`; opt-in uncounted preview)
    // Checks ONLY scenario-authored pointers (never inherited `$seed` or local
    // `seeds` macro keys), and treats world assertions & zero-call probes as usage.
    // =========================================================================
    if input.resolved_world.availability == WorldAvailability::Known
        && input.simulation_valid
        && !input.has_dollar_simulation
        && has_any_binding
        && !scenario_or_any_entry_suppressed(CODE_UNBACKED_WORLD_SEED, &mut cache)
        && !scenario_has_zero_call_negative_probe(exact_steps)
    {
        let uses_default_state = all_entry_prompts.iter().any(|ep| {
            cache
                .get(ep)
                .is_some_and(|t| prompt_uses_any_default_state_port(&t))
        });
        let has_unknown_binding = top_bindings.values().any(|b| b.has_unknown_effects)
            || step_overrides
                .iter()
                .flatten()
                .any(|(_, b)| b.has_unknown_effects);

        if !uses_default_state && !has_unknown_binding {
            let mut used_pointers: Vec<String> = Vec::new();
            for b in top_bindings
                .values()
                .chain(step_overrides.iter().flatten().map(|(_, b)| b))
            {
                used_pointers.extend(b.read_pointers.iter().cloned());
                used_pointers.extend(b.write_pointers.iter().cloned());
            }
            // Any world pointer asserted or referenced by a step check counts as world usage.
            for exact_step in exact_steps {
                if let Some(checks) = exact_step.get("checks").and_then(ExactValue::as_array) {
                    for chk in checks {
                        used_pointers.extend(collect_check_world_pointers(chk));
                    }
                }
            }

            let explicit_ptrs = input
                .resolved_world
                .provenance
                .explicit_authored_pointers(&input.resolved_world.exact);
            let mut reported_seed_ptrs: HashSet<String> = HashSet::new();
            for (label, ptr) in explicit_ptrs {
                if pointer_is_clock(&ptr) {
                    continue;
                }
                let PointerLookup::Found(val) =
                    resolve_json_pointer(&input.resolved_world.exact, &ptr)
                else {
                    continue;
                };
                if is_empty_seed_container(val) {
                    continue;
                }
                if used_pointers
                    .iter()
                    .any(|bound| pointers_overlap(bound, &ptr))
                {
                    continue;
                }
                if reported_seed_ptrs.insert(ptr.clone()) {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            12,
                            CODE_UNBACKED_WORLD_SEED,
                            "scenario",
                            rule_default_severity(CODE_UNBACKED_WORLD_SEED),
                            format!(
                                "(initial_world.{label}) Seeded `initial_world.{label}` is non-empty, but no storage port or world check covers `{ptr}`."
                            ),
                            Some(format!(
                                "Bind a storage port covering `{ptr}` (such as `world.read({ptr})` / `world.write({ptr})` or `kv.get`/`kv.put`), or pass the value in step `input` instead."
                            )),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
            }
        }
    }

    // =========================================================================
    // GUARD 3: `undeclared-html-selector` & `undeclared-screen-action`
    // (warn, uncounted preview)
    // =========================================================================
    {
        let mut ui_cache: HashMap<String, Option<DeclaredUiIds>> = HashMap::new();
        let mut reported_selectors: HashSet<(String, String)> = HashSet::new();
        let mut reported_actions: HashSet<(String, String)> = HashSet::new();

        for (idx, step) in steps.iter().enumerate() {
            let step_id = step_id_of(step, idx);
            let Some(step_entry) = step_entry_of(step, fallback_entry.as_deref()) else {
                continue;
            };
            let check_html =
                !step_suppressed(CODE_UNDECLARED_HTML_SELECTOR, Some(&step_entry), &mut cache);
            let check_action =
                !step_suppressed(CODE_UNDECLARED_SCREEN_ACTION, Some(&step_entry), &mut cache);
            if !check_html && !check_action {
                continue;
            }
            if !visible_set.is_empty() && !visible_set.contains(&step_entry) {
                continue;
            }
            let declared = ui_cache
                .entry(step_entry.clone())
                .or_insert_with(|| collect_declared_ui_ids(&step_entry, visible_set, &mut cache));
            let Some(ui_ids) = declared.as_ref().filter(|u| u.is_ui_prompt) else {
                continue;
            };
            if ui_ids.literals.is_empty() && ui_ids.templates.is_empty() {
                continue;
            }

            if check_html {
                if let Some(checks) = step.get("checks").and_then(Value::as_array) {
                    for chk in checks {
                        let Some(html_obj) = chk.get("html").and_then(Value::as_object) else {
                            continue;
                        };
                        if html_obj.get("kind").and_then(Value::as_str) == Some("layout") {
                            continue;
                        }
                        if is_negative_html_check(chk, html_obj) {
                            continue;
                        }
                        let Some(selector_val) = html_obj.get("selector") else {
                            continue;
                        };
                        let Some(id) = extract_html_selector_id(selector_val) else {
                            continue;
                        };
                        if !ui_ids.matches(&id)
                            && reported_selectors.insert((step_entry.clone(), id.clone()))
                        {
                            let sel_display = selector_val
                                .as_str()
                                .map(str::to_string)
                                .unwrap_or_else(|| {
                                    let tag = selector_val
                                        .get("tag")
                                        .and_then(Value::as_str)
                                        .unwrap_or("*");
                                    format!("{tag}#{id}")
                                });
                            findings.push(
                                RawFinding::new(
                                    rel_path,
                                    1,
                                    13,
                                    CODE_UNDECLARED_HTML_SELECTOR,
                                    "scenario",
                                    rule_default_severity(CODE_UNDECLARED_HTML_SELECTOR),
                                    format!(
                                        "(steps.{step_id}) HTML check selector `{sel_display}` references `#{id}`, which is not declared in `{step_entry}` (or its linked UI prompts/contracts)."
                                    ),
                                    Some(format!(
                                        "Declare `Tag#{id}` under `## Controls` or `Display-only` in `{step_entry}`, or fix the selector in `{rel_path}`."
                                    )),
                                )
                                .with_rerun("pdd lint"),
                            );
                        }
                    }
                }
            }

            let cur_step_op = step_op_of(step);
            if check_action
                && cur_step_op.as_deref() == Some("handle_event")
                && !step_expects_error(step)
            {
                if let Some(ev) = step
                    .get("input")
                    .and_then(|i| i.get("event"))
                    .and_then(Value::as_object)
                {
                    let kind = ev
                        .get("kind")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .trim()
                        .to_ascii_lowercase();
                    let is_dom_control_event = matches!(
                        kind.as_str(),
                        "button"
                            | "click"
                            | "submit"
                            | "link"
                            | "input"
                            | "change"
                            | "toggle"
                            | "select"
                    );
                    if is_dom_control_event {
                        let raw_target = ev
                            .get("target")
                            .or_else(|| ev.get("id"))
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let target_id = strip_target_id(raw_target);
                        if !target_id.is_empty()
                            && !ui_ids.matches(&target_id)
                            && reported_actions.insert((step_entry.clone(), target_id.clone()))
                        {
                            findings.push(
                                RawFinding::new(
                                    rel_path,
                                    1,
                                    13,
                                    CODE_UNDECLARED_SCREEN_ACTION,
                                    "scenario",
                                    rule_default_severity(CODE_UNDECLARED_SCREEN_ACTION),
                                    format!(
                                        "(steps.{step_id}) Event `{kind}` targets control `{raw_target}`, which is not declared in `{step_entry}` (or its linked UI prompts/contracts)."
                                    ),
                                    Some(format!(
                                        "Declare `Tag#{target_id}` under `## Controls` in `{step_entry}`, or fix `event.target` in `{rel_path}`."
                                    )),
                                )
                                .with_rerun("pdd lint"),
                            );
                        }
                    }
                }
            }
        }
    }

    // =========================================================================
    // GUARD 4 (Split):
    //   4a: `mocked-port-owner-shadow` (warn, uncounted preview)
    //   4b: `mocked-port-return-shape` (warn, uncounted preview)
    //   4c: `mocked-port-owner-mismatch` (error, Takes parity per Story)
    // =========================================================================
    let check_shadow = !scenario_or_any_entry_suppressed(CODE_MOCKED_PORT_OWNER_SHADOW, &mut cache);
    let check_return =
        !scenario_or_any_entry_suppressed(CODE_MOCKED_PORT_OWNER_RETURN_SHAPE, &mut cache);
    let check_takes =
        !scenario_or_any_entry_suppressed(CODE_MOCKED_PORT_OWNER_MISMATCH, &mut cache);

    if check_shadow || check_return || check_takes {
        let entry_prompts: HashSet<String> = all_entry_prompts.iter().cloned().collect();
        let linked_prompts: Vec<String> = input
            .declared_deps
            .map(|deps| {
                deps.iter()
                    .filter(|p| p.ends_with(".prompt.md"))
                    .cloned()
                    .collect()
            })
            .unwrap_or_default();

        // Collect all mock bindings across top-level `simulation` and step `simulation_overrides`.
        let mut mock_entries: Vec<(String, String, &BindingEffects)> = Vec::new();
        for (port_name, pb) in &top_bindings {
            if pb.is_mock || pb.is_port_write {
                mock_entries.push((format!("simulation.{port_name}"), port_name.clone(), pb));
            }
        }
        for (idx, ovs) in step_overrides.iter().enumerate() {
            let step_id = step_id_of(&steps[idx], idx);
            for (port_name, pb) in ovs {
                if pb.is_mock || pb.is_port_write {
                    mock_entries.push((
                        format!("steps.{step_id}.simulation_overrides.{port_name}"),
                        port_name.clone(),
                        pb,
                    ));
                }
            }
        }

        let mut reported_shadow_ports: HashSet<String> = HashSet::new();

        if (check_shadow || check_return) && !mock_entries.is_empty() {
            let entry_parts: HashSet<String> = entry_prompts
                .iter()
                .filter_map(|p| prompt_part_dir(p).map(String::from))
                .collect();

            // Preload parsed port declarations & calls for entry prompts (never raw substring match!).
            let mut entry_declared_ports: HashSet<String> = HashSet::new();
            for ep in &entry_prompts {
                if let Some(text) = cache.get(ep) {
                    entry_declared_ports.extend(parse_plain_markdown_ports(&text));
                    for call in parse_plain_markdown_calls(&text) {
                        if call.valid && !call.full.is_empty() {
                            entry_declared_ports.insert(call.full);
                        }
                    }
                }
            }

            // Preload non-`native-only` linked + entry candidate owners.
            let mut candidate_owners: BTreeSet<String> = linked_prompts.iter().cloned().collect();
            for ep in &entry_prompts {
                candidate_owners.insert(ep.clone());
            }
            let mut owner_info: Vec<(String, BTreeSet<String>, String)> = Vec::new();
            for lp in &candidate_owners {
                if let Some(text) = cache.get(lp) {
                    if is_native_only_prompt(&text) {
                        continue;
                    }
                    let ops = extract_prose_operations(&text);
                    owner_info.push((lp.clone(), ops, text));
                }
            }

            let mut reported_return_ports: HashSet<String> = HashSet::new();

            for (scope_label, port_name, pb) in &mock_entries {
                let Some((prefix, op)) = port_name.split_once('.') else {
                    continue;
                };
                let entry_declares_port = entry_declared_ports.contains(port_name.as_str());

                let matching: Vec<&(String, BTreeSet<String>, String)> = owner_info
                    .iter()
                    .filter(|(lp, ops, _)| {
                        prompt_matches_part_prefix(lp, prefix) && ops.contains(op)
                    })
                    .collect();

                if matching.is_empty() {
                    continue;
                }

                // Guard 4a: shadowed owner (skip when entry prompt explicitly declares/calls this
                // external port, resolving the thin-wrapper contradiction with Guard 1!).
                if check_shadow && !entry_declares_port {
                    for (lp, _, _) in &matching {
                        let same_part =
                            prompt_part_dir(lp).is_some_and(|part| entry_parts.contains(part));
                        let is_entry = entry_prompts.contains(lp);
                        if (is_entry || same_part)
                            && reported_shadow_ports.insert(port_name.clone())
                        {
                            findings.push(
                                RawFinding::new(
                                    rel_path,
                                    1,
                                    14,
                                    CODE_MOCKED_PORT_OWNER_SHADOW,
                                    "scenario",
                                    rule_default_severity(CODE_MOCKED_PORT_OWNER_SHADOW),
                                    format!(
                                        "({scope_label}) Port `{port_name}` is mocked with `{}`, shadowing real owner `{lp}#{op}` in the same scenario/part.",
                                        pb.action
                                    ),
                                    Some(format!(
                                        "Bind `{port_name}` via `port.prompt({lp}#{op})` if exercising the owner, or declare `{port_name}` in `## External ports` if mocking a boundary."
                                    )),
                                )
                                .with_rerun("pdd lint"),
                            );
                            break;
                        }
                    }
                }

                // Guard 4b: return shape check — requires UNIQUE linked non-native owner,
                // skips `port.write`, and checks COMPOSED fixture replies!
                if check_return
                    && pb.is_fixture_lookup
                    && !pb.composed_fixture_replies.is_empty()
                    && matching.len() == 1
                    && !reported_shadow_ports.contains(port_name)
                    && !reported_return_ports.contains(port_name)
                {
                    let (lp, _, text) = matching[0];
                    if let Some(req_keys) = extract_interface_required_return_keys(text, op) {
                        for ret_obj in &pb.composed_fixture_replies {
                            if reply_looks_like_error_envelope(ret_obj) {
                                continue;
                            }
                            let missing: Vec<&str> = req_keys
                                .iter()
                                .filter(|k| !ret_obj.contains_key(k.as_str()))
                                .map(String::as_str)
                                .collect();
                            if !missing.is_empty()
                                && reported_return_ports.insert(port_name.clone())
                            {
                                findings.push(
                                    RawFinding::new(
                                        rel_path,
                                        1,
                                        14,
                                        CODE_MOCKED_PORT_OWNER_RETURN_SHAPE,
                                        "scenario",
                                        rule_default_severity(CODE_MOCKED_PORT_OWNER_RETURN_SHAPE),
                                        format!(
                                            "({scope_label}) Composed mock reply is missing required top-level key(s) [{}] declared by `{lp}#{op}`.",
                                            missing.join(", ")
                                        ),
                                        Some(format!(
                                            "Align composed mock reply keys for `{port_name}` with `{lp}#{op}` `Returns` schema."
                                        )),
                                    )
                                    .with_rerun("pdd lint"),
                                );
                                break;
                            }
                        }
                    }
                }
            }
        }

        // Guard 4c: Deterministic `Takes` argument-key parity (`mocked-port-owner-mismatch`, error)
        if check_takes {
            let mut fixture_arg_checks: Vec<FixtureArgCheck> = Vec::new();
            for (scope_label, port_name, pb) in mock_entries {
                if pb.is_fixture_lookup && !pb.fixture_arg_objects.is_empty() {
                    fixture_arg_checks.push(FixtureArgCheck {
                        scope_label,
                        port_name,
                        arg_objects: pb.fixture_arg_objects.clone(),
                    });
                }
            }
            collect_mocked_port_takes_findings(
                rel_path,
                fixture_arg_checks,
                visible_set,
                &linked_prompts,
                &entry_prompts,
                &HashSet::new(),
                &mut |p| cache.get(p),
                findings,
            );
        }
    }
}

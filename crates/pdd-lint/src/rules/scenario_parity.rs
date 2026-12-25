// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Deterministic offline runtime-parity guards operating exclusively on typed
//! compiled v1 scenarios using `pdd-core`'s canonical evaluator, world-seed
//! provenance resolver, HTML selector parser, and simulation binding effect model.

use crate::rules::directives::{
    markdown_suppresses_code_with_overrides, scenario_list_suppresses_code_with_overrides,
};
use crate::rules::registry::rule_default_severity;
pub use crate::rules::scenario_takes_parity::CODE_MOCKED_PORT_OWNER_MISMATCH;
use crate::rules::scenario_takes_parity::{
    collect_mocked_port_takes_findings, extract_interface_required_return_keys,
    normalize_prompt_path, prompt_matches_port_prefix, prompt_part_dir, FixtureArgCheck,
};
use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::{
    extract_prose_operations, parse_plain_markdown_calls, parse_plain_markdown_ports,
    resolve_plain_markdown_call_target, PreflightCache, BUILTIN_STDLIB_PORTS, DEFAULT_STATE_PORTS,
};
use pdd_core::markdown::{is_separator_row, strip_markdown_link_targets_linear, table_cells};
use pdd_core::prompt_meta::{is_native_only_prompt, scan_markdown_lines_and_fences};
use pdd_core::scenario::evaluate::{
    collect_check_world_pointers, evaluate_world_check_static_against_world, pointer_is_clock,
    pointers_overlap, StaticVerdict,
};
use pdd_core::scenario::exact_json::{resolve_json_pointer, ExactValue, PointerLookup};
use pdd_core::scenario::world_seed::{ResolvedWorld, WorldAvailability};
use pdd_core::scenario::{
    analyze_compiled_binding, compose_fixture_reply, extract_html_selector_id, BindingEffects,
    BindingKind,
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
    pub(crate) explicit_rule_overrides: &'a HashSet<String>,
    pub(crate) unbacked_seed_enabled: bool,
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

/// Borrowed view over a step's effective simulation bindings (top-level `simulation` overlaid
/// with compiled `simulation_overrides`), avoiding per-step `BTreeMap` deep clones.
struct EffectiveStepBindings<'a> {
    top: &'a BTreeMap<String, (BindingEffects, &'a Value)>,
    overrides: &'a [(String, BindingEffects, &'a Value)],
}

impl<'a> EffectiveStepBindings<'a> {
    fn get(&self, port: &str) -> Option<&'a BindingEffects> {
        for (p, eff, _) in self.overrides.iter().rev() {
            if p == port {
                return Some(eff);
            }
        }
        self.top.get(port).map(|(eff, _)| eff)
    }

    fn contains_key(&self, port: &str) -> bool {
        self.get(port).is_some()
    }

    fn is_empty(&self) -> bool {
        self.top.is_empty() && self.overrides.is_empty()
    }

    fn iter_effects(&self) -> Vec<(&'a str, &'a BindingEffects)> {
        let mut out: Vec<(&'a str, &'a BindingEffects)> = Vec::new();
        let mut seen: HashSet<&'a str> = HashSet::new();
        for (p, eff, _) in self.overrides.iter().rev() {
            if seen.insert(p.as_str()) {
                out.push((p.as_str(), eff));
            }
        }
        for (p, (eff, _)) in self.top {
            if seen.insert(p.as_str()) {
                out.push((p.as_str(), eff));
            }
        }
        out
    }

    fn has_unknown_effects(&self) -> bool {
        self.iter_effects()
            .into_iter()
            .any(|(_, b)| b.has_unknown_effects)
    }

    fn has_adapters(&self) -> bool {
        self.iter_effects()
            .into_iter()
            .any(|(_, b)| b.kind == BindingKind::Adapter)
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
fn collect_compiled_step_overrides(step: &Value) -> Vec<(String, BindingEffects, &Value)> {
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
            out.push((port.to_string(), effects, binding_val));
        }
    }
    out
}

type NodeKey = (String, String);
type CallEdge = (NodeKey, bool);

/// Outgoing call edges from `(cur_prompt, cur_op)` under `eff_bindings`:
/// 1. Local same-prompt operation calls (`call.module.is_empty()`)
/// 2. Effective adapter bindings (`BindingKind::Adapter`)
/// 3. Direct unbound peer prompt calls resolved via `resolve_plain_markdown_call_target`
///    (skipping built-in stdlib ports, default state ports, and declared external ports)
fn reachable_call_edges<F>(
    cur_prompt: &str,
    cur_op: &str,
    eff_bindings: &EffectiveStepBindings<'_>,
    visible_set: &HashSet<String>,
    cache: &mut PromptTextCache<'_, F>,
    preflight_cache: &mut PreflightCache,
) -> (Vec<String>, Vec<CallEdge>)
where
    F: FnMut(&str) -> Option<String>,
{
    let Some(text) = cache.get(cur_prompt) else {
        return (Vec::new(), Vec::new());
    };
    let declared_ext_ports = parse_plain_markdown_ports(&text);
    let mut declared_ports = Vec::new();
    let mut edges = Vec::new();
    for call in parse_plain_markdown_calls(&text) {
        if !call.valid {
            continue;
        }
        if !call.source_operation().is_none_or(|src| src == cur_op) {
            continue;
        }
        if call.module.is_empty() {
            if !call.operation.is_empty() {
                edges.push(((cur_prompt.to_string(), call.operation), false));
            }
            continue;
        }
        if !call.full.is_empty() {
            declared_ports.push(call.full.clone());
        }
        if let Some(binding) = eff_bindings.get(&call.full) {
            if binding.kind == BindingKind::Adapter {
                if let Some(target) = &binding.adapter_target {
                    edges.push((target.clone(), true));
                }
            }
        } else if !BUILTIN_STDLIB_PORTS.contains(&call.full.as_str())
            && !DEFAULT_STATE_PORTS.contains(&call.full.as_str())
            && !declared_ext_ports.contains(call.full.as_str())
        {
            if let Some(peer_path) = resolve_plain_markdown_call_target(
                &call.module,
                cur_prompt,
                &text,
                visible_set,
                preflight_cache,
            ) {
                if !call.operation.is_empty() {
                    edges.push(((peer_path, call.operation), false));
                }
            }
        }
    }
    (declared_ports, edges)
}

/// Return true if `(entry_prompt, entry_op)` can reach a declared call to `target_port`
/// via local operations, direct peer prompt calls, and effective adapter bindings.
fn operation_reaches_port<F>(
    entry_prompt: &str,
    entry_op: &str,
    target_port: &str,
    eff_bindings: &EffectiveStepBindings<'_>,
    visible_set: &HashSet<String>,
    cache: &mut PromptTextCache<'_, F>,
    preflight_cache: &mut PreflightCache,
) -> bool
where
    F: FnMut(&str) -> Option<String>,
{
    const MAX_VISITED: usize = 4096;
    let mut visited: HashSet<NodeKey> = HashSet::new();
    let mut stack: Vec<NodeKey> = vec![(entry_prompt.to_string(), entry_op.to_string())];
    while let Some((cur_prompt, cur_op)) = stack.pop() {
        if !visited.insert((cur_prompt.clone(), cur_op.clone())) || visited.len() > MAX_VISITED {
            continue;
        }
        let (declared_ports, edges) = reachable_call_edges(
            &cur_prompt,
            &cur_op,
            eff_bindings,
            visible_set,
            cache,
            preflight_cache,
        );
        if declared_ports.iter().any(|p| p == target_port) {
            return true;
        }
        for (next_node, _) in edges {
            if !visited.contains(&next_node) {
                stack.push(next_node);
            }
        }
    }
    false
}

/// Collect all prompts reachable from `(entry_prompt, entry_op)` via local calls,
/// direct peer calls, and effective adapter bindings (always including `entry_prompt`).
/// Returns `(prompts, truncated)` where `truncated == true` means the traversal hit
/// the node budget before exhausting the call graph so callers must fail open (`Unknown`).
fn collect_reachable_prompts<F>(
    entry_prompt: &str,
    entry_op: Option<&str>,
    eff_bindings: &EffectiveStepBindings<'_>,
    visible_set: &HashSet<String>,
    cache: &mut PromptTextCache<'_, F>,
    preflight_cache: &mut PreflightCache,
) -> (Vec<String>, bool)
where
    F: FnMut(&str) -> Option<String>,
{
    const MAX_NODES: usize = 256;
    let mut prompts: BTreeSet<String> = BTreeSet::new();
    prompts.insert(entry_prompt.to_string());
    for (_, b) in eff_bindings.iter_effects() {
        if b.kind == BindingKind::Adapter {
            if let Some((tp, _)) = &b.adapter_target {
                prompts.insert(tp.clone());
            }
        }
    }
    let Some(op) = entry_op else {
        return (prompts.into_iter().collect(), false);
    };
    let mut visited: HashSet<NodeKey> = HashSet::new();
    let mut queue: VecDeque<NodeKey> = VecDeque::new();
    let start = (entry_prompt.to_string(), op.to_string());
    visited.insert(start.clone());
    queue.push_back(start);
    let mut truncated = false;
    while let Some((cur_prompt, cur_op)) = queue.pop_front() {
        prompts.insert(cur_prompt.clone());
        let (_, edges) = reachable_call_edges(
            &cur_prompt,
            &cur_op,
            eff_bindings,
            visible_set,
            cache,
            preflight_cache,
        );
        for (next_node, _) in edges {
            prompts.insert(next_node.0.clone());
            if visited.contains(&next_node) {
                continue;
            }
            if visited.len() >= MAX_NODES {
                truncated = true;
                continue;
            }
            visited.insert(next_node.clone());
            queue.push_back(next_node);
        }
    }
    (prompts.into_iter().collect(), truncated)
}

/// Compute Tarjan strongly connected components over a compact indexed graph `adj`.
fn tarjan_scc(adj: &[Vec<(usize, bool)>]) -> Vec<usize> {
    struct State<'a> {
        adj: &'a [Vec<(usize, bool)>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        scc_id: Vec<usize>,
        next_scc: usize,
    }
    fn strongconnect(v: usize, st: &mut State<'_>) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;
        for &(w, _) in &st.adj[v] {
            if st.indices[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.indices[w].unwrap());
            }
        }
        if st.lowlink[v] == st.indices[v].unwrap() {
            let cid = st.next_scc;
            st.next_scc += 1;
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                st.scc_id[w] = cid;
                if w == v {
                    break;
                }
            }
        }
    }
    let n = adj.len();
    let mut st = State {
        adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        scc_id: vec![0; n],
        next_scc: 0,
    };
    for v in 0..n {
        if st.indices[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.scc_id
}

/// Order-independent cycle detector using Tarjan's SCC over the reachable subgraph from
/// `(start_prompt, start_op)`. Reports the shortest full cycle path (`A#x -> B#y -> A#x`)
/// containing at least one adapter edge (skipping direct `start -> start` self-loops which
/// are reported by Guard 1a `self-bound-port-prompt`, while catching downstream self-loops
/// such as `A#run -> B#send -> B#send` and mixed direct+adapter cycles regardless of edge order).
fn find_reachable_adapter_cycle<F>(
    start_prompt: &str,
    start_op: &str,
    eff_bindings: &EffectiveStepBindings<'_>,
    visible_set: &HashSet<String>,
    cache: &mut PromptTextCache<'_, F>,
    preflight_cache: &mut PreflightCache,
) -> Option<String>
where
    F: FnMut(&str) -> Option<String>,
{
    const MAX_NODES: usize = 1024;
    let start: NodeKey = (start_prompt.to_string(), start_op.to_string());
    let mut node_to_id: HashMap<NodeKey, usize> = HashMap::new();
    let mut id_to_node: Vec<NodeKey> = Vec::new();
    let mut adj: Vec<Vec<(usize, bool)>> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();

    node_to_id.insert(start.clone(), 0);
    id_to_node.push(start);
    adj.push(Vec::new());
    queue.push_back(0);

    while let Some(u) = queue.pop_front() {
        let (cur_p, cur_o) = id_to_node[u].clone();
        let (_, edges) = reachable_call_edges(
            &cur_p,
            &cur_o,
            eff_bindings,
            visible_set,
            cache,
            preflight_cache,
        );
        for (target, is_adapter) in edges {
            let v = if let Some(&existing) = node_to_id.get(&target) {
                existing
            } else {
                if id_to_node.len() >= MAX_NODES {
                    continue;
                }
                let nid = id_to_node.len();
                node_to_id.insert(target.clone(), nid);
                id_to_node.push(target);
                adj.push(Vec::new());
                queue.push_back(nid);
                nid
            };
            adj[u].push((v, is_adapter));
        }
    }

    let scc = tarjan_scc(&adj);
    for (u, edges) in adj.iter().enumerate() {
        for &(v, is_adapter) in edges {
            if !is_adapter {
                continue;
            }
            // Direct `start -> start` adapter self-loop is reported by Guard 1a.
            if u == 0 && v == 0 {
                continue;
            }
            if u == v {
                let (p, o) = &id_to_node[u];
                return Some(format!("{p}#{o} -> {p}#{o}"));
            }
            if scc[u] != scc[v] {
                continue;
            }
            // Shortest directed path from `v` back to `u` within the same SCC.
            let mut prev: Vec<Option<usize>> = vec![None; id_to_node.len()];
            let mut seen: Vec<bool> = vec![false; id_to_node.len()];
            let mut bfs: VecDeque<usize> = VecDeque::new();
            seen[v] = true;
            bfs.push_back(v);
            while let Some(cur) = bfs.pop_front() {
                if cur == u {
                    break;
                }
                for &(nxt, _) in &adj[cur] {
                    if scc[nxt] == scc[u] && !seen[nxt] {
                        seen[nxt] = true;
                        prev[nxt] = Some(cur);
                        bfs.push_back(nxt);
                    }
                }
            }
            if seen[u] {
                let mut rev_path = vec![u];
                let mut cur = u;
                while cur != v {
                    let p = prev[cur].expect("path exists");
                    rev_path.push(p);
                    cur = p;
                }
                rev_path.push(u);
                rev_path.reverse();
                let formatted: Vec<String> = rev_path
                    .into_iter()
                    .map(|idx| format!("{}#{}", id_to_node[idx].0, id_to_node[idx].1))
                    .collect();
                return Some(formatted.join(" -> "));
            }
        }
    }
    None
}

fn prompt_uses_unbound_default_state_port(
    prompt_text: &str,
    eff_bindings: &EffectiveStepBindings<'_>,
) -> bool {
    for call in parse_plain_markdown_calls(prompt_text) {
        if call.valid
            && DEFAULT_STATE_PORTS.contains(&call.full.as_str())
            && !eff_bindings.contains_key(&call.full)
        {
            return true;
        }
    }
    let ports = parse_plain_markdown_ports(prompt_text);
    DEFAULT_STATE_PORTS
        .iter()
        .any(|p| ports.contains(*p) && !eff_bindings.contains_key(p))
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
                && matches!(
                    chk.get("op").and_then(ExactValue::as_str),
                    Some("equals" | "count")
                )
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

    /// Add a literal or template ID without CSS `.class` stripping (for `id="save.v2"`,
    /// `[id="save.v2"]`, and `## Controls` table cells where `.` is part of the HTML ID).
    fn add_literal_or_template_id(&mut self, raw: &str) {
        let id_part = raw.trim().trim_end_matches(['.', ',', ';', ':', ')']);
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

    /// Add a CSS shorthand selector ID (`tag#save.primary` or `#save.primary`), stripping
    /// trailing `.class` suffixes outside template placeholders.
    fn add_css_shorthand_id(&mut self, raw: &str) {
        let cleaned = raw.trim().trim_end_matches(['.', ',', ';', ':', ')']);
        if cleaned.is_empty() {
            return;
        }
        let id_part = if !cleaned.contains('<') && !cleaned.contains('{') && !cleaned.contains('*')
        {
            cleaned.split('.').next().unwrap_or(cleaned)
        } else {
            cleaned
        };
        self.add_literal_or_template_id(id_part);
    }
}

fn compile_template_id_regex(raw: &str) -> Option<Regex> {
    let mut pattern = String::from("^");
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0;
    let mut has_wildcard = false;
    while i < chars.len() {
        if chars[i] == '<' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '>') {
                pattern.push_str("[A-Za-z0-9_.:/@-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '{' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '}') {
                pattern.push_str("[A-Za-z0-9_.:/@-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '*' {
            pattern.push_str("[A-Za-z0-9_.:/@-]*");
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

fn format_padded(n: usize, sample_raw: &str) -> String {
    if sample_raw.starts_with('0') && sample_raw.len() > 1 {
        format!("{n:0width$}", width = sample_raw.len())
    } else {
        n.to_string()
    }
}

fn is_bare_control_ident(raw: &str) -> bool {
    if raw.is_empty() || raw.contains(char::is_whitespace) {
        return false;
    }
    let mut chars = raw.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphanumeric() || first == '_') {
        return false;
    }
    chars.all(|c| {
        c.is_ascii_alphanumeric()
            || matches!(
                c,
                '_' | '-' | ':' | '.' | '/' | '@' | '<' | '>' | '{' | '}' | '*'
            )
    })
}

fn is_file_extension_tag(tag: &str) -> bool {
    matches!(
        tag.to_ascii_lowercase().as_str(),
        "md" | "json" | "txt" | "rs" | "ts" | "js" | "py" | "css" | "yml" | "yaml" | "toml"
    )
}

/// Extract raw column-0 text from a Markdown table row before `table_cells` strips backticks.
fn raw_first_table_cell(line: &str) -> Option<&str> {
    let trimmed = line.trim();
    if !trimmed.contains('|') {
        return None;
    }
    let body = trimmed.strip_prefix('|').unwrap_or(trimmed);
    let mut escaped = false;
    for (idx, ch) in body.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' {
            escaped = true;
            continue;
        }
        if ch == '|' {
            return Some(body[..idx].trim());
        }
    }
    None
}

fn extract_ui_ids_from_text(text: &str, out: &mut DeclaredUiIds, detect_ui_marker: bool) {
    static TAG_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static BACKTICK_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static BACKTICK_TMPL_ID_RE: OnceLock<Regex> = OnceLock::new();
    static HTML_ID_ATTR_RE: OnceLock<Regex> = OnceLock::new();
    static BRACKET_ID_RE: OnceLock<Regex> = OnceLock::new();
    static NUMERIC_RANGE_2D_RE: OnceLock<Regex> = OnceLock::new();
    static NUMERIC_RANGE_1D_RE: OnceLock<Regex> = OnceLock::new();
    static CTRL_HEADING_RE: OnceLock<Regex> = OnceLock::new();

    let tag_hash_re = TAG_HASH_RE.get_or_init(|| {
        Regex::new(
            r"(?i)\b([a-z][a-z0-9-]*)#((?:<[A-Za-z0-9_ .:/@-]+>|\{[A-Za-z0-9_ .:/@-]+\}|[A-Za-z0-9_:*\-])+)",
        )
        .expect("re")
    });
    let backtick_hash_re = BACKTICK_HASH_RE.get_or_init(|| {
        Regex::new(r"`#((?:<[A-Za-z0-9_ .:/@-]+>|\{[A-Za-z0-9_ .:/@-]+\}|[A-Za-z0-9_:*\-])+)`")
            .expect("re")
    });
    let backtick_tmpl_id_re = BACKTICK_TMPL_ID_RE.get_or_init(|| {
        Regex::new(
            r"`([A-Za-z0-9_.-]+(?:<[A-Za-z0-9_ .:/@-]+>|\{[A-Za-z0-9_ .:/@-]+\})[A-Za-z0-9_.:<>{}/@-]*)`",
        )
        .expect("re")
    });
    // Allow literal dots in HTML `id="save.v2"` and `[id="save.v2"]`; require leading
    // start-of-line/whitespace/`<` so `data-id="foo"` never matches.
    let html_id_re = HTML_ID_ATTR_RE.get_or_init(|| {
        Regex::new(
            r#"(?:^|[\s<])id\s*=\s*["']((?:<[A-Za-z0-9_ .:/@-]+>|\{[A-Za-z0-9_ .:/@-]+\}|[A-Za-z0-9_.:*\-])+)["']"#,
        )
        .expect("re")
    });
    let bracket_id_re = BRACKET_ID_RE.get_or_init(|| {
        Regex::new(r#"\[\s*id\s*=\s*["']?([A-Za-z0-9_.:/@-]+)["']?\s*\]"#).expect("re")
    });
    // 2D documented grid range forms (never split on bare `-`):
    let range_2d_re = NUMERIC_RANGE_2D_RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:`?[a-z][a-z0-9-]*#|`)([A-Za-z0-9_:-]*?)([0-9]+)-([0-9]+)`?(?:\s*(?:\.\.|…|–|—)\s*|\s+(?:through|to)\s+)`?(?:[a-z][a-z0-9-]*#)?([A-Za-z0-9_:-]*?)([0-9]+)-([0-9]+)`?",
        )
        .expect("re")
    });
    // 1D documented range forms (never split on bare `-`; preserves zero-padding):
    let range_1d_re = NUMERIC_RANGE_1D_RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:`?[a-z][a-z0-9-]*#|`)([A-Za-z0-9_:-]*?)([0-9]+)`?(?:\s*(?:\.\.|…|–|—)\s*|\s+(?:through|to)\s+)`?(?:[a-z][a-z0-9-]*#)?([A-Za-z0-9_:-]*?)([0-9]+)`?",
        )
        .expect("re")
    });
    // Match UI control/layout headings without matching `## Screen state`.
    let ctrl_heading_re = CTRL_HEADING_RE.get_or_init(|| {
        Regex::new(
            r"(?i)^##\s+(?:Controls|Screen(?:\s+(?:controls|elements|layout))?|Layout|Views|Appearance)\s*$",
        )
        .expect("re")
    });

    if detect_ui_marker {
        let ops = extract_prose_operations(text);
        if ops.contains("render") || ops.contains("handle_event") {
            out.is_ui_prompt = true;
        }
    }

    let scan = scan_markdown_lines_and_fences(text);
    let mut in_controls_section = false;
    let mut in_controls_table = false;
    for item in scan.prose_lines() {
        let raw_line = item.text();
        let trimmed = raw_line.trim();
        if trimmed.starts_with("## ") {
            in_controls_section = ctrl_heading_re.is_match(trimmed);
            in_controls_table = false;
            if detect_ui_marker && in_controls_section {
                out.is_ui_prompt = true;
            }
        }
        let line = strip_markdown_link_targets_linear(raw_line);
        for cap in range_2d_re.captures_iter(&line) {
            let p1 = &cap[1];
            let p2 = &cap[4];
            if p1 == p2 || p2.is_empty() {
                if let (Ok(r1), Ok(c1), Ok(r2), Ok(c2)) = (
                    cap[2].parse::<usize>(),
                    cap[3].parse::<usize>(),
                    cap[5].parse::<usize>(),
                    cap[6].parse::<usize>(),
                ) {
                    // Checked arithmetic prevents overflow panic or wrap-to-zero OOM on huge indices.
                    if let (Some(dr), Some(dc)) = (
                        r2.checked_sub(r1).and_then(|d| d.checked_add(1)),
                        c2.checked_sub(c1).and_then(|d| d.checked_add(1)),
                    ) {
                        if dr.checked_mul(dc).is_some_and(|count| count <= 256) {
                            for r in r1..=r2 {
                                let rs = format_padded(r, &cap[2]);
                                for c in c1..=c2 {
                                    let cs = format_padded(c, &cap[3]);
                                    out.literals.insert(format!("{p1}{rs}-{cs}"));
                                }
                            }
                        }
                    }
                }
            }
        }
        for cap in range_1d_re.captures_iter(&line) {
            let p1 = &cap[1];
            let p2 = &cap[3];
            if p1 == p2 || p2.is_empty() {
                if let (Ok(start), Ok(end)) = (cap[2].parse::<usize>(), cap[4].parse::<usize>()) {
                    if end.checked_sub(start).is_some_and(|d| d <= 256) {
                        for n in start..=end {
                            out.literals
                                .insert(format!("{p1}{}", format_padded(n, &cap[2])));
                        }
                    }
                }
            }
        }
        let line_bytes = line.as_bytes();
        for cap in tag_hash_re.captures_iter(&line) {
            let m = cap.get(0).expect("match");
            let tag = &cap[1];
            // Reject file paths with fragments such as `contracts/roles.md#admin` inside prose or code spans.
            if is_file_extension_tag(tag) {
                continue;
            }
            if m.start() > 0 && matches!(line_bytes[m.start() - 1], b'/' | b'.' | b'\\' | b'_') {
                continue;
            }
            out.add_css_shorthand_id(&cap[2]);
        }
        for cap in backtick_hash_re.captures_iter(&line) {
            out.add_css_shorthand_id(&cap[1]);
        }
        for cap in backtick_tmpl_id_re.captures_iter(&line) {
            out.add_literal_or_template_id(&cap[1]);
        }
        for cap in html_id_re.captures_iter(&line) {
            out.add_literal_or_template_id(&cap[1]);
        }
        for cap in bracket_id_re.captures_iter(&line) {
            out.add_literal_or_template_id(&cap[1]);
        }
        // Under `## Controls` / `## Screen` / `## Layout` / `## Views` / `## Appearance`,
        // extract single backticked control identifiers from RAW table column 0 (before
        // `table_cells` strips backticks), preserving dotted IDs such as `save.v2`.
        if in_controls_section {
            let stripped_trim = line.trim();
            if stripped_trim.contains('|') && !stripped_trim.starts_with('#') {
                let cells = table_cells(stripped_trim);
                if is_separator_row(&cells) {
                    in_controls_table = true;
                } else if in_controls_table {
                    if let Some(raw_first) = raw_first_table_cell(stripped_trim) {
                        if let Some(inner) = raw_first
                            .strip_prefix('`')
                            .and_then(|s| s.strip_suffix('`'))
                        {
                            let bare = inner.trim().trim_start_matches('#');
                            if !bare.contains('#') && is_bare_control_ident(bare) {
                                out.add_literal_or_template_id(bare);
                            }
                        }
                    }
                }
            } else {
                in_controls_table = false;
            }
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
            } else if dep.ends_with(".md") {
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

/// True when a compiled HTML check asserts element ABSENCE (negative polarity).
fn is_negative_html_check(check: &Value, html_obj: &Map<String, Value>) -> bool {
    let kind = html_obj.get("kind").and_then(Value::as_str).unwrap_or("");
    let op = check.get("op").and_then(Value::as_str).unwrap_or("equals");
    let val = check.get("value");
    let num = val.and_then(|v| v.as_i64().or_else(|| v.as_u64().map(|u| u as i64)));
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

/// True when a compiled root-level `error` check (`path == ""`) asserts that NO error
/// occurred. Non-root checks such as `["error", "/retryable", "=", false]` inspect fields
/// of a present error object and therefore DO expect an error!
fn is_error_absence_check(check: &Value) -> bool {
    let op = check.get("op").and_then(Value::as_str).unwrap_or("equals");
    let val = check.get("value");
    // `exists: false` on `error` (root `""` OR non-root `/code`) passes when no error occurred.
    if op == "exists" && val == Some(&Value::Bool(false)) {
        return true;
    }
    // `equals null/false` or `count 0` indicates error absence ONLY at the error root `""`
    // (non-root `["error", "/retryable", "=", false]` requires a present error object).
    let path = check.get("path").and_then(Value::as_str).unwrap_or("");
    if !path.is_empty() {
        return false;
    }
    let num = val.and_then(|v| v.as_i64().or_else(|| v.as_u64().map(|u| u as i64)));
    (op == "equals" && matches!(val, Some(Value::Null | Value::Bool(false))))
        || (op == "count" && num == Some(0))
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
            arr.iter().any(|c| {
                c.get("target").and_then(Value::as_str) == Some("error")
                    && !is_error_absence_check(c)
            })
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

#[derive(Debug, Clone)]
enum MockOrigin {
    TopLevel,
    Step { step_entry: Option<String> },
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
    let explicit_overrides = Some(input.explicit_rule_overrides);
    let mut cache = PromptTextCache::new(read_file);
    let mut preflight_cache = PreflightCache::default();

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

    let step_entries: Vec<Option<String>> = steps
        .iter()
        .map(|s| step_entry_of(s, fallback_entry.as_deref()))
        .collect();
    let mut all_entry_prompts: BTreeSet<String> = BTreeSet::new();
    if let Some(ref ep) = fallback_entry {
        all_entry_prompts.insert(ep.clone());
    }
    for ep in step_entries.iter().flatten() {
        all_entry_prompts.insert(ep.clone());
    }

    let step_suppressed =
        |code: &str, step_entry: Option<&str>, cache: &mut PromptTextCache<'_, F>| -> bool {
            if scenario_list_suppresses_code_with_overrides(
                input.lint_suppress,
                code,
                explicit_overrides,
            ) {
                return true;
            }
            if let Some(ep) = step_entry {
                if let Some(text) = cache.get(ep) {
                    if markdown_suppresses_code_with_overrides(&text, code, explicit_overrides) {
                        return true;
                    }
                }
            }
            false
        };

    let entries_all_suppressed =
        |code: &str, entries: &[String], cache: &mut PromptTextCache<'_, F>| -> bool {
            if scenario_list_suppresses_code_with_overrides(
                input.lint_suppress,
                code,
                explicit_overrides,
            ) {
                return true;
            }
            if entries.is_empty() {
                return false;
            }
            entries.iter().all(|ep| {
                cache.get(ep).is_some_and(|text| {
                    markdown_suppresses_code_with_overrides(&text, code, explicit_overrides)
                })
            })
        };

    // Parse all top-level compiled simulation bindings using `pdd-core` exclusively.
    let mut top_bindings: BTreeMap<String, (BindingEffects, &Value)> = BTreeMap::new();
    if let Some(sim_obj) = doc.get("simulation").and_then(Value::as_object) {
        for (port, val) in sim_obj {
            if let Some(effects) = analyze_compiled_binding(val) {
                top_bindings.insert(port.clone(), (effects, val));
            }
        }
    }

    let step_overrides: Vec<Vec<(String, BindingEffects, &Value)>> =
        steps.iter().map(collect_compiled_step_overrides).collect();
    let has_any_binding =
        !top_bindings.is_empty() || step_overrides.iter().any(|ovs| !ovs.is_empty());

    // =========================================================================
    // GUARD 1a: `self-bound-port-prompt` (warn, uncounted preview)
    // =========================================================================
    {
        let mut reported_self_bound: HashSet<(String, String)> = HashSet::new();
        for (idx, step) in steps.iter().enumerate() {
            let step_id = step_id_of(step, idx);
            let step_op = step_op_of(step);
            let (Some(entry), Some(op)) = (step_entries[idx].as_deref(), step_op.as_deref()) else {
                continue;
            };
            if step_suppressed(CODE_SELF_BOUND_PORT_PROMPT, Some(entry), &mut cache) {
                continue;
            }
            let eff = EffectiveStepBindings {
                top: &top_bindings,
                overrides: &step_overrides[idx],
            };
            for (port, pb) in eff.iter_effects() {
                if pb.kind != BindingKind::Adapter {
                    continue;
                }
                let Some((tp, to)) = &pb.adapter_target else {
                    continue;
                };
                if tp == entry
                    && to == op
                    && operation_reaches_port(
                        entry,
                        op,
                        port,
                        &eff,
                        visible_set,
                        &mut cache,
                        &mut preflight_cache,
                    )
                    && reported_self_bound.insert((step_id.clone(), port.to_string()))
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
    // =========================================================================
    {
        let mut reported_cycles: HashSet<String> = HashSet::new();
        for (idx, step) in steps.iter().enumerate() {
            let step_id = step_id_of(step, idx);
            let step_op = step_op_of(step);
            let (Some(entry), Some(op)) = (step_entries[idx].as_deref(), step_op.as_deref()) else {
                continue;
            };
            if step_suppressed(CODE_PORT_PROMPT_CYCLE, Some(entry), &mut cache) {
                continue;
            }
            let eff = EffectiveStepBindings {
                top: &top_bindings,
                overrides: &step_overrides[idx],
            };
            if !eff.has_adapters() {
                continue;
            }
            if let Some(cycle_path) = find_reachable_adapter_cycle(
                entry,
                op,
                &eff,
                visible_set,
                &mut cache,
                &mut preflight_cache,
            ) {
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
    // =========================================================================
    if input.resolved_world.availability == WorldAvailability::Known
        && input.simulation_valid
        && !input.has_dollar_simulation
    {
        let simulation_omitted = doc.get("simulation").is_none();
        // Match `pdd-runtime` default-state condition: any world object with at least one key
        // (including `{"items": []}`) auto-wires default state ports when a step has no bindings.
        let world_has_keys = input
            .resolved_world
            .exact
            .as_object()
            .is_some_and(|entries| !entries.is_empty());
        let mut prior_writes: Vec<String> = Vec::new();
        let mut reported_mut: HashSet<(String, String, Option<String>)> = HashSet::new();

        for (idx, step) in steps.iter().enumerate() {
            let step_id = step_id_of(step, idx);
            let step_entry = step_entries[idx].as_deref();
            let step_op = step_op_of(step);
            let eff = EffectiveStepBindings {
                top: &top_bindings,
                overrides: &step_overrides[idx],
            };

            if eff.has_unknown_effects() {
                break;
            }
            if eff.is_empty() && (simulation_omitted || world_has_keys) {
                break;
            }
            let Some(ep) = step_entry else {
                break;
            };
            let (reachable_prompts, truncated) = collect_reachable_prompts(
                ep,
                step_op.as_deref(),
                &eff,
                visible_set,
                &mut cache,
                &mut preflight_cache,
            );
            if truncated {
                break;
            }
            let has_unreadable_or_unbound_state = reachable_prompts.iter().any(|p| {
                cache
                    .get(p)
                    .is_none_or(|text| prompt_uses_unbound_default_state_port(&text, &eff))
            });
            if has_unreadable_or_unbound_state {
                break;
            }

            let step_writes: Vec<String> = eff
                .iter_effects()
                .into_iter()
                .flat_map(|(_, b)| b.write_pointers.iter().cloned())
                .collect();
            let mut covered_writes = prior_writes.clone();
            covered_writes.extend(step_writes.iter().cloned());

            if !step_suppressed(CODE_UNBACKED_WORLD_MUTATION, Some(ep), &mut cache) {
                if let Some(exact_step) = exact_steps.get(idx) {
                    let step_input = exact_step.get("input");
                    if let Some(checks) = exact_step.get("checks").and_then(ExactValue::as_array) {
                        for chk in checks {
                            if let StaticVerdict::CannotHold { .. } =
                                evaluate_world_check_static_against_world(
                                    chk,
                                    input.resolved_world,
                                    &covered_writes,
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

            prior_writes = covered_writes;
        }
    }

    // =========================================================================
    // GUARD 2b: `unbacked-world-seed` (default `off`; skipped completely unless enabled!)
    // =========================================================================
    let all_entries_vec: Vec<String> = all_entry_prompts.iter().cloned().collect();
    if input.unbacked_seed_enabled
        && input.resolved_world.availability == WorldAvailability::Known
        && input.simulation_valid
        && !input.has_dollar_simulation
        && has_any_binding
        && !entries_all_suppressed(CODE_UNBACKED_WORLD_SEED, &all_entries_vec, &mut cache)
        && !scenario_has_zero_call_negative_probe(exact_steps)
    {
        let mut seed_relevant_prompts: BTreeSet<String> = all_entry_prompts.clone();
        let mut any_truncated = false;
        for (idx, step) in steps.iter().enumerate() {
            if let Some(ep) = step_entries[idx].as_deref() {
                let eff = EffectiveStepBindings {
                    top: &top_bindings,
                    overrides: &step_overrides[idx],
                };
                let (reachable, truncated) = collect_reachable_prompts(
                    ep,
                    step_op_of(step).as_deref(),
                    &eff,
                    visible_set,
                    &mut cache,
                    &mut preflight_cache,
                );
                if truncated {
                    any_truncated = true;
                    break;
                }
                for rp in reachable {
                    seed_relevant_prompts.insert(rp);
                }
            }
        }
        let simulation_omitted = doc.get("simulation").is_none();
        let world_has_keys = input
            .resolved_world
            .exact
            .as_object()
            .is_some_and(|entries| !entries.is_empty());
        let any_step_implicit_default_state = steps.iter().enumerate().any(|(idx, _)| {
            let eff = EffectiveStepBindings {
                top: &top_bindings,
                overrides: &step_overrides[idx],
            };
            eff.is_empty() && (simulation_omitted || world_has_keys)
        });
        let uses_default_state = any_truncated
            || any_step_implicit_default_state
            || seed_relevant_prompts.iter().any(|ep| {
                cache
                    .get(ep)
                    .is_none_or(|t| prompt_uses_any_default_state_port(&t))
            });
        let has_unknown_binding = top_bindings.values().any(|(b, _)| b.has_unknown_effects)
            || step_overrides
                .iter()
                .flatten()
                .any(|(_, b, _)| b.has_unknown_effects);

        if !uses_default_state && !has_unknown_binding {
            let mut used_pointers: Vec<String> = Vec::new();
            for b in top_bindings
                .values()
                .map(|(b, _)| b)
                .chain(step_overrides.iter().flatten().map(|(_, b, _)| b))
            {
                used_pointers.extend(b.read_pointers.iter().cloned());
                used_pointers.extend(b.write_pointers.iter().cloned());
            }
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
    // =========================================================================
    {
        let mut ui_cache: HashMap<String, Option<DeclaredUiIds>> = HashMap::new();
        let mut reported_selectors: HashSet<(String, String)> = HashSet::new();
        let mut reported_actions: HashSet<(String, String)> = HashSet::new();

        for (idx, step) in steps.iter().enumerate() {
            let step_id = step_id_of(step, idx);
            let Some(step_entry) = step_entries[idx].as_deref() else {
                continue;
            };
            let check_html =
                !step_suppressed(CODE_UNDECLARED_HTML_SELECTOR, Some(step_entry), &mut cache);
            let check_action =
                !step_suppressed(CODE_UNDECLARED_SCREEN_ACTION, Some(step_entry), &mut cache);
            if !check_html && !check_action {
                continue;
            }
            if !visible_set.is_empty() && !visible_set.contains(step_entry) {
                continue;
            }
            let declared = ui_cache
                .entry(step_entry.to_string())
                .or_insert_with(|| collect_declared_ui_ids(step_entry, visible_set, &mut cache));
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
                            && reported_selectors.insert((step_entry.to_string(), id.clone()))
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
                            && reported_actions.insert((step_entry.to_string(), target_id.clone()))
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
    // GUARD 4 (Split, strictly two-pass & order-independent):
    //   Pass 1 (4a): `mocked-port-owner-shadow` (warn, uncounted preview) — records per-entry
    //                structural shadows across ALL mock entries before 4b or 4c runs.
    //   Pass 2 (4b): `mocked-port-return-shape` (warn, uncounted preview)
    //   Pass 3 (4c): `mocked-port-owner-mismatch` (error, Takes parity per Story)
    // =========================================================================
    let mut mock_entries: Vec<(String, String, &BindingEffects, &Value, MockOrigin)> = Vec::new();
    for (port_name, (pb, raw_val)) in &top_bindings {
        if pb.is_mock || pb.is_port_write {
            mock_entries.push((
                format!("simulation.{port_name}"),
                port_name.clone(),
                pb,
                *raw_val,
                MockOrigin::TopLevel,
            ));
        }
    }
    for (idx, ovs) in step_overrides.iter().enumerate() {
        let step_id = step_id_of(&steps[idx], idx);
        let se = step_entries[idx].clone();
        for (port_name, pb, raw_val) in ovs {
            if pb.is_mock || pb.is_port_write {
                mock_entries.push((
                    format!("steps.{step_id}.simulation_overrides.{port_name}"),
                    port_name.clone(),
                    pb,
                    *raw_val,
                    MockOrigin::Step {
                        step_entry: se.clone(),
                    },
                ));
            }
        }
    }

    if !mock_entries.is_empty() {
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

        // Per-entry parsed port declarations & calls (never merged across unrelated steps).
        let mut declared_ports_by_entry: HashMap<String, HashSet<String>> = HashMap::new();
        for ep in &entry_prompts {
            let mut ports = HashSet::new();
            if let Some(text) = cache.get(ep) {
                ports.extend(parse_plain_markdown_ports(&text));
                for call in parse_plain_markdown_calls(&text) {
                    if call.valid && !call.full.is_empty() {
                        ports.insert(call.full);
                    }
                }
            }
            declared_ports_by_entry.insert(ep.clone(), ports);
        }

        // Preload non-`native-only` candidate owners with their operations, declared external
        // ports, and declared calls (so thin, linked, and same-part wrappers are handled
        // uniformly across Guards 4a, 4b, and 4c).
        let mut shadow_candidates: BTreeSet<String> = linked_prompts.iter().cloned().collect();
        for ep in &entry_prompts {
            shadow_candidates.insert(ep.clone());
        }
        type OwnerRec = (
            String,
            BTreeSet<String>,
            HashSet<String>,
            HashSet<String>,
            String,
        );
        let mut shadow_owner_info: Vec<OwnerRec> = Vec::new();
        for lp in &shadow_candidates {
            if let Some(text) = cache.get(lp) {
                if is_native_only_prompt(&text) {
                    continue;
                }
                let ops = extract_prose_operations(&text);
                let ext_ports = parse_plain_markdown_ports(&text);
                let called_ports: HashSet<String> = parse_plain_markdown_calls(&text)
                    .into_iter()
                    .filter(|c| c.valid && !c.full.is_empty())
                    .map(|c| c.full)
                    .collect();
                shadow_owner_info.push((lp.clone(), ops, ext_ports, called_ports, text));
            }
        }

        let linked_set: HashSet<&str> = linked_prompts.iter().map(String::as_str).collect();
        let linked_only_owners: Vec<&OwnerRec> = shadow_owner_info
            .iter()
            .filter(|(lp, _, _, _, _)| {
                linked_set.contains(lp.as_str()) && !entry_prompts.contains(lp)
            })
            .collect();

        // Determine the relevant entry prompts for a mock binding:
        // - Step override: strictly that step's entry prompt.
        // - Top-level `simulation.<port>`: inheriting steps whose entry reaches or declares
        //   `<port>` (so unrelated steps in a multi-entry journey do not block per-prompt
        //   suppression or distort shadow checks!), falling back to all inheriting steps' entries
        //   only when no step explicitly calls/declares `<port>`.
        let mut scope_entries_per_mock: Vec<Vec<String>> = Vec::with_capacity(mock_entries.len());
        for (_, port_name, _, _, origin) in &mock_entries {
            let entries = match origin {
                MockOrigin::Step { step_entry } => step_entry.iter().cloned().collect(),
                MockOrigin::TopLevel => {
                    if steps.is_empty() {
                        all_entries_vec.clone()
                    } else {
                        let mut relevant: BTreeSet<String> = BTreeSet::new();
                        let mut all_inheriting: BTreeSet<String> = BTreeSet::new();
                        for (idx, ovs) in step_overrides.iter().enumerate() {
                            if ovs.iter().any(|(p, _, _)| p == port_name) {
                                continue;
                            }
                            let Some(ep) = step_entries[idx].as_deref() else {
                                continue;
                            };
                            all_inheriting.insert(ep.to_string());
                            let declared = declared_ports_by_entry
                                .get(ep)
                                .is_some_and(|s| s.contains(port_name.as_str()));
                            let reaches = declared
                                || step_op_of(&steps[idx]).as_deref().is_some_and(|op| {
                                    let eff = EffectiveStepBindings {
                                        top: &top_bindings,
                                        overrides: &step_overrides[idx],
                                    };
                                    operation_reaches_port(
                                        ep,
                                        op,
                                        port_name,
                                        &eff,
                                        visible_set,
                                        &mut cache,
                                        &mut preflight_cache,
                                    )
                                });
                            if reaches {
                                relevant.insert(ep.to_string());
                            }
                        }
                        if !relevant.is_empty() {
                            relevant.into_iter().collect()
                        } else if !all_inheriting.is_empty() {
                            all_inheriting.into_iter().collect()
                        } else {
                            all_entries_vec.clone()
                        }
                    }
                }
            };
            scope_entries_per_mock.push(entries);
        }

        // PASS 1 (Guard 4a) + Per-Entry Eligibility:
        // Evaluate shadow AND suppression independently for EACH entry `ep` in `scope_entries`
        // so mixed-entry top-level mocks (e.g., Entry A shadowed + Entry B suppressing 4c)
        // never cross-contaminate one another!
        let mut eligible_for_4b: Vec<bool> = vec![false; mock_entries.len()];
        let mut eligible_for_4c: Vec<bool> = vec![false; mock_entries.len()];
        let mut reported_shadow_ports: HashSet<String> = HashSet::new();

        for (entry_idx, (scope_label, port_name, pb, _, _)) in mock_entries.iter().enumerate() {
            let Some((prefix, op)) = port_name.split_once('.') else {
                continue;
            };
            let scope_entries = &scope_entries_per_mock[entry_idx];
            let matching_prefix: Vec<&OwnerRec> = shadow_owner_info
                .iter()
                .filter(|(lp, _, _, _, _)| prompt_matches_port_prefix(lp, prefix))
                .collect();
            let matching_shadow: Vec<&OwnerRec> = matching_prefix
                .iter()
                .copied()
                .filter(|(_, ops, _, _, _)| ops.contains(op))
                .collect();

            // A prompt matching `<prefix>` declaring `port_name` in `## External ports`, or a
            // matching owner of `<op>` calling `port_name`, marks `port_name` as a wrapped
            // external boundary (never shadowed by Guard 4a!).
            let wrapped_external = matching_prefix
                .iter()
                .any(|(_, _, ext_ports, _, _)| ext_ports.contains(port_name.as_str()))
                || matching_shadow
                    .iter()
                    .any(|(_, _, _, called_ports, _)| called_ports.contains(port_name.as_str()));

            let list_sup_4a = scenario_list_suppresses_code_with_overrides(
                input.lint_suppress,
                CODE_MOCKED_PORT_OWNER_SHADOW,
                explicit_overrides,
            );
            let list_sup_4b = scenario_list_suppresses_code_with_overrides(
                input.lint_suppress,
                CODE_MOCKED_PORT_OWNER_RETURN_SHAPE,
                explicit_overrides,
            );
            let list_sup_4c = scenario_list_suppresses_code_with_overrides(
                input.lint_suppress,
                CODE_MOCKED_PORT_OWNER_MISMATCH,
                explicit_overrides,
            );

            if scope_entries.is_empty() {
                eligible_for_4b[entry_idx] = !list_sup_4b;
                eligible_for_4c[entry_idx] = !list_sup_4c;
                continue;
            }

            let mut any_eligible_4b = false;
            let mut any_eligible_4c = false;
            for ep in scope_entries {
                let ep_declares = declared_ports_by_entry
                    .get(ep)
                    .is_some_and(|set| set.contains(port_name.as_str()));
                let mut ep_shadow_owner: Option<&str> = None;
                if !wrapped_external && !ep_declares && !matching_shadow.is_empty() {
                    let ep_part = prompt_part_dir(ep);
                    for (lp, _, _, _, _) in &matching_shadow {
                        let same_part = ep_part.is_some() && prompt_part_dir(lp) == ep_part;
                        if lp == ep || same_part {
                            ep_shadow_owner = Some(lp.as_str());
                            break;
                        }
                    }
                }
                if let Some(shadowed_lp) = ep_shadow_owner {
                    let sup_4a = list_sup_4a
                        || cache.get(ep).is_some_and(|t| {
                            markdown_suppresses_code_with_overrides(
                                &t,
                                CODE_MOCKED_PORT_OWNER_SHADOW,
                                explicit_overrides,
                            )
                        });
                    if !sup_4a && reported_shadow_ports.insert(port_name.clone()) {
                        findings.push(
                            RawFinding::new(
                                rel_path,
                                1,
                                14,
                                CODE_MOCKED_PORT_OWNER_SHADOW,
                                "scenario",
                                rule_default_severity(CODE_MOCKED_PORT_OWNER_SHADOW),
                                format!(
                                    "({scope_label}) Port `{port_name}` is mocked with `{}`, shadowing real owner `{shadowed_lp}#{op}` in the same scenario/part.",
                                    pb.action
                                ),
                                Some(format!(
                                    "Bind `{port_name}` via `port.prompt({shadowed_lp}#{op})` if exercising the owner, or declare `{port_name}` in `## External ports` if mocking a boundary."
                                )),
                            )
                            .with_rerun("pdd lint"),
                        );
                    }
                    // This entry is structurally shadowed, so neither 4b nor 4c runs for `ep`.
                    continue;
                }
                let sup_4b = list_sup_4b
                    || cache.get(ep).is_some_and(|t| {
                        markdown_suppresses_code_with_overrides(
                            &t,
                            CODE_MOCKED_PORT_OWNER_RETURN_SHAPE,
                            explicit_overrides,
                        )
                    });
                if !sup_4b {
                    any_eligible_4b = true;
                }
                let sup_4c = list_sup_4c
                    || cache.get(ep).is_some_and(|t| {
                        markdown_suppresses_code_with_overrides(
                            &t,
                            CODE_MOCKED_PORT_OWNER_MISMATCH,
                            explicit_overrides,
                        )
                    });
                if !sup_4c {
                    any_eligible_4c = true;
                }
            }
            eligible_for_4b[entry_idx] = any_eligible_4b;
            eligible_for_4c[entry_idx] = any_eligible_4c;
        }

        // PASS 2 (Guard 4b): Return shape check on eligible fixture bindings with a unique
        // linked (non-entry, non-native, non-wrapper) owner.
        let mut reported_return_ports: HashSet<String> = HashSet::new();
        if input.simulation_valid {
            for (entry_idx, (scope_label, port_name, pb, raw_val, _)) in
                mock_entries.iter().enumerate()
            {
                if !pb.is_fixture_lookup
                    || !eligible_for_4b[entry_idx]
                    || reported_return_ports.contains(port_name)
                {
                    continue;
                }
                let Some((prefix, op)) = port_name.split_once('.') else {
                    continue;
                };
                // Skip if any prompt matching `<prefix>` declares `port_name` as an external port.
                if shadow_owner_info.iter().any(|(lp, _, ext_ports, _, _)| {
                    prompt_matches_port_prefix(lp, prefix) && ext_ports.contains(port_name.as_str())
                }) {
                    continue;
                }
                let linked_matching: Vec<&&OwnerRec> = linked_only_owners
                    .iter()
                    .filter(|(lp, ops, _, _, _)| {
                        prompt_matches_port_prefix(lp, prefix) && ops.contains(op)
                    })
                    .collect();
                if linked_matching.len() != 1 {
                    continue;
                }
                let (lp, _, ext_ports, called_ports, text) = linked_matching[0];
                if ext_ports.contains(port_name.as_str())
                    || called_ports.contains(port_name.as_str())
                {
                    continue;
                }
                if let Some(req_keys) = extract_interface_required_return_keys(text, op) {
                    let r_tmpl = raw_val.get("result_template");
                    let r_ptr = raw_val.get("result_value_pointer").and_then(Value::as_str);
                    if let Some(cases) = raw_val.get("cases").and_then(Value::as_array) {
                        for case in cases {
                            let Some(res) = case.get("result") else {
                                continue;
                            };
                            let Some(composed) = compose_fixture_reply(r_tmpl, r_ptr, res) else {
                                continue;
                            };
                            let missing: Vec<&str> = match &composed {
                                Value::Object(ret_obj) => {
                                    if reply_looks_like_error_envelope(ret_obj) {
                                        continue;
                                    }
                                    req_keys
                                        .iter()
                                        .filter(|k| !ret_obj.contains_key(k.as_str()))
                                        .map(String::as_str)
                                        .collect()
                                }
                                _ => req_keys.iter().map(String::as_str).collect(),
                            };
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

        // PASS 3 (Guard 4c): Deterministic `Takes` argument-key parity (`mocked-port-owner-mismatch`).
        let mut fixture_arg_checks: Vec<FixtureArgCheck> = Vec::new();
        for (entry_idx, (scope_label, port_name, pb, _, _)) in mock_entries.into_iter().enumerate()
        {
            if pb.is_fixture_lookup
                && !pb.fixture_arg_objects.is_empty()
                && eligible_for_4c[entry_idx]
            {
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
            &mut |p| cache.get(p),
            findings,
        );
    }
}

// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Deterministic offline runtime-parity guards operating exclusively on typed
//! compiled v1 scenarios using `pdd-core`'s canonical evaluator, world-seed
//! provenance resolver, HTML selector parser, and simulation binding effect model.

use crate::rules::directives::{
    markdown_suppresses_code_with_overrides, scenario_list_suppresses_code_with_overrides,
};
mod html_controls;
mod takes;

use crate::rules::registry::rule_default_severity;
pub use crate::rules::registry::{
    CODE_MOCKED_PORT_OWNER_MISMATCH, CODE_MOCKED_PORT_OWNER_RETURN_SHAPE,
    CODE_MOCKED_PORT_OWNER_SHADOW, CODE_PORT_PROMPT_CYCLE, CODE_SELF_BOUND_PORT_PROMPT,
    CODE_UNBACKED_WORLD_MUTATION, CODE_UNBACKED_WORLD_SEED, CODE_UNDECLARED_HTML_SELECTOR,
    CODE_UNDECLARED_SCREEN_ACTION,
};
use crate::rules::RawFinding;
use html_controls::{
    collect_declared_ui_ids, extract_target_id_candidates, is_negative_html_check,
    reply_looks_like_error_envelope, step_expects_error, DeclaredUiIds,
};
use pdd_core::discovery::preflight::{
    extract_prose_operations, parse_plain_markdown_calls, parse_plain_markdown_ports,
    resolve_plain_markdown_call_target, PreflightCache, BUILTIN_STDLIB_PORTS, DEFAULT_STATE_PORTS,
};
use pdd_core::prompt_meta::is_native_only_prompt;
use pdd_core::scenario::evaluate::{
    collect_check_world_pointers, pointer_is_clock, pointers_overlap, StaticVerdict,
};
use pdd_core::scenario::exact_json::{resolve_json_pointer, ExactValue, PointerLookup};
use pdd_core::scenario::world_seed::{
    evaluate_world_check_static_against_world, ResolvedWorld, WorldAvailability,
};
use pdd_core::scenario::{
    analyze_compiled_binding, compose_fixture_reply, extract_html_selector_id, BindingEffects,
    BindingKind,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use takes::{
    collect_mocked_port_takes_findings, extract_interface_required_return_keys,
    normalize_prompt_path, prompt_matches_port_prefix, prompt_part_dir, FixtureArgCheck,
};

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

/// Collect every reachable prompt `(cur_prompt)` whose reachable operation declares a call to
/// `target_port`. Used by Guard 4a to recognize when an entry delegates `target_port` to a
/// downstream callee that explicitly declares `target_port` in `## External ports`.
fn collect_port_callers<F>(
    entry_prompt: &str,
    entry_op: &str,
    target_port: &str,
    eff_bindings: &EffectiveStepBindings<'_>,
    visible_set: &HashSet<String>,
    cache: &mut PromptTextCache<'_, F>,
    preflight_cache: &mut PreflightCache,
) -> BTreeSet<String>
where
    F: FnMut(&str) -> Option<String>,
{
    const MAX_VISITED: usize = 4096;
    let mut visited: HashSet<NodeKey> = HashSet::new();
    let mut callers: BTreeSet<String> = BTreeSet::new();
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
            callers.insert(cur_prompt);
        }
        for (next_node, _) in edges {
            if !visited.contains(&next_node) {
                stack.push(next_node);
            }
        }
    }
    callers
}

/// Check whether `(entry_prompt, entry_op)` reaches any unreadable prompt, hits the traversal
/// budget, or invokes an unbound default-state port (`kv.*`/`world.*`) along its ACTUALLY
/// reachable operation call graph (never polluted by unused adapters or unrelated operations!).
fn step_has_unbound_default_state_or_unknown<F>(
    entry_prompt: &str,
    entry_op: Option<&str>,
    eff_bindings: &EffectiveStepBindings<'_>,
    visible_set: &HashSet<String>,
    cache: &mut PromptTextCache<'_, F>,
    preflight_cache: &mut PreflightCache,
) -> bool
where
    F: FnMut(&str) -> Option<String>,
{
    const MAX_NODES: usize = 256;
    let Some(op) = entry_op else {
        let mut fallback: BTreeSet<String> = BTreeSet::new();
        fallback.insert(entry_prompt.to_string());
        for (_, b) in eff_bindings.iter_effects() {
            if b.kind == BindingKind::Adapter {
                if let Some((tp, _)) = &b.adapter_target {
                    fallback.insert(tp.clone());
                }
            }
        }
        return fallback.iter().any(|p| {
            cache
                .get(p)
                .is_none_or(|text| prompt_uses_unbound_default_state_port(&text, eff_bindings))
        });
    };
    let mut visited: HashSet<NodeKey> = HashSet::new();
    let mut queue: VecDeque<NodeKey> = VecDeque::new();
    let start = (entry_prompt.to_string(), op.to_string());
    visited.insert(start.clone());
    queue.push_back(start);
    while let Some((cur_prompt, cur_op)) = queue.pop_front() {
        let Some(text) = cache.get(&cur_prompt) else {
            return true;
        };
        let (declared_ports, edges) = reachable_call_edges(
            &cur_prompt,
            &cur_op,
            eff_bindings,
            visible_set,
            cache,
            preflight_cache,
        );
        if declared_ports
            .iter()
            .any(|p| DEFAULT_STATE_PORTS.contains(&p.as_str()) && eff_bindings.get(p).is_none())
        {
            return true;
        }
        // If the prompt declares an unbound default-state port in `## External ports` without
        // scoping that port exclusively to OTHER operations in a `Calls` column (for example,
        // a prompt whose `## Interface` omits a `Calls` column or has prose-only specs), fail open.
        let ext_ports = parse_plain_markdown_ports(&text);
        let all_calls = parse_plain_markdown_calls(&text);
        if DEFAULT_STATE_PORTS.iter().any(|p| {
            let bare_mod_only = p.split_once('.').is_some_and(|(m, _)| {
                let prefix = format!("{m}.");
                ext_ports.contains(m) && !ext_ports.iter().any(|k| k.starts_with(&prefix))
            });
            (ext_ports.contains(*p) || bare_mod_only)
                && eff_bindings.get(p).is_none()
                && !{
                    let mut saw_any = false;
                    let mut all_other_ops = true;
                    for c in &all_calls {
                        if c.valid && c.full == *p {
                            saw_any = true;
                            if c.source_operation().is_none_or(|src| src == cur_op) {
                                all_other_ops = false;
                                break;
                            }
                        }
                    }
                    saw_any && all_other_ops
                }
        }) {
            return true;
        }
        for (next_node, _) in edges {
            if visited.len() >= MAX_NODES {
                return true;
            }
            if visited.insert(next_node.clone()) {
                queue.push_back(next_node);
            }
        }
    }
    false
}

/// Collect all prompts reachable from `(entry_prompt, entry_op)` via local calls,
/// direct peer calls, and actually-called effective adapter bindings.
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
    let Some(op) = entry_op else {
        for (_, b) in eff_bindings.iter_effects() {
            if b.kind == BindingKind::Adapter {
                if let Some((tp, _)) = &b.adapter_target {
                    prompts.insert(tp.clone());
                }
            }
        }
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
                rev_path.reverse();
                // Canonicalize cycle rotation (lexicographically smallest `prompt#op` first) so
                // steps entering different nodes of the same cycle deduplicate cleanly.
                let mut ring: Vec<String> = rev_path
                    .into_iter()
                    .map(|idx| format!("{}#{}", id_to_node[idx].0, id_to_node[idx].1))
                    .collect();
                if let Some((min_pos, _)) = ring.iter().enumerate().min_by(|a, b| a.1.cmp(b.1)) {
                    ring.rotate_left(min_pos);
                }
                if let Some(first) = ring.first().cloned() {
                    ring.push(first);
                }
                return Some(ring.join(" -> "));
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
            if chk.get("target").and_then(ExactValue::as_str) != Some("calls") {
                continue;
            }
            let op = chk.get("op").and_then(ExactValue::as_str);
            let val = chk.get("value").and_then(ExactValue::as_exact_bigint);
            let is_zero_probe = match (op, val) {
                (Some("equals" | "count" | "at_most" | "lte"), Some(bi)) => bi.is_zero(),
                (Some("lt"), Some(bi)) => bi == pdd_core::scenario::exact_json::BigInt::from_u64(1),
                _ => false,
            };
            if is_zero_probe {
                return true;
            }
        }
    }
    false
}

#[derive(Debug, Clone)]
enum MockOrigin {
    TopLevel,
    Step {
        step_idx: usize,
        step_entry: Option<String>,
    },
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
    for ep in step_entries.iter().flatten() {
        all_entry_prompts.insert(ep.clone());
    }
    if all_entry_prompts.is_empty() {
        if let Some(ref ep) = fallback_entry {
            all_entry_prompts.insert(ep.clone());
        }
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
        let mut prior_writes: BTreeSet<String> = BTreeSet::new();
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
            if step_has_unbound_default_state_or_unknown(
                ep,
                step_op.as_deref(),
                &eff,
                visible_set,
                &mut cache,
                &mut preflight_cache,
            ) {
                break;
            }

            for (_, b) in eff.iter_effects() {
                for wp in &b.write_pointers {
                    prior_writes.insert(wp.clone());
                }
            }
            let covered_writes: Vec<String> = prior_writes.iter().cloned().collect();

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
            let declared = ui_cache.entry(step_entry.to_string()).or_insert_with(|| {
                collect_declared_ui_ids(step_entry, visible_set, &mut |p| cache.get(p))
            });
            let Some(ui_ids) = declared.as_ref().filter(|u| u.is_ui_prompt()) else {
                continue;
            };
            if ui_ids.is_empty() {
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
                        let (raw_id, stripped_id) = extract_target_id_candidates(raw_target);
                        let target_id = if !raw_id.is_empty() {
                            raw_id.clone()
                        } else {
                            stripped_id.clone()
                        };
                        let matched = (!raw_id.is_empty() && ui_ids.matches(&raw_id))
                            || (!stripped_id.is_empty() && ui_ids.matches(&stripped_id));
                        if !target_id.is_empty()
                            && !matched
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
                        step_idx: idx,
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

        // Per-entry explicit `## External ports` declarations (strictly NOT mixed with
        // prompt-wide `Calls` so an unrelated operation in another entry never contaminates
        // per-step mock scoping or suppression).
        let mut ext_ports_by_entry: HashMap<String, HashSet<String>> = HashMap::new();
        for ep in &entry_prompts {
            let ports = cache
                .get(ep)
                .map(|text| parse_plain_markdown_ports(&text))
                .unwrap_or_default();
            ext_ports_by_entry.insert(ep.clone(), ports);
        }

        // Preload non-`native-only` candidate owners with their operations, declared external
        // ports, and declared calls (also recording unreadable candidates so Guard 4b never
        // manufactures a unique owner when another matching candidate is unreadable).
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
        let mut unreadable_candidates: Vec<String> = Vec::new();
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
            } else {
                unreadable_candidates.push(lp.clone());
            }
        }
        let ops_by_prompt: HashMap<&str, &BTreeSet<String>> = shadow_owner_info
            .iter()
            .map(|(lp, ops, _, _, _)| (lp.as_str(), ops))
            .collect();
        let ext_ports_by_prompt: HashMap<&str, &HashSet<String>> = shadow_owner_info
            .iter()
            .map(|(lp, _, ext, _, _)| (lp.as_str(), ext))
            .collect();
        let linked_set: HashSet<&str> = linked_prompts.iter().map(String::as_str).collect();

        // Determine the relevant entry prompts and per-entry actual port callers for each mock:
        // - Step override: strictly that step's entry prompt (and callers from that step).
        // - Top-level `simulation.<port>`: inheriting steps whose EXECUTED operation reaches
        //   `<port>` OR directly enters a prompt owning `<prefix>.<op>` (so an unrelated op
        //   on Entry B never defeats Entry A's suppression, while direct entry into an owner
        //   still triggers Guard 4a!). Falls back to entries declaring `<port>` in `## External
        //   ports`, then all inheriting entries, only when no step reaches/enters `<port>`.
        let mut scope_entries_per_mock: Vec<Vec<String>> = Vec::with_capacity(mock_entries.len());
        let mut callers_by_mock_entry: Vec<HashMap<String, BTreeSet<String>>> =
            Vec::with_capacity(mock_entries.len());
        for (_, port_name, _, _, origin) in &mock_entries {
            let mut ep_callers: HashMap<String, BTreeSet<String>> = HashMap::new();
            let entries = match origin {
                MockOrigin::Step {
                    step_idx,
                    step_entry,
                } => {
                    if let Some(ep) = step_entry.as_deref() {
                        if let Some(op) = step_op_of(&steps[*step_idx]).as_deref() {
                            let eff = EffectiveStepBindings {
                                top: &top_bindings,
                                overrides: &step_overrides[*step_idx],
                            };
                            let found = collect_port_callers(
                                ep,
                                op,
                                port_name,
                                &eff,
                                visible_set,
                                &mut cache,
                                &mut preflight_cache,
                            );
                            ep_callers.entry(ep.to_string()).or_default().extend(found);
                        }
                    }
                    step_entry.iter().cloned().collect()
                }
                MockOrigin::TopLevel => {
                    if steps.is_empty() {
                        all_entries_vec.clone()
                    } else {
                        let port_parts = port_name.split_once('.');
                        let mut relevant: BTreeSet<String> = BTreeSet::new();
                        let mut ext_declared_entries: BTreeSet<String> = BTreeSet::new();
                        let mut all_inheriting: BTreeSet<String> = BTreeSet::new();
                        for (idx, ovs) in step_overrides.iter().enumerate() {
                            if ovs.iter().any(|(p, _, _)| p == port_name) {
                                continue;
                            }
                            let Some(ep) = step_entries[idx].as_deref() else {
                                continue;
                            };
                            all_inheriting.insert(ep.to_string());
                            if ext_ports_by_entry
                                .get(ep)
                                .is_some_and(|s| s.contains(port_name.as_str()))
                            {
                                ext_declared_entries.insert(ep.to_string());
                            }
                            let directly_enters_owner = port_parts.is_some_and(|(pfx, op_name)| {
                                prompt_matches_port_prefix(ep, pfx)
                                    && ops_by_prompt
                                        .get(ep)
                                        .is_some_and(|ops| ops.contains(op_name))
                            });
                            let step_callers = step_op_of(&steps[idx])
                                .as_deref()
                                .map(|op| {
                                    let eff = EffectiveStepBindings {
                                        top: &top_bindings,
                                        overrides: &step_overrides[idx],
                                    };
                                    collect_port_callers(
                                        ep,
                                        op,
                                        port_name,
                                        &eff,
                                        visible_set,
                                        &mut cache,
                                        &mut preflight_cache,
                                    )
                                })
                                .unwrap_or_default();
                            if !step_callers.is_empty() {
                                ep_callers
                                    .entry(ep.to_string())
                                    .or_default()
                                    .extend(step_callers);
                                relevant.insert(ep.to_string());
                            } else if directly_enters_owner {
                                relevant.insert(ep.to_string());
                            }
                        }
                        if !relevant.is_empty() {
                            relevant.into_iter().collect()
                        } else if !ext_declared_entries.is_empty() {
                            ext_declared_entries.into_iter().collect()
                        } else if !all_inheriting.is_empty() {
                            all_inheriting.into_iter().collect()
                        } else {
                            all_entries_vec.clone()
                        }
                    }
                }
            };
            scope_entries_per_mock.push(entries);
            callers_by_mock_entry.push(ep_callers);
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

            // A prompt owning `<prefix>.<op>` that declares `port_name` in `## External ports`
            // or explicitly calls `port_name`, OR an entry in `scope_entries` matching `<prefix>`
            // that declares `port_name` in `## External ports`, marks `port_name` as a wrapped
            // external boundary (never shadowed by Guard 4a!).
            let wrapped_external =
                matching_shadow
                    .iter()
                    .any(|(_, _, ext_ports, called_ports, _)| {
                        ext_ports.contains(port_name.as_str())
                            || called_ports.contains(port_name.as_str())
                    })
                    || scope_entries.iter().any(|ep| {
                        prompt_matches_port_prefix(ep, prefix)
                            && ext_ports_by_entry
                                .get(ep)
                                .is_some_and(|s| s.contains(port_name.as_str()))
                    });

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
                let ep_declares_ext = ext_ports_by_entry
                    .get(ep)
                    .is_some_and(|set| set.contains(port_name.as_str()));
                // If `ep` does not directly call `port_name` and EVERY reachable prompt that
                // actually calls `port_name` declares it in `## External ports`, respect the
                // callee's boundary declaration instead of falsely flagging `ep` for shadowing.
                let callers_for_ep = callers_by_mock_entry[entry_idx].get(ep);
                let ep_op_calls_port = callers_for_ep.is_some_and(|callers| callers.contains(ep));
                let delegated_to_declared_callee = callers_for_ep.is_some_and(|callers| {
                    !callers.is_empty()
                        && !callers.contains(ep)
                        && callers.iter().all(|caller| {
                            ext_ports_by_prompt
                                .get(caller.as_str())
                                .is_some_and(|s| s.contains(port_name.as_str()))
                        })
                });
                let mut ep_shadow_owner: Option<&str> = None;
                if !wrapped_external && !ep_declares_ext && !matching_shadow.is_empty() {
                    let ep_part = prompt_part_dir(ep);
                    for (lp, _, _, _, _) in &matching_shadow {
                        if lp == ep {
                            ep_shadow_owner = Some(lp.as_str());
                            break;
                        }
                        let same_part = ep_part.is_some() && prompt_part_dir(lp) == ep_part;
                        if same_part && !ep_op_calls_port && !delegated_to_declared_callee {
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
        // linked (non-entry, non-native, non-wrapper) owner across ALL candidate owners.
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
                // Skip if any unreadable candidate matches `<prefix>` (cannot prove uniqueness).
                if unreadable_candidates
                    .iter()
                    .any(|lp| prompt_matches_port_prefix(lp, prefix))
                {
                    continue;
                }
                let scope_entries = &scope_entries_per_mock[entry_idx];
                // Skip if any current scope entry matching `<prefix>` declares `port_name` in
                // `## External ports`, or any matching owner of `<op>` (including entry prompts!)
                // declares or calls `port_name`.
                if scope_entries.iter().any(|ep| {
                    prompt_matches_port_prefix(ep, prefix)
                        && ext_ports_by_entry
                            .get(ep)
                            .is_some_and(|s| s.contains(port_name.as_str()))
                }) {
                    continue;
                }
                let all_matching: Vec<&OwnerRec> = shadow_owner_info
                    .iter()
                    .filter(|(lp, ops, _, _, _)| {
                        prompt_matches_port_prefix(lp, prefix) && ops.contains(op)
                    })
                    .collect();
                if all_matching
                    .iter()
                    .any(|(_, _, ext_ports, called_ports, _)| {
                        ext_ports.contains(port_name.as_str())
                            || called_ports.contains(port_name.as_str())
                    })
                {
                    continue;
                }
                if all_matching.len() != 1 {
                    continue;
                }
                let (lp, _, _, _, text) = all_matching[0];
                if !linked_set.contains(lp.as_str()) || scope_entries.iter().any(|ep| ep == lp) {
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

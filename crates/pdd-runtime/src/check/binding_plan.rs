//! Runtime binding plans (`--explain-bindings --json` -> `pdd.binding-plans.v1`) and
//! binding coverage (`--files --json` `coverage`).
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/runtime-binding-plan.mjs`.

use pdd_core::discovery::{
    plain_prose_section_calls, prompt_markdown_targets, read_prompt, DiscoveredProject, MatchedTest,
};
use pdd_core::ownership::changed_map::BINDINGS_FILE_LIMIT;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::{is_canonical_repo_path, join_posix, posix_basename, posix_dirname};
use regex::Regex;
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;
use std::sync::OnceLock;

#[derive(Debug, Clone, Serialize)]
pub struct BoundaryNote {
    pub code: String,
    pub reason: String,
    pub message: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct BindingCandidate {
    pub kind: String,
    pub name: String,
    pub cause: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct BindingPlanStep {
    pub step_id: String,
    pub closure: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BindingPlanEdge {
    pub step_id: String,
    pub prompt_path: String,
    pub resource: String,
    pub operation: String,
    pub key: String,
    pub state: String,
    pub candidates: Vec<BindingCandidate>,
    pub repair: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BindingPlanProblem {
    pub step_id: String,
    pub prompt_path: String,
    pub code: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct BindingPlan {
    pub schema_version: &'static str,
    pub test: String,
    pub story: Option<String>,
    pub boundary: Option<Vec<String>>,
    pub notes: Vec<BoundaryNote>,
    pub steps: Vec<BindingPlanStep>,
    pub edges: Vec<BindingPlanEdge>,
    pub problems: Vec<BindingPlanProblem>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BindingPlansReport {
    pub schema_version: &'static str,
    pub plans: Vec<BindingPlan>,
}

fn boundary_marker_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"[`~]{3,}[ \t]*pdd-boundary\b").expect("re"))
}

fn fence_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("re"))
}

fn html_tag_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"<(?:[!?]|/?[A-Za-z])").expect("re"))
}

fn prompt_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_./-]+\.prompt\.md$").expect("re"))
}

fn runtime_boundary_legacy_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)runtime boundary").expect("re"))
}

fn push_boundary_note(notes: &mut Vec<BoundaryNote>, reason: &str) {
    let message = if reason == "legacy-syntax" {
        "boundary not applied: use the pdd-boundary block".to_string()
    } else {
        let label = if reason == "unsupported-line-ends" {
            "unsupported line ends"
        } else {
            reason
        };
        format!("boundary not applied: {label}; full dependency closure is required")
    };
    notes.push(BoundaryNote {
        code: "boundary-not-applied".to_string(),
        reason: reason.to_string(),
        message,
    });
}

fn has_unsupported_line_ends(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    for (idx, &ch) in chars.iter().enumerate() {
        if ch == '\r' && chars.get(idx + 1).copied() != Some('\n') {
            return true;
        }
        if matches!(
            ch,
            '\u{000b}' | '\u{000c}' | '\u{001c}'
                ..='\u{001e}' | '\u{0085}' | '\u{2028}' | '\u{2029}'
        ) {
            return true;
        }
    }
    false
}

/// Extract an explicit `pdd-boundary` block from a Story's Markdown text.
pub fn runtime_boundary(
    story_text: &str,
    plain_prose: bool,
    notes: &mut Vec<BoundaryNote>,
) -> Option<Vec<String>> {
    if has_unsupported_line_ends(story_text) {
        push_boundary_note(notes, "unsupported-line-ends");
        return None;
    }
    let lines: Vec<&str> = story_text
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    let markers: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, l)| boundary_marker_re().is_match(l).then_some(i))
        .collect();
    if markers.is_empty() {
        if runtime_boundary_legacy_re().is_match(story_text) {
            push_boundary_note(notes, "legacy-syntax");
            return None;
        }
        if plain_prose {
            return None;
        }
        push_boundary_note(notes, "missing-block");
        return None;
    }
    if markers.len() != 1 {
        push_boundary_note(notes, "duplicate-blocks");
        return None;
    }
    let start = markers[0];
    let mut fence: Option<(char, usize)> = None;
    let mut uncertain = false;
    for line in &lines[..start] {
        if let Some(caps) = fence_re().captures(line) {
            let marker = &caps[1];
            let info = &caps[2];
            if let Some((f_ch, f_len)) = fence {
                if marker.starts_with(f_ch) && marker.len() >= f_len && info.trim().is_empty() {
                    fence = None;
                }
            } else if let Some(ch) = marker.chars().next() {
                fence = Some((ch, marker.len()));
            }
        } else if fence.is_none() && html_tag_re().is_match(line) {
            uncertain = true;
        }
    }
    let end = lines[start + 1..]
        .iter()
        .position(|&l| l == "```")
        .map(|rel| start + 1 + rel);
    let Some(end_idx) = end else {
        push_boundary_note(notes, "unsupported-syntax");
        return None;
    };
    if lines[start] != "```pdd-boundary"
        || fence.is_some()
        || uncertain
        || (start > 0 && !lines[start - 1].trim().is_empty())
        || (end_idx + 1 < lines.len() && !lines[end_idx + 1].trim().is_empty())
    {
        push_boundary_note(notes, "unsupported-syntax");
        return None;
    }
    let after = lines[end_idx + 1..].join("\n");
    if html_tag_re().is_match(&after) {
        push_boundary_note(notes, "unsupported-syntax");
        return None;
    }
    let paths = &lines[start + 1..end_idx];
    if paths.is_empty()
        || paths.iter().any(|p| {
            !prompt_path_re().is_match(p)
                || p.split('/')
                    .any(|part| part.is_empty() || part == "." || part == "..")
        })
    {
        push_boundary_note(notes, "invalid-path");
        return None;
    }
    if runtime_boundary_legacy_re().is_match(story_text) {
        push_boundary_note(notes, "legacy-syntax");
    }
    let unique: BTreeSet<String> = paths.iter().map(|s| (*s).to_string()).collect();
    Some(unique.into_iter().collect())
}

fn step_simulation_ordered(
    base: Option<&Value>,
    overrides: Option<&Value>,
    base_key_order: Option<&[String]>,
    override_key_order: Option<&[String]>,
) -> Vec<(String, Value)> {
    let mut out: Vec<(String, Value)> = Vec::new();
    let mut upsert = |k: String, v: Value| {
        if let Some(existing) = out.iter_mut().find(|(ek, _)| ek == &k) {
            existing.1 = v;
        } else {
            out.push((k, v));
        }
    };
    if let Some(obj) = base.and_then(Value::as_object) {
        let mut seen = HashSet::new();
        if let Some(order) = base_key_order {
            for k in order {
                if let Some((key, val)) = obj.get_key_value(k) {
                    if seen.insert(key.as_str()) {
                        upsert(key.clone(), val.clone());
                    }
                }
            }
        }
        for (k, v) in obj {
            if seen.insert(k.as_str()) {
                upsert(k.clone(), v.clone());
            }
        }
    }
    if let Some(arr) = overrides.and_then(Value::as_array) {
        for row in arr {
            if let Some(ro) = row.as_object() {
                if let Some(op) = ro.get("operation").and_then(Value::as_str) {
                    if !op.is_empty() {
                        if let Some(binding) = ro.get("binding") {
                            upsert(op.to_string(), binding.clone());
                        }
                    }
                }
            }
        }
    } else if let Some(obj) = overrides.and_then(Value::as_object) {
        let mut seen = HashSet::new();
        if let Some(order) = override_key_order {
            for k in order {
                if let Some((key, val)) = obj.get_key_value(k) {
                    if seen.insert(key.as_str()) {
                        upsert(key.clone(), val.clone());
                    }
                }
            }
        }
        for (k, v) in obj {
            if seen.insert(k.as_str()) {
                upsert(k.clone(), v.clone());
            }
        }
    }
    out
}

fn step_simulation(base: Option<&Value>, overrides: Option<&Value>) -> Vec<(String, Value)> {
    step_simulation_ordered(base, overrides, None, None)
}

fn prompt_target_of(binding: &Value) -> Option<&str> {
    let obj = binding.as_object()?;
    for key in ["target", "prompt_path"] {
        if let Some(p) = obj.get(key).and_then(Value::as_str) {
            if p.ends_with(".prompt.md") {
                return Some(p);
            }
        }
    }
    None
}

fn normalize_port_name(name: &str) -> String {
    name.replace('-', "_")
}

fn prompt_stem(path: &str) -> &str {
    let base = posix_basename(path);
    base.strip_suffix(".prompt.md").unwrap_or(base)
}

#[derive(Default)]
struct SimGraph {
    prompt_targets: Vec<String>,
    prompt_target_set: HashSet<String>,
    mocked_keys: HashSet<String>,
    normalized_mocked_keys: HashSet<String>,
    mocked_resources: HashSet<String>,
    normalized_mocked_resources: HashSet<String>,
}

fn simulation_graph(simulation: &[(String, Value)]) -> SimGraph {
    let mut g = SimGraph::default();
    for (key, binding) in simulation {
        let Some(bo) = binding.as_object() else {
            continue;
        };
        let target = prompt_target_of(binding);
        let action = bo.get("action").and_then(Value::as_str).unwrap_or("");
        if target.is_some() || matches!(action, "fake.prompt" | "http.prompt" | "port.prompt") {
            if let Some(t) = target {
                if g.prompt_target_set.insert(t.to_string()) {
                    g.prompt_targets.push(t.to_string());
                }
            }
        }
        g.mocked_keys.insert(key.clone());
        if let Some(dot) = key.rfind('.') {
            if dot > 0 {
                let res = &key[..dot];
                let op = &key[dot + 1..];
                g.normalized_mocked_keys
                    .insert(format!("{}.{}", normalize_port_name(res), op));
                g.mocked_resources.insert(res.to_string());
                g.normalized_mocked_resources
                    .insert(normalize_port_name(res));
            }
        }
    }
    g
}

fn is_mocked_port_call(call: &Map<String, Value>, sim: &SimGraph) -> bool {
    let Some(target) = call.get("target").and_then(Value::as_str) else {
        return false;
    };
    if sim.prompt_target_set.contains(target) {
        return false;
    }
    let op = call.get("operation").and_then(Value::as_str).unwrap_or("");
    let target_op = call
        .get("target_operation")
        .and_then(Value::as_str)
        .unwrap_or("");
    let stem = prompt_stem(target);
    let norm_op = normalize_port_name(op);
    let norm_stem = normalize_port_name(stem);
    if !op.is_empty() && sim.mocked_keys.contains(op) {
        return true;
    }
    if !op.is_empty()
        && !target_op.is_empty()
        && (sim.mocked_keys.contains(&format!("{op}.{target_op}"))
            || sim
                .normalized_mocked_keys
                .contains(&format!("{norm_op}.{target_op}")))
    {
        return true;
    }
    if !stem.is_empty()
        && !target_op.is_empty()
        && (sim.mocked_keys.contains(&format!("{stem}.{target_op}"))
            || sim
                .normalized_mocked_keys
                .contains(&format!("{norm_stem}.{target_op}")))
    {
        return true;
    }
    if target_op.is_empty() {
        if !op.is_empty()
            && (sim.mocked_resources.contains(op)
                || sim.normalized_mocked_resources.contains(&norm_op))
        {
            return true;
        }
        if !stem.is_empty()
            && (sim.mocked_resources.contains(stem)
                || sim.normalized_mocked_resources.contains(&norm_stem))
        {
            return true;
        }
    }
    false
}

fn selected_resources(iface: Option<&Value>, operation: &str) -> Option<HashSet<String>> {
    let iface = iface?.as_object()?;
    let entries = iface.get("entries")?.as_array()?;
    let selected: Vec<&Map<String, Value>> = entries
        .iter()
        .filter_map(Value::as_object)
        .filter(|e| e.get("operation").and_then(Value::as_str) == Some(operation))
        .collect();
    if selected.len() != 1 {
        return None;
    }
    let mut declared = HashSet::new();
    for res in iface
        .get("resources")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        let Some(rname) = res.get("name").and_then(Value::as_str) else {
            continue;
        };
        for member in res
            .get("operations")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            if let Some(mname) = member.get("name").and_then(Value::as_str) {
                declared.insert(format!("{rname}.{mname}"));
            }
        }
    }
    let mut op_names = HashSet::new();
    let mut union_ops = HashSet::new();
    for e in entries {
        let eo = e.as_object()?;
        let op = eo.get("operation").and_then(Value::as_str)?;
        if op.is_empty() || !op_names.insert(op) {
            return None;
        }
        let rops = eo.get("resource_operations")?.as_array()?;
        let mut entry_set = HashSet::new();
        for item in rops {
            let name = item.as_str()?;
            if !declared.contains(name) || !entry_set.insert(name) {
                return None;
            }
            union_ops.insert(name.to_string());
        }
    }
    if union_ops.len() != declared.len() {
        return None;
    }
    let chosen: HashSet<String> = selected[0]
        .get("resource_operations")?
        .as_array()?
        .iter()
        .filter_map(Value::as_str)
        .map(String::from)
        .collect();
    Some(chosen)
}

fn load_prompt_interfaces_and_deps(
    root: &Path,
    found: &DiscoveredProject,
    seed_prompts: &[String],
) -> (HashMap<String, Value>, Vec<String>) {
    let mut prompts: HashMap<String, Value> = HashMap::new();
    let mut dep_paths: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = seed_prompts.iter().cloned().collect();
    let mut visited: HashSet<String> = HashSet::new();

    while let Some(path) = queue.pop_front() {
        if !visited.insert(path.clone()) {
            continue;
        }
        if !found.visible_set().contains(&path) || !found.workspace().allows(&path) {
            continue;
        }
        dep_paths.insert(path.clone());
        let Ok(pr) = read_prompt(root, found.visible_set(), &path, found.workspace()) else {
            continue;
        };
        let md_deps = prompt_markdown_targets(pr.text(), &path, found.visible_set());
        for d in &md_deps {
            dep_paths.insert(d.clone());
            if !visited.contains(d) {
                queue.push_back(d.clone());
            }
        }
        let mut iface_val = if let Some(iface) = pr.interface_obj() {
            Value::Object(iface.clone())
        } else {
            let inferred_calls: Vec<Value> =
                plain_prose_section_calls(pr.text(), &path, found.visible_set())
                    .into_iter()
                    .map(|c| {
                        let mut obj = Map::new();
                        obj.insert("operation".to_string(), Value::String(c.operation));
                        obj.insert("target".to_string(), Value::String(c.target));
                        if let Some(top) = c.target_operation {
                            obj.insert("target_operation".to_string(), Value::String(top));
                        }
                        if c.from_dependencies {
                            obj.insert("from_dependencies".to_string(), Value::Bool(true));
                        }
                        Value::Object(obj)
                    })
                    .collect();
            serde_json::json!({
                "plain_prose": true,
                "entries": [],
                "resources": [],
                "calls": inferred_calls,
            })
        };
        if let Some(obj) = iface_val.as_object_mut() {
            if let Some(calls) = obj.get("calls").and_then(Value::as_array) {
                let dir = posix_dirname(&path);
                for c in calls {
                    if let Some(t) = c.get("target").and_then(Value::as_str) {
                        let resolved = if t.starts_with("prompts/") {
                            t.to_string()
                        } else {
                            join_posix(dir, t)
                        };
                        if is_canonical_repo_path(&resolved) && resolved.ends_with(".prompt.md") {
                            dep_paths.insert(resolved.clone());
                            if !visited.contains(&resolved) {
                                queue.push_back(resolved);
                            }
                        }
                    }
                }
            }
        }
        prompts.insert(path, iface_val);
    }

    (prompts, dep_paths.into_iter().collect())
}

/// Build a canonical `pdd.binding-plan.v1` plan for one Story scenario test.
pub fn build_binding_plan(
    root: &Path,
    found: &DiscoveredProject,
    test: &MatchedTest,
) -> BindingPlan {
    let doc = test.doc();
    let story_text = test
        .story_source()
        .map(String::from)
        .or_else(|| {
            test.story_path().and_then(|sp| {
                match read_regular_bytes(root, sp, DEFAULT_MAX_FILE_BYTES, false) {
                    ReadStatus::Ok(b) => String::from_utf8(b).ok(),
                    _ => None,
                }
            })
        })
        .unwrap_or_default();

    let mut seed_prompts: Vec<String> = Vec::new();
    if let Some(sp) = test.story_path() {
        for target in
            pdd_core::discovery::prompt_markdown_targets(&story_text, sp, found.visible_set())
        {
            if target.ends_with(".prompt.md") {
                seed_prompts.push(target);
            }
        }
    }
    if let Some(steps) = doc.and_then(|d| d.get("steps")).and_then(Value::as_array) {
        for s in steps {
            if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                if ep.ends_with(".prompt.md") {
                    seed_prompts.push(ep.to_string());
                }
            }
            let sim = step_simulation(
                doc.and_then(|d| d.get("simulation")),
                s.get("simulation_overrides"),
            );
            for t in simulation_graph(&sim).prompt_targets {
                seed_prompts.push(t);
            }
        }
    }
    let (prompts, dep_paths) = load_prompt_interfaces_and_deps(root, found, &seed_prompts);

    let executable: Vec<&Value> = prompts
        .values()
        .filter(|iface| iface.get("kind").and_then(Value::as_str) != Some("native-only"))
        .collect();
    let is_plain_prose = !executable.is_empty()
        && executable
            .iter()
            .all(|iface| iface.get("plain_prose").and_then(Value::as_bool) == Some(true));

    let mut notes: Vec<BoundaryNote> = Vec::new();
    let boundary = runtime_boundary(&story_text, is_plain_prose, &mut notes);
    let use_step_minimal = boundary.is_none()
        && is_plain_prose
        && !notes.iter().any(|n| n.code == "boundary-not-applied");

    let allowed = |path: &str| -> bool {
        match boundary {
            None => true,
            Some(ref b) => b.iter().any(|p| p == path),
        }
    };

    let mut entries_by_op: HashMap<String, Vec<String>> = HashMap::new();
    for (cand, iface) in &prompts {
        for entry in iface
            .get("entries")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            if let Some(op) = entry.get("operation").and_then(Value::as_str) {
                entries_by_op
                    .entry(op.to_string())
                    .or_default()
                    .push(cand.clone());
            }
        }
    }
    for list in entries_by_op.values_mut() {
        list.sort();
    }

    let mut steps_out = Vec::new();
    let mut edges_out = Vec::new();
    let mut problems_out = Vec::new();

    let raw_test_ast = match read_regular_bytes(root, test.path(), DEFAULT_MAX_FILE_BYTES, false) {
        ReadStatus::Ok(b) => std::str::from_utf8(&b)
            .ok()
            .and_then(crate::client::js_json::parse_ordered_json),
        _ => None,
    };
    let raw_sim_order: Option<Vec<String>> = raw_test_ast
        .as_ref()
        .and_then(|ast| ast.get("simulation"))
        .map(crate::client::js_json::OrderedJson::object_keys);
    let raw_steps = raw_test_ast
        .as_ref()
        .and_then(|ast| ast.get("steps"))
        .and_then(crate::client::js_json::OrderedJson::as_array);

    for (step_idx, step) in doc
        .and_then(|d| d.get("steps"))
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .enumerate()
    {
        let Some(entry_path) = step.get("entry_path").and_then(Value::as_str) else {
            continue;
        };
        let step_id = step
            .get("step_id")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let step_op = step.get("operation").and_then(Value::as_str).unwrap_or("");
        let raw_ov_order: Option<Vec<String>> = raw_steps
            .and_then(|arr| arr.get(step_idx))
            .and_then(|st| st.get("simulation_overrides"))
            .map(crate::client::js_json::OrderedJson::object_keys);
        let simulation = step_simulation_ordered(
            doc.and_then(|d| d.get("simulation")),
            step.get("simulation_overrides"),
            raw_sim_order.as_deref(),
            raw_ov_order.as_deref(),
        );
        let sim_graph = use_step_minimal.then(|| simulation_graph(&simulation));

        let mut closure: BTreeSet<String> = BTreeSet::new();
        let mut pending: Vec<String> = if let Some(ref b) = boundary {
            let mut v = vec![entry_path.to_string()];
            v.extend(b.iter().cloned());
            v
        } else if let Some(ref sg) = sim_graph {
            let mut v = vec![entry_path.to_string()];
            v.extend(sg.prompt_targets.iter().cloned());
            v
        } else {
            let mut v = vec![entry_path.to_string()];
            v.extend(dep_paths.iter().cloned());
            v
        };

        let mut idx = 0usize;
        while idx < pending.len() {
            let path = pending[idx].clone();
            idx += 1;
            if !closure.insert(path.clone()) {
                continue;
            }
            if !allowed(&path) {
                problems_out.push(BindingPlanProblem {
                    step_id: step_id.clone(),
                    prompt_path: path,
                    code: "out-of-boundary".to_string(),
                });
                continue;
            }
            let Some(iface) = prompts.get(&path) else {
                problems_out.push(BindingPlanProblem {
                    step_id: step_id.clone(),
                    prompt_path: path,
                    code: "interface-unavailable".to_string(),
                });
                continue;
            };
            for call in iface
                .get("calls")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                let Some(co) = call.as_object() else {
                    continue;
                };
                let Some(target) = co.get("target").and_then(Value::as_str) else {
                    continue;
                };
                if boundary.is_some()
                    && co.get("from_dependencies").and_then(Value::as_bool) == Some(true)
                {
                    continue;
                }
                if let Some(ref sg) = sim_graph {
                    if target != entry_path && is_mocked_port_call(co, sg) {
                        continue;
                    }
                }
                pending.push(target.to_string());
            }
        }

        let sorted_closure: Vec<String> = closure.iter().cloned().collect();
        steps_out.push(BindingPlanStep {
            step_id: step_id.clone(),
            closure: sorted_closure.clone(),
        });

        let other_entry_call = sorted_closure.iter().any(|p| {
            prompts
                .get(p)
                .and_then(|iface| iface.get("calls"))
                .and_then(Value::as_array)
                .is_some_and(|calls| {
                    calls.iter().any(|c| {
                        c.get("target").and_then(Value::as_str) == Some(entry_path)
                            && c.get("target_operation").and_then(Value::as_str) != Some(step_op)
                    })
                })
        });
        let active = if other_entry_call {
            None
        } else {
            selected_resources(prompts.get(entry_path), step_op)
        };

        for path in &sorted_closure {
            if !allowed(path) {
                continue;
            }
            let Some(iface) = prompts.get(path) else {
                continue;
            };
            for resource in iface
                .get("resources")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                let Some(res_name) = resource.get("name").and_then(Value::as_str) else {
                    continue;
                };
                let res_kind = resource.get("kind").and_then(Value::as_str).unwrap_or("");
                for operation in resource
                    .get("operations")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    let Some(op_name) = operation.get("name").and_then(Value::as_str) else {
                        continue;
                    };
                    let key = format!("{res_name}.{op_name}");
                    if path == entry_path && active.as_ref().is_some_and(|a| !a.contains(&key)) {
                        continue;
                    }
                    let mut candidates = Vec::new();
                    for (sim_name, binding) in &simulation {
                        let (sim_res, sim_op) = match sim_name.rfind('.') {
                            Some(pos) => (&sim_name[..pos], &sim_name[pos + 1..]),
                            None => ("", sim_name.as_str()),
                        };
                        let cause = if sim_res != res_name {
                            "wrong-name"
                        } else if sim_op != op_name {
                            "wrong-operation"
                        } else if !binding.is_object()
                            || (binding.get("action").and_then(Value::as_str)
                                == Some("fixture.lookup")
                                && binding
                                    .get("cases")
                                    .and_then(Value::as_array)
                                    .is_none_or(Vec::is_empty))
                        {
                            "invalid-fixture"
                        } else {
                            "selected"
                        };
                        candidates.push(BindingCandidate {
                            kind: "simulation".to_string(),
                            name: sim_name.clone(),
                            cause: cause.to_string(),
                        });
                    }
                    if let Some(prompt_cands) = entries_by_op.get(op_name) {
                        for cand in prompt_cands {
                            let cause = if !allowed(cand) {
                                "out-of-boundary"
                            } else if !closure.contains(cand) {
                                "not-in-dependency-closure"
                            } else {
                                "wrong-name"
                            };
                            candidates.push(BindingCandidate {
                                kind: "prompt".to_string(),
                                name: format!("{cand}#{op_name}"),
                                cause: cause.to_string(),
                            });
                        }
                    }

                    let is_internal = matches!(
                        res_kind,
                        "key-value" | "collection" | "blob" | "sql" | "compute"
                    );
                    let state = if candidates.iter().any(|c| c.cause == "selected") {
                        "bound"
                    } else if is_internal {
                        "internal"
                    } else {
                        "missing"
                    };
                    let rename = candidates.iter().any(|c| {
                        c.kind == "simulation"
                            && matches!(c.cause.as_str(), "wrong-name" | "wrong-operation")
                            && (c.name.starts_with(&format!("{res_name}."))
                                || c.name.ends_with(&format!(".{op_name}")))
                    });
                    let repair = if state != "missing" {
                        None
                    } else if rename {
                        Some(format!("Fix the fixture name or operation to {key}."))
                    } else {
                        Some(format!(
                            "Add a binding for {key}; if this module is context only, declare the Story pdd-boundary block."
                        ))
                    };

                    edges_out.push(BindingPlanEdge {
                        step_id: step_id.clone(),
                        prompt_path: path.clone(),
                        resource: res_name.to_string(),
                        operation: op_name.to_string(),
                        key,
                        state: state.to_string(),
                        candidates,
                        repair,
                    });
                }
            }
        }
    }

    BindingPlan {
        schema_version: "pdd.binding-plan.v1",
        test: test.path().to_string(),
        story: test.story_path().map(String::from),
        boundary,
        notes,
        steps: steps_out,
        edges: edges_out,
        problems: problems_out,
    }
}

pub fn binding_plan_lines(plan: &BindingPlan) -> Vec<String> {
    let scope = match &plan.boundary {
        Some(b) => b.join(", "),
        None => {
            if plan.notes.iter().any(|n| n.code == "boundary-not-applied") {
                "full dependency closure".to_string()
            } else {
                "step-minimal closure".to_string()
            }
        }
    };
    let mut lines = vec![format!("Bindings: {}; boundary: {scope}", plan.test)];
    for edge in &plan.edges {
        let considered = if edge.candidates.is_empty() {
            "none".to_string()
        } else {
            edge.candidates
                .iter()
                .map(|c| format!("{} {} ({})", c.kind, c.name, c.cause))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let repair_part = edge
            .repair
            .as_deref()
            .map(|r| format!("; repair: {r}"))
            .unwrap_or_default();
        lines.push(format!(
            "{}: {}: {}: {}; considered: {considered}{repair_part}",
            edge.step_id, edge.prompt_path, edge.key, edge.state
        ));
    }
    for note in &plan.notes {
        lines.push(format!("{}: {}", note.code, note.message));
    }
    for problem in &plan.problems {
        lines.push(format!(
            "{}: {}: {}; repair: correct the declared boundary or Runtime call target.",
            problem.step_id, problem.prompt_path, problem.code
        ));
    }
    lines
}

pub fn build_explain_bindings_plans(
    root: &Path,
    found: &DiscoveredProject,
    selected: &[MatchedTest],
) -> (BindingPlansReport, i32) {
    let plans: Vec<BindingPlan> = selected
        .iter()
        .map(|t| build_binding_plan(root, found, t))
        .collect();
    let has_issue = plans
        .iter()
        .any(|p| !p.problems.is_empty() || p.edges.iter().any(|e| e.state == "missing"));
    let exit_code = if has_issue { 4 } else { 0 };
    (
        BindingPlansReport {
            schema_version: "pdd.binding-plans.v1",
            plans,
        },
        exit_code,
    )
}

/// Build the `coverage` object included in `pdd test --files --json` matching `0.1.54`
/// (`runtime-bindings.mjs::bindingCoverage`).
pub fn build_binding_coverage(
    root: &Path,
    found: &DiscoveredProject,
    selected: &[MatchedTest],
) -> Value {
    let discovery_excluded = pdd_core::discovery::discover_project(root, true).ok();
    let vis_source = discovery_excluded
        .as_ref()
        .map(|d| d.discovery_visible())
        .unwrap_or_else(|| found.discovery_visible());
    let mut prompt_files: Vec<String> = vis_source
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    prompt_files.sort();

    let mut native_only_count = 0usize;
    let mut checkable_count = 0usize;
    let mut prompt_cache: HashMap<String, pdd_core::discovery::PromptRead> = HashMap::new();
    let is_truthy_schema =
        |v: &Value| !v.is_null() && *v != Value::Bool(false) && *v != Value::String(String::new());
    for p in &prompt_files {
        let Ok(pr) = read_prompt(root, found.visible_set(), p, found.workspace()) else {
            continue;
        };
        if pr.error() == Some("interface-missing") {
            if !pr.text().trim().is_empty() {
                checkable_count += 1;
            }
            prompt_cache.insert(p.clone(), pr);
            continue;
        }
        if pdd_core::discovery::prompt_refusal(&pr, "interface").is_some() {
            prompt_cache.insert(p.clone(), pr);
            continue;
        }
        let Some(iface) = pr.interface_obj() else {
            prompt_cache.insert(p.clone(), pr);
            continue;
        };
        if !pdd_core::discovery::interface_schema_problems(iface, pr.raw_interface_json())
            .is_empty()
        {
            prompt_cache.insert(p.clone(), pr);
            continue;
        }
        if pr.native_only() || iface.get("kind").and_then(Value::as_str) == Some("native-only") {
            native_only_count += 1;
        } else if iface
            .get("entries")
            .and_then(Value::as_array)
            .is_some_and(|entries| {
                !entries.is_empty()
                    && entries.iter().all(|entry| {
                        entry.as_object().is_some_and(|o| {
                            o.get("operation")
                                .and_then(Value::as_str)
                                .is_some_and(|op| !op.trim().is_empty())
                                && o.get("input_schema").is_some_and(is_truthy_schema)
                                && o.get("result_schema").is_some_and(is_truthy_schema)
                        })
                    })
            })
        {
            checkable_count += 1;
        }
        prompt_cache.insert(p.clone(), pr);
    }
    let runtime_obj = serde_json::json!({
        "checkable": checkable_count,
        "total": prompt_files.len(),
        "native_only": native_only_count,
    });

    if !found.visible_set().contains("pdd-bindings.json") {
        return serde_json::json!({
            "available": false,
            "bound": Value::Null,
            "total": Value::Null,
            "modules": [],
            "runtime": runtime_obj,
        });
    }
    let ReadStatus::Ok(bytes) =
        read_regular_bytes(root, "pdd-bindings.json", BINDINGS_FILE_LIMIT, false)
    else {
        return serde_json::json!({
            "available": false,
            "bound": Value::Null,
            "total": Value::Null,
            "modules": [],
            "runtime": runtime_obj,
        });
    };
    let Ok(val) = serde_json::from_slice::<Value>(&bytes) else {
        return serde_json::json!({
            "available": false,
            "bound": Value::Null,
            "total": Value::Null,
            "modules": [],
            "runtime": runtime_obj,
        });
    };
    let Some(inv_modules) = val.get("modules").and_then(Value::as_array) else {
        return serde_json::json!({
            "available": false,
            "bound": Value::Null,
            "total": Value::Null,
            "modules": [],
            "runtime": runtime_obj,
        });
    };

    let chosen_stories: HashSet<String> = selected
        .iter()
        .filter_map(|t| t.story_path().map(String::from))
        .collect();
    let mut reached: HashSet<String> = HashSet::new();
    let mut context: HashSet<String> = HashSet::new();
    let mut visited: HashSet<(bool, String)> = HashSet::new();
    let mut queue: VecDeque<(String, bool)> = VecDeque::new();
    for t in selected {
        if let Some(steps) = t
            .doc()
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
        {
            for s in steps {
                if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                    queue.push_back((ep.to_string(), true));
                }
            }
        }
    }
    while let Some((path, executable)) = queue.pop_front() {
        if !visited.insert((executable, path.clone())) {
            continue;
        }
        if executable {
            reached.insert(path.clone());
        } else {
            context.insert(path.clone());
        }
        let pr = if let Some(cached) = prompt_cache.get(&path) {
            Some(cached.clone())
        } else if let Ok(loaded) = read_prompt(root, found.visible_set(), &path, found.workspace())
        {
            prompt_cache.insert(path.clone(), loaded.clone());
            Some(loaded)
        } else {
            None
        };
        if let Some(pr) = pr {
            if let Some(calls) = pr
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(Value::as_array)
            {
                for call in calls {
                    if let Some(target) = call.get("target").and_then(Value::as_str) {
                        queue.push_back((target.to_string(), executable));
                    }
                }
            }
            for target in prompt_markdown_targets(pr.text(), &path, found.visible_set()) {
                queue.push_back((target, false));
            }
        }
    }

    let mut modules_out: Vec<Value> = Vec::new();
    let mut bound_count = 0usize;
    for item in inv_modules {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let Some(mod_path) = obj.get("module").and_then(Value::as_str) else {
            continue;
        };
        let bound = obj.contains_key("prompt");
        let has_stories = obj.contains_key("stories");
        let item_stories: Vec<&str> = obj
            .get("stories")
            .and_then(Value::as_array)
            .map(|a| a.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();
        let prompt_opt = obj.get("prompt").and_then(Value::as_str);
        let selected_by_stories = item_stories.iter().any(|s| chosen_stories.contains(*s));
        let selected_by_reach = bound
            && !has_stories
            && prompt_opt.is_some_and(|p| reached.contains(p) || context.contains(p));
        if !selected_by_stories && !selected_by_reach {
            continue;
        }
        if bound {
            if let Some(p) = prompt_opt {
                let pr = prompt_cache
                    .get(p)
                    .cloned()
                    .or_else(|| read_prompt(root, found.visible_set(), p, found.workspace()).ok());
                if let Some(ref pr) = pr {
                    if pr.native_only() {
                        let reason = pr
                            .interface_obj()
                            .and_then(|o| o.get("reason"))
                            .and_then(Value::as_str)
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                            .unwrap_or("native-only prompt");
                        modules_out.push(serde_json::json!({
                            "path": mod_path,
                            "state": "unbound",
                            "prompt": p,
                            "reason": reason,
                            "port_attempt": "native-only prompt",
                        }));
                        continue;
                    }
                    if !reached.contains(p)
                        && context.contains(p)
                        && (pr.error() == Some("interface-missing")
                            || (!has_stories && pr.error().is_none()))
                    {
                        modules_out.push(serde_json::json!({
                            "path": mod_path,
                            "state": "unbound",
                            "prompt": p,
                            "reason": "Context-only module contract",
                            "port_attempt": "no executable Runtime call",
                        }));
                        continue;
                    }
                }
            }
            bound_count += 1;
            modules_out.push(serde_json::json!({
                "path": mod_path,
                "state": "bound",
            }));
        } else {
            let reason = obj.get("reason").and_then(Value::as_str).unwrap_or("");
            let port_attempt = obj
                .get("port_attempt")
                .and_then(Value::as_str)
                .unwrap_or("");
            modules_out.push(serde_json::json!({
                "path": mod_path,
                "state": "unbound",
                "reason": reason,
                "port_attempt": port_attempt,
            }));
        }
    }

    serde_json::json!({
        "available": true,
        "bound": bound_count,
        "total": modules_out.len(),
        "modules": modules_out,
        "runtime": runtime_obj,
    })
}

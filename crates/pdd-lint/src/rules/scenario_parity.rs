// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Deterministic offline adapter recursion guards for scenarios:
//! - `self-bound-port-prompt` [error]
//! - `port-prompt-recursion-cycle` [error]
//!
//! Each rule supports clean suppression via scenario JSON `"lint_suppress": ["<code>"]`
//! or prompt Markdown `<!-- pdd-lint-disable <code> -->`.

use crate::rules::RawFinding;
use pdd_core::prompt_meta::scan_markdown_lines_and_fences;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap};

pub const CODE_SELF_BOUND_PORT_PROMPT: &str = "self-bound-port-prompt";
pub const CODE_PORT_PROMPT_CYCLE: &str = "port-prompt-recursion-cycle";

fn normalize_prompt_path(raw: &str) -> String {
    let trimmed = raw.trim();
    trimmed.strip_prefix("./").unwrap_or(trimmed).to_string()
}

fn scenario_suppresses(doc: &Value, code: &str) -> bool {
    for key in ["lint_suppress", "pdd_lint_suppress"] {
        if let Some(arr) = doc.get(key).and_then(Value::as_array) {
            for item in arr {
                if let Some(s) = item.as_str() {
                    if s.eq_ignore_ascii_case(code) || s.eq_ignore_ascii_case("all") {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn prompt_suppresses(prompt_text: &str, code: &str) -> bool {
    for line in prompt_text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("<!--") {
            if let Some(inner) = rest.strip_suffix("-->") {
                if let Some(codes) = inner.trim().strip_prefix("pdd-lint-disable") {
                    for tok in codes.split(|c: char| c.is_whitespace() || c == ',' || c == ':') {
                        if tok.eq_ignore_ascii_case(code) || tok.eq_ignore_ascii_case("all") {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

#[derive(Debug, Clone)]
struct PromptAdapterBinding {
    action: String,
    target_prompt: String,
    target_op: String,
}

fn parse_shorthand_first_arg(inner: &str) -> Option<String> {
    let first = inner.split(',').next()?.trim();
    if first.is_empty() {
        return None;
    }
    let unquoted = first.trim_matches('"').trim_matches('\'').trim();
    if unquoted.is_empty() {
        return None;
    }
    Some(unquoted.to_string())
}

fn parse_prompt_adapter_binding(val: &Value) -> Option<PromptAdapterBinding> {
    if let Some(raw) = val.as_str() {
        let s = raw.trim();
        let (head, inner) = if let Some((h, rest)) = s.split_once('(') {
            (h.trim(), rest.trim_end_matches(')').trim())
        } else {
            return None;
        };
        if !matches!(head, "port.prompt" | "fake.prompt" | "http.prompt") {
            return None;
        }
        let first = parse_shorthand_first_arg(inner)?;
        let (p, op) = first.split_once('#')?;
        let target_op = op.trim();
        if target_op.is_empty() {
            return None;
        }
        return Some(PromptAdapterBinding {
            action: head.to_string(),
            target_prompt: normalize_prompt_path(p),
            target_op: target_op.to_string(),
        });
    }

    let obj = val.as_object()?;
    let action = obj
        .get("action")
        .or_else(|| obj.get("kind"))
        .and_then(Value::as_str)?
        .trim();
    if !matches!(action, "port.prompt" | "fake.prompt" | "http.prompt") {
        return None;
    }
    let mut target_prompt = None;
    let mut target_op = None;
    if let Some(t) = obj.get("target").and_then(Value::as_str) {
        if let Some((p, op)) = t.split_once('#') {
            target_prompt = Some(normalize_prompt_path(p));
            let op = op.trim();
            if !op.is_empty() {
                target_op = Some(op.to_string());
            }
        } else {
            target_prompt = Some(normalize_prompt_path(t));
        }
    }
    if target_op.is_none() {
        if let Some(op) = obj
            .get("operation")
            .or_else(|| obj.get("op"))
            .and_then(Value::as_str)
        {
            let op = op.trim();
            if !op.is_empty() {
                target_op = Some(op.to_string());
            }
        }
    }
    Some(PromptAdapterBinding {
        action: action.to_string(),
        target_prompt: target_prompt?,
        target_op: target_op?,
    })
}

fn collect_step_overrides(step: &Value) -> Vec<(String, Value)> {
    let mut out = Vec::new();
    match step.get("simulation_overrides") {
        Some(Value::Object(map)) => {
            for (k, v) in map {
                out.push((k.clone(), v.clone()));
            }
        }
        Some(Value::Array(arr)) => {
            for item in arr {
                if let Some(obj) = item.as_object() {
                    if let (Some(port), Some(binding)) = (
                        obj.get("port")
                            .or_else(|| obj.get("operation"))
                            .and_then(Value::as_str),
                        obj.get("binding"),
                    ) {
                        out.push((port.to_string(), binding.clone()));
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Extract static `Calls` targets for `op` from a prompt's `## Interface` table.
fn extract_interface_calls(prompt_text: &str, target_op: &str) -> Vec<String> {
    let scan = scan_markdown_lines_and_fences(prompt_text);
    let mut in_interface = false;
    let mut header_cols: Option<(usize, usize)> = None;
    let mut out = Vec::new();

    for item in scan.prose_lines() {
        let trimmed = item.text().trim();
        if trimmed.starts_with("## ") {
            let h = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
            in_interface = h.starts_with("interface");
            header_cols = None;
            continue;
        }
        if !in_interface || !trimmed.contains('|') {
            continue;
        }
        let cells: Vec<String> = trimmed
            .trim_matches('|')
            .split('|')
            .map(|c| c.trim().to_string())
            .collect();
        if cells
            .iter()
            .all(|c| c.chars().all(|ch| matches!(ch, '-' | ':' | ' ')))
        {
            continue;
        }
        if header_cols.is_none() {
            let op_idx = cells
                .iter()
                .position(|c| c.eq_ignore_ascii_case("operation") || c.eq_ignore_ascii_case("op"));
            let calls_idx = cells.iter().position(|c| c.eq_ignore_ascii_case("calls"));
            if let (Some(o), Some(c)) = (op_idx, calls_idx) {
                header_cols = Some((o, c));
            }
            continue;
        }
        let (oi, ci) = header_cols.unwrap();
        let op_cell = cells
            .get(oi)
            .map(|s| s.trim_matches('`').trim())
            .unwrap_or("");
        if op_cell != target_op {
            continue;
        }
        if let Some(calls_cell) = cells.get(ci) {
            for tok in calls_cell.split(|c: char| c == ',' || c == ';' || c.is_whitespace()) {
                let t = tok.trim().trim_matches('`');
                if t.contains('.') && !matches!(t, "-" | "—") {
                    out.push(t.to_string());
                }
            }
        }
    }
    out
}

/// Run offline `port.prompt` self-recursion and cycle checks on a resolved scenario document.
pub fn collect_scenario_parity_findings<F>(
    doc: &Value,
    rel_path: &str,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    collect_scenario_parity_findings_with_lines(doc, rel_path, None, read_file, findings);
}

pub(crate) fn collect_scenario_parity_findings_with_lines<F>(
    doc: &Value,
    rel_path: &str,
    line_map: Option<&crate::rules::scenario_compile_lint::JsonLineMap>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let lookup_line = |section: &str, needle: Option<&str>| -> usize {
        line_map.map_or(1, |m| m.line_for_section(section, needle))
    };
    let top_entry = doc
        .get("entry_path")
        .and_then(Value::as_str)
        .or_else(|| {
            doc.get("entry_paths").and_then(|eps| {
                eps.as_str().or_else(|| {
                    eps.as_array()
                        .and_then(|a| a.first())
                        .and_then(Value::as_str)
                })
            })
        })
        .map(normalize_prompt_path);
    let top_prompt_text = top_entry.as_deref().and_then(&mut *read_file);

    let suppressed = |code: &str| -> bool {
        scenario_suppresses(doc, code)
            || top_prompt_text
                .as_deref()
                .is_some_and(|t| prompt_suppresses(t, code))
    };

    let top_sim_map: BTreeMap<String, Value> = doc
        .get("simulation")
        .and_then(Value::as_object)
        .map(|m| m.iter().map(|(k, v)| (k.clone(), v.clone())).collect())
        .unwrap_or_default();

    let steps = doc
        .get("steps")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    if !suppressed(CODE_SELF_BOUND_PORT_PROMPT) {
        for (idx, step) in steps.iter().enumerate() {
            let step_id = step
                .get("id")
                .and_then(Value::as_str)
                .map(String::from)
                .unwrap_or_else(|| format!("step[{idx}]"));
            let step_entry = step
                .get("entry_path")
                .and_then(Value::as_str)
                .map(normalize_prompt_path)
                .or_else(|| top_entry.clone());
            let step_op = step
                .get("op")
                .or_else(|| step.get("operation"))
                .and_then(Value::as_str)
                .map(|s| s.trim().to_string());
            let (Some(entry), Some(op)) = (step_entry, step_op) else {
                continue;
            };

            let mut eff_sim = top_sim_map.clone();
            for (port, val) in collect_step_overrides(step) {
                if !val.is_null() {
                    eff_sim.insert(port, val);
                }
            }
            for (port, val) in &eff_sim {
                let Some(pb) = parse_prompt_adapter_binding(val) else {
                    continue;
                };
                if pb.target_prompt == entry && pb.target_op == op {
                    let line = lookup_line(&format!("steps[{idx}]"), Some(port));
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            line,
                            11,
                            CODE_SELF_BOUND_PORT_PROMPT,
                            "scenario",
                            "error",
                            format!(
                                "(steps.{step_id}) Step directly enters `{entry}#{op}` while simulation port `{port}` binds `{}` to the same prompt operation; this risks infinite self-recursion (`max-stack-depth-exceeded`).",
                                pb.action
                            ),
                            Some(format!(
                                "Override or remove `{port}` in `steps.{step_id}.simulation_overrides`, or move direct unit steps for `{entry}#{op}` into a scenario without a self-bound `port.prompt`."
                            )),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
            }
        }
    }

    if !suppressed(CODE_PORT_PROMPT_CYCLE) {
        let adapter_targets: BTreeMap<String, (String, String)> = top_sim_map
            .iter()
            .filter_map(|(port, val)| {
                let pb = parse_prompt_adapter_binding(val)?;
                Some((port.clone(), (pb.target_prompt, pb.target_op)))
            })
            .collect();

        if !adapter_targets.is_empty() {
            let mut prompt_cache: HashMap<String, String> = HashMap::new();
            let mut adj: BTreeMap<(String, String), Vec<(String, String)>> = BTreeMap::new();
            for (tp, to) in adapter_targets.values() {
                let text = prompt_cache
                    .entry(tp.clone())
                    .or_insert_with(|| read_file(tp).unwrap_or_default());
                let calls = extract_interface_calls(text, to);
                for called_port in calls {
                    if let Some(next_node) = adapter_targets.get(&called_port) {
                        adj.entry((tp.clone(), to.clone()))
                            .or_default()
                            .push(next_node.clone());
                    }
                }
            }
            let mut state: HashMap<(String, String), u8> = HashMap::new();
            let mut reported_cycle = false;
            fn dfs_cycle(
                u: &(String, String),
                adj: &BTreeMap<(String, String), Vec<(String, String)>>,
                state: &mut HashMap<(String, String), u8>,
            ) -> Option<String> {
                state.insert(u.clone(), 1);
                if let Some(nbrs) = adj.get(u) {
                    for v in nbrs {
                        match state.get(v).copied().unwrap_or(0) {
                            1 => return Some(format!("{}#{} -> {}#{}", u.0, u.1, v.0, v.1)),
                            0 => {
                                if let Some(c) = dfs_cycle(v, adj, state) {
                                    return Some(c);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                state.insert(u.clone(), 2);
                None
            }
            for node in adj.keys() {
                if state.get(node).copied().unwrap_or(0) == 0 {
                    if let Some(edge) = dfs_cycle(node, &adj, &mut state) {
                        if !reported_cycle {
                            reported_cycle = true;
                            let line = lookup_line("simulation", None);
                            findings.push(
                                RawFinding::new(
                                    rel_path,
                                    line,
                                    11,
                                    CODE_PORT_PROMPT_CYCLE,
                                    "scenario",
                                    "error",
                                    format!(
                                        "(simulation) Adapter `port.prompt` bindings form a static call cycle ({edge})."
                                    ),
                                    Some(
                                        "Break the adapter cycle by mocking one boundary or removing the recursive `port.prompt` binding."
                                            .to_string(),
                                    ),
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

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn catches_self_bound_port_prompt() {
        let doc = json!({
            "entry_path": "prompts/relay/logins.prompt.md",
            "simulation": {
                "relay.getSnapshot": "port.prompt(prompts/relay/logins.prompt.md#getSnapshot)"
            },
            "steps": [
                { "id": "list", "op": "getSnapshot", "input": {} }
            ]
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(&doc, "tests/j4.json", &mut |_| None, &mut findings);
        assert!(findings
            .iter()
            .any(|f| f.code() == CODE_SELF_BOUND_PORT_PROMPT && f.default_severity() == "error"));
    }

    #[test]
    fn catches_port_prompt_recursion_cycle() {
        let p_a = "# A\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | `{}` | `{}` | `b.go` |\n";
        let p_b = "# B\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `go` | `{}` | `{}` | `a.run` |\n";
        let doc = json!({
            "entry_path": "prompts/a.prompt.md",
            "simulation": {
                "a.run": "port.prompt(prompts/a.prompt.md#run)",
                "b.go": "port.prompt(prompts/b.prompt.md#go)"
            },
            "steps": []
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/cycle.json",
            &mut |p| match p {
                "prompts/a.prompt.md" => Some(p_a.to_string()),
                "prompts/b.prompt.md" => Some(p_b.to_string()),
                _ => None,
            },
            &mut findings,
        );
        assert!(
            findings
                .iter()
                .any(|f| f.code() == CODE_PORT_PROMPT_CYCLE && f.default_severity() == "error"),
            "{findings:?}"
        );
    }

    #[test]
    fn lint_suppress_cleanly_silences_rule() {
        let doc = json!({
            "lint_suppress": ["self-bound-port-prompt"],
            "entry_path": "prompts/relay/logins.prompt.md",
            "simulation": {
                "relay.getSnapshot": "port.prompt(prompts/relay/logins.prompt.md#getSnapshot)"
            },
            "steps": [
                { "id": "list", "op": "getSnapshot", "input": {} }
            ]
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(&doc, "tests/j4.json", &mut |_| None, &mut findings);
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn catches_self_bound_port_prompt_with_equals_in_path() {
        let doc = json!({
            "entry_path": "prompts/a=b.prompt.md",
            "simulation": {
                "svc.run": "port.prompt(\"prompts/a=b.prompt.md#run\")"
            },
            "steps": [
                { "id": "s1", "op": "run", "input": {} }
            ]
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(&doc, "tests/eq.json", &mut |_| None, &mut findings);
        assert!(
            findings
                .iter()
                .any(|f| f.code() == CODE_SELF_BOUND_PORT_PROMPT),
            "{findings:?}"
        );
    }

    #[test]
    fn does_not_emit_removed_guessing_checks() {
        let screen_prompt = "---\nkind: screen\n---\n# Screen\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{ html: text }` |\n| `handle_event` | `{ event: object }` | `{ html: text }` |\n\n## Controls\n- `button#save`\nDisplay-only: `span#status`\n";
        let doc = json!({
            "entry_path": "prompts/ui/home.prompt.md",
            "initial_world": {
                "approval_policies": [],
                "sessions": [{"id": "s1"}],
                "devices": [{"id": "d1"}]
            },
            "simulation": {
                "policy.list_policies": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "unknownKey": 1 }, "result": {} }]
                }
            },
            "steps": [
                {
                    "id": "open",
                    "op": "render",
                    "input": {},
                    "checks": {
                        "1": [
                            ["world", "/approval_policies", "count", 0],
                            ["html_text", "span#missing", "=", "ok"]
                        ]
                    }
                },
                {
                    "id": "act",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "nope" } }
                }
            ]
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/home.json",
            &mut |p| (p == "prompts/ui/home.prompt.md").then(|| screen_prompt.to_string()),
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }
}

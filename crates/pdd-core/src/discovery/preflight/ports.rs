// Prompt: prompts/cli/test-selection.prompt.md

use super::calls::{BUILTIN_STDLIB_PORTS, DEFAULT_STATE_PORTS};
use super::{resolve_plain_markdown_call_target, PreflightCache};
use crate::discovery::{PreflightProblem, PromptRead};
use crate::workspace::WorkspacePolicy;
use pdd_infra::path::posix_basename;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

fn built_in(key: &str) -> bool {
    BUILTIN_STDLIB_PORTS.contains(&key)
        || DEFAULT_STATE_PORTS.contains(&key)
        || key.starts_with("compute.")
}

fn call_assertions(step: &Map<String, Value>, path: &str, key: &str) -> (bool, bool) {
    let Some(stem) = posix_basename(path).strip_suffix(".prompt.md") else {
        return (false, false);
    };
    let call_path = format!("/resources/{stem}-{}", key.replace('.', "-"));
    let mut requires_call = false;
    let mut forbids_call = false;
    let checks = step.get("checks").and_then(Value::as_array);
    for check in checks.into_iter().flatten() {
        if check.get("target").and_then(Value::as_str) != Some("calls")
            || check.get("path").and_then(Value::as_str) != Some(call_path.as_str())
        {
            continue;
        }
        let Some(expected) = check.get("value") else {
            continue;
        };
        match check.get("op").and_then(Value::as_str) {
            Some("equals" | "count") => {
                if let Some(count) = expected.as_u64() {
                    requires_call |= count > 0;
                    forbids_call |= count == 0;
                }
            }
            Some("not_equals") => requires_call |= expected.as_u64() == Some(0),
            Some("one_of") => {
                if let Some(choices) = expected.as_array().filter(|choices| !choices.is_empty()) {
                    requires_call |= choices
                        .iter()
                        .all(|value| value.as_u64().is_some_and(|n| n > 0));
                }
            }
            _ => {}
        }
    }
    (requires_call, forbids_call)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn missing_simulation_binding(
    root: &Path,
    visible: &HashSet<String>,
    workspace: &WorkspacePolicy,
    cache: &mut PreflightCache,
    prompt: &PromptRead,
    operation: &str,
    step: &Map<String, Value>,
    binding_keys: &HashSet<&str>,
) -> Option<PreflightProblem> {
    let path = prompt.path();
    let mut pending = vec![(path.to_owned(), operation.to_owned(), true)];
    let mut seen = HashSet::new();
    let mut missing = BTreeMap::new();

    while let Some((current, operation, reached_explicitly)) = pending.pop() {
        if !seen.insert((current.clone(), operation.clone(), reached_explicitly)) {
            continue;
        }
        let Ok(prompt) = cache.load_prompt(root, visible, &current, workspace) else {
            continue;
        };
        if prompt.native_only() {
            continue;
        }

        let ports = cache.plain_ports_for_prompt(&current, prompt.text());
        let calls = cache.plain_calls_for_prompt(&current, prompt.text());
        let mut external = BTreeSet::new();
        let mut declared_for_operation = BTreeSet::new();
        // A port inventory alone does not establish which input branch uses it.
        for port in ports.iter().filter(|port| port.contains('.')) {
            if call_assertions(step, &current, port).0 {
                external.insert(port.clone());
            }
        }
        for call in calls.into_iter().filter(|call| {
            call.valid
                && call
                    .source_operation
                    .as_ref()
                    .is_none_or(|source| source == &operation)
        }) {
            let explicitly_called =
                reached_explicitly && (call.operation_section || call.explicit_peer);
            if call.module.is_empty() {
                pending.push((current.clone(), call.operation, explicitly_called));
                continue;
            }
            if call.explicit_peer {
                if let Some(peer) = resolve_plain_markdown_call_target(
                    &call.module,
                    &current,
                    prompt.text(),
                    visible,
                    cache,
                ) {
                    pending.push((peer, call.operation, explicitly_called));
                }
                continue;
            }
            if built_in(&call.full) {
                continue;
            }
            if ports.contains(&call.full) || ports.contains(&call.module) {
                if explicitly_called {
                    declared_for_operation.insert(call.full.clone());
                }
                external.insert(call.full);
                continue;
            }
            if binding_keys.contains(call.full.as_str()) {
                continue;
            }
            if let Some(peer) = resolve_plain_markdown_call_target(
                &call.module,
                &current,
                prompt.text(),
                visible,
                cache,
            ) {
                pending.push((peer, call.operation, explicitly_called));
            }
        }
        external.retain(|port| !built_in(port));

        // A multi-port interface can list dependencies for different input branches.
        // A positive call assertion makes the branch requirement explicit.
        for port in &external {
            let (requires_call, forbids_call) = call_assertions(step, &current, port);
            let required = requires_call
                || (reached_explicitly
                    && (external.len() == 1 || declared_for_operation.contains(port))
                    && !forbids_call
                    && !step.contains_key("expected_error"));
            if required && !binding_keys.contains(port.as_str()) {
                let compact_target = if current == path {
                    port.clone()
                } else {
                    posix_basename(&current)
                        .strip_suffix(".prompt.md")
                        .map_or_else(|| port.clone(), |stem| format!("{stem}.{port}"))
                };
                if current == path {
                    missing.insert(port.clone(), compact_target);
                } else {
                    missing.entry(port.clone()).or_insert(compact_target);
                }
            }
        }
    }

    (!missing.is_empty()).then(|| {
        let ports = missing.keys().cloned().collect::<Vec<_>>().join(", ");
        let example_target = missing.values().next().expect("non-empty missing ports");
        let zero_call_hint = if missing.len() == 1 {
            format!(
                "If this step must never call {ports}, assert [\"calls\", \"{example_target}\", \"=\", 0] in the step's checks instead"
            )
        } else {
            format!(
                "If this step must never call a port, assert [\"calls\", \"<port>.<op>\", \"=\", 0] (for example [\"calls\", \"{example_target}\", \"=\", 0]) in the step's checks instead"
            )
        };
        PreflightProblem::new(
            path,
            "invalid-simulation-binding",
            "simulation",
            format!("Missing simulation binding(s) for {ports}."),
        )
        .with_hint(format!(
            "Add or rename a binding for {ports} in simulation, or supply it in this step's simulation_overrides. {zero_call_hint} (use only when the Story forbids the call; see the pdd skill reference stories.md#checks-and-transitions)."
        ))
    })
}

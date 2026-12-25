// Prompt: prompts/cli/scenario-compile.prompt.md

//! Canonical `initial_world` external `$seed` resolution with exact `ExactValue` preservation,
//! path-level provenance tracking (external `$seed`, local `seeds` macros, outermost `set`
//! overrides, root replacement), and explicit availability reporting.

use super::evaluate::{
    collect_world_check_dependencies, encode_root_key_pointer, evaluate_world_check_static,
    exact_contains_step_ref, exact_contains_unresolved_seed, pointers_overlap, StaticVerdict,
};
use super::exact_json::{is_valid_json_pointer, parse_exact_json, ExactValue};
use pdd_infra::path::is_canonical_repo_path;
use serde_json::Value;
use std::collections::{BTreeSet, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorldAvailability {
    Known,
    Unavailable,
}

#[derive(Debug, Clone, Default)]
pub struct WorldProvenance {
    /// True when `initial_world` came from an external `$seed` file wrapper.
    pub inherited_external: bool,
    /// True when `initial_world` came from a local `seeds` macro (`$use` / `$from` / `$seed` / `$ref`).
    pub inherited_local_macro: bool,
    /// True when the scenario's outermost wrapper replaced root `""` via `set: {"": {...}}`.
    pub explicit_root_replaced: bool,
    /// Top-level keys written inline in the scenario's own `initial_world`.
    pub explicit_inline_top_keys: BTreeSet<String>,
    /// RFC 6901 pointers explicitly assigned by the scenario's outermost `set` or `patch`.
    pub explicit_override_pointers: Vec<String>,
    /// External `$seed` files visited while resolving `initial_world` (repo-relative paths).
    pub seed_files: Vec<String>,
}

impl WorldProvenance {
    /// Return `(label, rfc6901_pointer)` entries explicitly authored by THIS scenario
    /// (never inherited keys from shared external `$seed` files or local `seeds` macros).
    pub fn explicit_authored_pointers(&self, resolved: &ExactValue) -> Vec<(String, String)> {
        let mut out = Vec::new();
        if !self.inherited_external && !self.inherited_local_macro && !self.explicit_root_replaced {
            for key in &self.explicit_inline_top_keys {
                out.push((key.clone(), encode_root_key_pointer(key)));
            }
            for ptr in &self.explicit_override_pointers {
                if ptr.is_empty() {
                    continue;
                }
                let label = ptr.strip_prefix('/').unwrap_or(ptr).to_string();
                out.push((label, ptr.clone()));
            }
            return out;
        }
        if self.explicit_root_replaced {
            if let Some(entries) = resolved.as_object() {
                for (key, _) in entries {
                    out.push((key.clone(), encode_root_key_pointer(key)));
                }
            }
            return out;
        }
        for ptr in &self.explicit_override_pointers {
            if ptr.is_empty() {
                continue;
            }
            let label = ptr.strip_prefix('/').unwrap_or(ptr).to_string();
            out.push((label, ptr.clone()));
        }
        out
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedWorld {
    pub exact: ExactValue,
    pub value: Value,
    pub provenance: WorldProvenance,
    pub availability: WorldAvailability,
    pub error: Option<(&'static str, String)>,
}

impl ResolvedWorld {
    pub fn unavailable(fallback: ExactValue) -> Self {
        let value = fallback.to_serde();
        Self {
            exact: fallback,
            value,
            provenance: WorldProvenance::default(),
            availability: WorldAvailability::Unavailable,
            error: None,
        }
    }

    pub fn unavailable_with_error(
        fallback: ExactValue,
        provenance: WorldProvenance,
        code: &'static str,
        detail: String,
    ) -> Self {
        let value = fallback.to_serde();
        Self {
            exact: fallback,
            value,
            provenance,
            availability: WorldAvailability::Unavailable,
            error: Some((code, detail)),
        }
    }
}

fn authored_world_uses_local_macro(
    authored_world: &ExactValue,
    local_seed_names: &HashSet<String>,
) -> bool {
    let Some(entries) = authored_world.as_object() else {
        return false;
    };
    let has = |k: &str| entries.iter().any(|(ek, _)| ek == k);
    if has("$use") || has("$from") {
        return true;
    }
    if authored_world
        .get("$seed")
        .and_then(ExactValue::as_str)
        .is_some_and(|s| local_seed_names.contains(s))
    {
        return true;
    }
    if authored_world
        .get("$ref")
        .and_then(ExactValue::as_str)
        .is_some_and(|s| {
            local_seed_names.contains(s) || s.starts_with("$seed.") || s.starts_with("step:")
        })
    {
        return true;
    }
    false
}

/// Set an RFC 6901 pointer inside an `ExactValue` with the exact same external-seed
/// container rules as `prompt-runtime`:
/// - `""` replaces root only with a JSON object.
/// - Non-root pointers require existing parent containers (objects or arrays).
/// - Object parents insert or overwrite the decoded key; array parents replace an existing
///   canonical index in bounds.
pub fn set_exact_seed_pointer(
    world: &mut ExactValue,
    pointer: &str,
    replacement: ExactValue,
) -> Option<()> {
    if !is_valid_json_pointer(pointer) {
        return None;
    }
    if pointer.is_empty() {
        if !replacement.is_object() {
            return None;
        }
        *world = replacement;
        return Some(());
    }
    let tokens: Vec<String> = pointer[1..]
        .split('/')
        .map(|part| part.replace("~1", "/").replace("~0", "~"))
        .collect();
    let (last, parents) = tokens.split_last()?;
    let mut cur = world;
    for tok in parents {
        cur = match cur {
            ExactValue::Object(entries) => {
                let pos = entries.iter().rposition(|(k, _)| k == tok)?;
                &mut entries[pos].1
            }
            ExactValue::Array(arr) => {
                let idx = parse_canonical_array_index(tok)?;
                arr.get_mut(idx)?
            }
            _ => return None,
        };
    }
    match cur {
        ExactValue::Object(entries) => {
            if let Some(pos) = entries.iter().rposition(|(k, _)| k == last) {
                entries[pos].1 = replacement;
            } else {
                entries.push((last.clone(), replacement));
            }
            Some(())
        }
        ExactValue::Array(arr) => {
            let idx = parse_canonical_array_index(last)?;
            let slot = arr.get_mut(idx)?;
            *slot = replacement;
            Some(())
        }
        _ => None,
    }
}

pub(crate) fn parse_canonical_array_index(token: &str) -> Option<usize> {
    if token.is_empty() || (token.len() > 1 && token.starts_with('0')) {
        return None;
    }
    if !token.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    token.parse::<usize>().ok()
}

fn escape_pointer_token(token: &str) -> String {
    token.replace('~', "~0").replace('/', "~1")
}

fn authored_subtree_contains_inherited_seed(
    val: &ExactValue,
    local_seed_names: &HashSet<String>,
    depth: usize,
) -> bool {
    if depth > 32 {
        return false;
    }
    if authored_world_uses_local_macro(val, local_seed_names) || val.get("$seed").is_some() {
        return true;
    }
    match val {
        ExactValue::Object(entries) => entries
            .iter()
            .any(|(_, v)| authored_subtree_contains_inherited_seed(v, local_seed_names, depth + 1)),
        ExactValue::Array(items) => items
            .iter()
            .any(|v| authored_subtree_contains_inherited_seed(v, local_seed_names, depth + 1)),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_inline_provenance_for_node(
    top_key: &str,
    node_ptr: &str,
    resolved_node: &ExactValue,
    authored_node: Option<&ExactValue>,
    local_seed_names: &HashSet<String>,
    resolved_world: &ExactValue,
    provenance: &mut WorldProvenance,
    is_top_level: bool,
    depth: usize,
) {
    let Some(av) = authored_node else {
        if is_top_level {
            provenance
                .explicit_inline_top_keys
                .insert(top_key.to_string());
        } else {
            provenance
                .explicit_override_pointers
                .push(node_ptr.to_string());
        }
        return;
    };
    let directly_inherited =
        authored_world_uses_local_macro(av, local_seed_names) || av.get("$seed").is_some();
    if directly_inherited {
        if let Some(set_entries) = av.get("set").and_then(ExactValue::as_object) {
            for (ptr, _) in set_entries {
                if ptr.is_empty() {
                    if is_top_level {
                        provenance
                            .explicit_inline_top_keys
                            .insert(top_key.to_string());
                    } else {
                        provenance
                            .explicit_override_pointers
                            .push(node_ptr.to_string());
                    }
                } else if is_valid_json_pointer(ptr) {
                    provenance
                        .explicit_override_pointers
                        .push(format!("{node_ptr}{ptr}"));
                }
            }
        }
        if let Some(patch_val) = av.get("patch") {
            collect_merge_patch_explicit_pointers(
                patch_val,
                node_ptr,
                resolved_world,
                &mut provenance.explicit_override_pointers,
            );
        }
        return;
    }
    if depth < 32 && authored_subtree_contains_inherited_seed(av, local_seed_names, depth) {
        if let Some(entries) = resolved_node.as_object() {
            for (child_k, child_v) in entries {
                let child_ptr = format!("{node_ptr}{}", encode_root_key_pointer(child_k));
                collect_inline_provenance_for_node(
                    top_key,
                    &child_ptr,
                    child_v,
                    av.get(child_k),
                    local_seed_names,
                    resolved_world,
                    provenance,
                    false,
                    depth + 1,
                );
            }
            return;
        }
        if let Some(items) = resolved_node.as_array() {
            let authored_items = av.as_array();
            for (idx, child_v) in items.iter().enumerate() {
                let child_ptr = format!("{node_ptr}/{idx}");
                let authored_item = authored_items.and_then(|arr| arr.get(idx));
                collect_inline_provenance_for_node(
                    top_key,
                    &child_ptr,
                    child_v,
                    authored_item,
                    local_seed_names,
                    resolved_world,
                    provenance,
                    false,
                    depth + 1,
                );
            }
            return;
        }
    }
    if is_top_level {
        provenance
            .explicit_inline_top_keys
            .insert(top_key.to_string());
    } else {
        provenance
            .explicit_override_pointers
            .push(node_ptr.to_string());
    }
}

/// Recursively collect explicit pointers authored by an RFC 7396 merge `patch` object.
/// Null values delete keys rather than authoring surviving data, and nested objects
/// recurse so patching one child key never taints inherited sibling keys.
fn collect_merge_patch_explicit_pointers(
    patch_val: &ExactValue,
    prefix: &str,
    resolved_root: &ExactValue,
    out: &mut Vec<String>,
) {
    let Some(entries) = patch_val.as_object() else {
        return;
    };
    for (k, v) in entries {
        if matches!(v, ExactValue::Null) {
            continue;
        }
        let child_ptr = format!("{prefix}/{}", escape_pointer_token(k));
        if let Some(sub) = v.as_object() {
            if !sub.is_empty() {
                collect_merge_patch_explicit_pointers(v, &child_ptr, resolved_root, out);
            } else if let super::exact_json::PointerLookup::Found(ExactValue::Object(res_entries)) =
                super::exact_json::resolve_json_pointer(resolved_root, &child_ptr)
            {
                // RFC 7396 §2: `{}` creates an empty object when target was absent or non-object,
                // while leaving any populated inherited object unchanged.
                if res_entries.is_empty() {
                    out.push(child_ptr);
                }
            }
            continue;
        }
        out.push(child_ptr);
    }
}

pub fn is_valid_external_seed_path(raw: &str) -> bool {
    is_canonical_repo_path(raw)
        && raw.ends_with(".json")
        && !raw.starts_with('~')
        && !raw.contains('#')
        && !raw
            .split('/')
            .next()
            .is_some_and(|segment| segment.contains(':'))
}

/// Recursively expand nested `{"$seed": "...", "set"?: {...}}` wrappers inside a resolved
/// `initial_world` tree (objects and arrays) so downstream simulation container validators and
/// static check evaluators see the actual seed JSON shapes (arrays, objects, scalars).
///
/// Any missing, invalid, malformed, or cyclic nested `$seed` wrapper is left untouched so
/// `exact_contains_unresolved_seed` keeps `WorldAvailability::Unavailable` and file-seed
/// diagnostics report the exact error.
fn resolve_nested_seeds_in_exact_value(
    val: &mut ExactValue,
    provenance: &mut WorldProvenance,
    read_seed: &mut impl FnMut(&str) -> Option<String>,
    branch_visited: &mut HashSet<String>,
    depth: usize,
    remaining_expansions: &mut usize,
) {
    if depth >= 32 || *remaining_expansions == 0 {
        return;
    }
    if val.get("$seed").is_some() {
        let valid_wrapper = val
            .as_object()
            .is_some_and(|entries| entries.iter().all(|(k, _)| k == "$seed" || k == "set"));
        if valid_wrapper {
            let mut cur = val.clone();
            let mut overrides: Vec<Vec<(String, ExactValue)>> = Vec::new();
            let mut chain_paths: Vec<String> = Vec::new();
            let mut ok = true;
            let mut hops = 0usize;
            while let Some(raw_val) = cur.get("$seed") {
                if hops >= 32 {
                    ok = false;
                    break;
                }
                let only_allowed = cur
                    .as_object()
                    .is_some_and(|entries| entries.iter().all(|(k, _)| k == "$seed" || k == "set"));
                if !only_allowed {
                    ok = false;
                    break;
                }
                let Some(raw) = raw_val.as_str() else {
                    ok = false;
                    break;
                };
                if !is_valid_external_seed_path(raw) {
                    ok = false;
                    break;
                }
                let path = raw.to_owned();
                if branch_visited.contains(&path) || chain_paths.contains(&path) {
                    ok = false;
                    break;
                }
                let Some(text) = read_seed(&path) else {
                    ok = false;
                    break;
                };
                if let Some(set_val) = cur.get("set") {
                    let Some(set_entries) = set_val.as_object() else {
                        ok = false;
                        break;
                    };
                    overrides.push(set_entries.to_vec());
                }
                let Ok(parsed) = parse_exact_json(&text) else {
                    ok = false;
                    break;
                };
                chain_paths.push(path);
                cur = parsed;
                hops += 1;
            }
            if ok && !chain_paths.is_empty() {
                for set in overrides.into_iter().rev() {
                    for (pointer, override_val) in set {
                        if set_exact_seed_pointer(&mut cur, &pointer, override_val).is_none() {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        break;
                    }
                }
            }
            if ok && !chain_paths.is_empty() {
                *remaining_expansions = remaining_expansions.saturating_sub(1);
                for path in &chain_paths {
                    if !provenance.seed_files.contains(path) {
                        provenance.seed_files.push(path.clone());
                    }
                    branch_visited.insert(path.clone());
                }
                *val = cur;
                resolve_nested_seeds_in_exact_value(
                    val,
                    provenance,
                    read_seed,
                    branch_visited,
                    depth + 1,
                    remaining_expansions,
                );
                for path in &chain_paths {
                    branch_visited.remove(path);
                }
                return;
            }
        }
    }
    match val {
        ExactValue::Object(entries) => {
            for (k, v) in entries {
                if k == "$seed" {
                    continue;
                }
                resolve_nested_seeds_in_exact_value(
                    v,
                    provenance,
                    read_seed,
                    branch_visited,
                    depth + 1,
                    remaining_expansions,
                );
            }
        }
        ExactValue::Array(items) => {
            for item in items {
                resolve_nested_seeds_in_exact_value(
                    item,
                    provenance,
                    read_seed,
                    branch_visited,
                    depth + 1,
                    remaining_expansions,
                );
            }
        }
        _ => {}
    }
}

/// Canonical alias matching `prompts/cli/scenario-compile.prompt.md`.
pub use resolve_initial_world_exact as resolve_initial_world;

/// Resolve `initial_world` (including chained external `$seed` wrappers and `set` overrides)
/// in exact arbitrary-precision JSON. Always returns a `ResolvedWorld`: on seed-resolution errors,
/// `availability` is `WorldAvailability::Unavailable`, `provenance` preserves everything observed
/// up to the failure, and `error` carries `Some((code, detail))`.
pub fn resolve_initial_world_exact(
    compiled_world: &ExactValue,
    authored_world: Option<&ExactValue>,
    authored_local_seed_names: &HashSet<String>,
    read_seed: impl FnMut(&str) -> Option<String>,
) -> ResolvedWorld {
    let mut provenance = WorldProvenance::default();
    match resolve_initial_world_inner(
        compiled_world,
        authored_world,
        authored_local_seed_names,
        &mut provenance,
        read_seed,
    ) {
        Ok(resolved) => resolved,
        Err((code, detail)) => {
            ResolvedWorld::unavailable_with_error(compiled_world.clone(), provenance, code, detail)
        }
    }
}

fn resolve_initial_world_inner(
    compiled_world: &ExactValue,
    authored_world: Option<&ExactValue>,
    authored_local_seed_names: &HashSet<String>,
    provenance: &mut WorldProvenance,
    mut read_seed: impl FnMut(&str) -> Option<String>,
) -> Result<ResolvedWorld, (&'static str, String)> {
    let mut world = compiled_world.clone();

    if let Some(aw) = authored_world {
        if authored_world_uses_local_macro(aw, authored_local_seed_names) {
            provenance.inherited_local_macro = true;
            if let Some(set_entries) = aw.get("set").and_then(ExactValue::as_object) {
                for (ptr, _) in set_entries {
                    if ptr.is_empty() {
                        provenance.explicit_root_replaced = true;
                    } else if is_valid_json_pointer(ptr) {
                        provenance.explicit_override_pointers.push(ptr.clone());
                    }
                }
            }
            // Deferred until after `world` resolution so empty RFC 7396 `{}` patches can
            // distinguish newly created empty objects from preserved inherited objects.
        }
    }

    let mut visited = HashSet::new();
    let mut overrides: Vec<Vec<(String, ExactValue)>> = Vec::new();
    let mut chain_depth = 0usize;

    while let Some(raw) = world.get("$seed") {
        provenance.inherited_external = true;
        // Hosted seed wrappers accept a file reference and pointer replacements.
        if world.as_object().is_some_and(|entries| {
            entries
                .iter()
                .any(|(key, _)| key != "$seed" && key != "set")
        }) {
            return Err((
                "invalid-document",
                "An external seed wrapper accepts only $seed and set.".into(),
            ));
        }
        let Some(raw) = raw.as_str() else {
            return Err((
                "seed-file-missing",
                "$seed must name a repository JSON file.".into(),
            ));
        };
        if !is_canonical_repo_path(raw)
            || !raw.ends_with(".json")
            || raw.starts_with('~')
            || raw.contains('#')
            || raw
                .split('/')
                .next()
                .is_some_and(|segment| segment.contains(':'))
        {
            return Err((
                "seed-file-missing",
                format!(
                    "Use a repository-root JSON path without a fragment for $seed, found \"{raw}\"."
                ),
            ));
        }
        let path = raw.to_owned();
        let Some(text) = read_seed(&path) else {
            return Err((
                "seed-file-missing",
                format!("Referenced $seed file \"{path}\" does not exist in this repository."),
            ));
        };
        if !visited.insert(path.clone()) {
            return Err((
                "invalid-document",
                format!("Seed \"{path}\" contains a reference cycle."),
            ));
        }
        provenance.seed_files.push(path.clone());
        if let Some(set) = world.get("set") {
            let Some(set_entries) = set.as_object() else {
                return Err((
                    "invalid-document",
                    format!("Seed set overrides for \"{path}\" must be a JSON object."),
                ));
            };
            if chain_depth == 0 && !provenance.inherited_local_macro {
                // Only the scenario's own outermost wrapper `set` overrides are scenario-authored
                // (never `set` overrides expanded from a local `seeds` macro).
                for (ptr, _) in set_entries {
                    if ptr.is_empty() {
                        provenance.explicit_root_replaced = true;
                    } else {
                        provenance.explicit_override_pointers.push(ptr.clone());
                    }
                }
            }
            overrides.push(set_entries.to_vec());
        }
        world = parse_exact_json(&text).map_err(|err| {
            (
                "invalid-document",
                format!("Seed file \"{path}\" contains invalid JSON: {err}."),
            )
        })?;
        if !world.is_object() {
            return Err((
                "invalid-document",
                format!("Seed file \"{path}\" must contain a JSON object."),
            ));
        }
        chain_depth += 1;
    }

    for set in overrides.into_iter().rev() {
        for (pointer, value) in set {
            if set_exact_seed_pointer(&mut world, &pointer, value).is_none() {
                return Err((
                    "invalid-pointer",
                    format!("Invalid seed override pointer \"{pointer}\"."),
                ));
            }
        }
    }

    if provenance.inherited_local_macro {
        if let Some(patch_val) = authored_world.and_then(|aw| aw.get("patch")) {
            collect_merge_patch_explicit_pointers(
                patch_val,
                "",
                &world,
                &mut provenance.explicit_override_pointers,
            );
        }
    }

    if !provenance.inherited_external && !provenance.inherited_local_macro {
        if let Some(entries) = world.as_object() {
            for (k, v) in entries {
                let authored_child = authored_world.and_then(|aw| aw.get(k));
                let key_ptr = encode_root_key_pointer(k);
                collect_inline_provenance_for_node(
                    k,
                    &key_ptr,
                    v,
                    authored_child,
                    authored_local_seed_names,
                    &world,
                    provenance,
                    true,
                    0,
                );
            }
        }
    }

    let mut nested_visited = visited;
    let mut remaining_expansions = 256usize;
    resolve_nested_seeds_in_exact_value(
        &mut world,
        provenance,
        &mut read_seed,
        &mut nested_visited,
        0,
        &mut remaining_expansions,
    );

    let availability = if exact_contains_step_ref(&world) || exact_contains_unresolved_seed(&world)
    {
        WorldAvailability::Unavailable
    } else {
        WorldAvailability::Known
    };
    let value = world.to_serde();

    Ok(ResolvedWorld {
        exact: world,
        value,
        provenance: std::mem::take(provenance),
        availability,
        error: None,
    })
}

/// Evaluate a compiled `target == "world"` check statically against a `ResolvedWorld`
/// while enforcing world availability (`Known` vs `Unavailable`) and prior/current
/// step write coverage (`pointers_overlap`). Returns `Unknown` whenever world state
/// is unavailable or any referenced world pointer overlaps a write.
pub fn evaluate_world_check_static_against_world(
    check: &ExactValue,
    resolved_world: &ResolvedWorld,
    covered_writes: &[String],
    step_input: Option<&ExactValue>,
) -> StaticVerdict {
    if resolved_world.availability != WorldAvailability::Known {
        return StaticVerdict::Unknown;
    }
    let Some(deps) = collect_world_check_dependencies(check, step_input) else {
        return StaticVerdict::Unknown;
    };
    if deps.reads_clock || deps.has_unknown_ref {
        return StaticVerdict::Unknown;
    }
    let covered = deps.world_pointers.iter().any(|read_ptr| {
        covered_writes
            .iter()
            .any(|write_ptr| pointers_overlap(write_ptr, read_ptr))
    });
    if covered {
        return StaticVerdict::Unknown;
    }
    evaluate_world_check_static(check, &resolved_world.exact, step_input)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn external_chained_seed_keeps_only_outermost_set_as_explicit() {
        let compiled = parse_exact_json(
            r#"{"$seed": "contracts/child.json", "set": {"/accounts/0/status": "disabled"}}"#,
        )
        .unwrap();
        let res = resolve_initial_world_exact(&compiled, Some(&compiled), &HashSet::new(), |p| {
            match p {
                "contracts/child.json" => Some(
                    r#"{"$seed": "contracts/base.json", "set": {"/sessions/0/id": "override"}}"#
                        .to_string(),
                ),
                "contracts/base.json" => Some(
                    r#"{"accounts": [{"status": "active"}], "sessions": [{"id": "s1"}], "devices": [{"id": "d1"}]}"#
                        .to_string(),
                ),
                _ => None,
            }
        });
        assert_eq!(res.availability, WorldAvailability::Known);
        assert!(res.provenance.inherited_external);
        assert_eq!(
            res.provenance.explicit_override_pointers,
            vec!["/accounts/0/status".to_string()]
        );
        assert_eq!(
            res.provenance.explicit_authored_pointers(&res.exact),
            vec![(
                "accounts/0/status".to_string(),
                "/accounts/0/status".to_string()
            )]
        );
        assert_eq!(res.value["accounts"][0]["status"], "disabled");
        assert_eq!(res.value["sessions"][0]["id"], "override");
    }

    #[test]
    fn root_replacement_marks_all_keys_explicit_and_local_macro_hides_inherited() {
        let compiled =
            parse_exact_json(r#"{"$seed": "contracts/base.json", "set": {"": {"own": [1]}}}"#)
                .unwrap();
        let res = resolve_initial_world_exact(&compiled, Some(&compiled), &HashSet::new(), |p| {
            (p == "contracts/base.json").then(|| r#"{"shared": [1]}"#.to_string())
        });
        assert!(res.provenance.explicit_root_replaced);
        assert_eq!(
            res.provenance.explicit_authored_pointers(&res.exact),
            vec![("own".to_string(), "/own".to_string())]
        );

        let expanded = parse_exact_json(r#"{"shared": [1], "extra": [2]}"#).unwrap();
        let authored = parse_exact_json(r#"{"$use": "base"}"#).unwrap();
        let local_seeds: HashSet<String> = ["base".to_string()].into();
        let local = resolve_initial_world_exact(&expanded, Some(&authored), &local_seeds, |_| None);
        assert!(local.provenance.inherited_local_macro);
        assert!(local
            .provenance
            .explicit_authored_pointers(&local.exact)
            .is_empty());
    }

    #[test]
    fn preserves_arbitrary_precision_ints_and_whole_floats_in_seed() {
        let compiled = parse_exact_json(r#"{"$seed": "contracts/nums.json"}"#).unwrap();
        let res = resolve_initial_world_exact(&compiled, Some(&compiled), &HashSet::new(), |p| {
            (p == "contracts/nums.json")
                .then(|| r#"{"big": 18446744073709551616, "whole": 5.0}"#.to_string())
        });
        assert_eq!(
            res.exact
                .get("big")
                .and_then(ExactValue::as_exact_bigint)
                .map(|b| b.to_decimal_string()),
            Some("18446744073709551616".to_string())
        );
    }

    #[test]
    fn nested_macro_overrides_and_empty_merge_patch_preserve_explicit_provenance() {
        let local_names: HashSet<String> = ["base".to_string()].into();
        let compiled_nested =
            parse_exact_json(r#"{"settings":{"inherited":1,"orphan":2}}"#).unwrap();
        let authored_nested =
            parse_exact_json(r#"{"settings":{"$use":"base","set":{"/orphan":2}}}"#).unwrap();
        let res_nested = resolve_initial_world_exact(
            &compiled_nested,
            Some(&authored_nested),
            &local_names,
            |_| None,
        );
        let ptrs_nested: Vec<String> = res_nested
            .provenance
            .explicit_authored_pointers(&res_nested.exact)
            .into_iter()
            .map(|(_, p)| p)
            .collect();
        assert_eq!(ptrs_nested, vec!["/settings/orphan"]);

        let compiled_patch = parse_exact_json(r#"{"unused":{},"kept":{"a":1}}"#).unwrap();
        let authored_patch =
            parse_exact_json(r#"{"$use":"base","patch":{"unused":{},"kept":{}}}"#).unwrap();
        let res_patch = resolve_initial_world_exact(
            &compiled_patch,
            Some(&authored_patch),
            &local_names,
            |_| None,
        );
        let ptrs_patch: Vec<String> = res_patch
            .provenance
            .explicit_authored_pointers(&res_patch.exact)
            .into_iter()
            .map(|(_, p)| p)
            .collect();
        assert_eq!(ptrs_patch, vec!["/unused"]);
    }

    #[test]
    fn nested_unresolved_seed_marks_world_unavailable() {
        let compiled =
            parse_exact_json(r#"{"accounts":{"$seed":"contracts/missing.json"}}"#).unwrap();
        let res = resolve_initial_world(&compiled, Some(&compiled), &HashSet::new(), |_| None);
        assert_eq!(res.availability, WorldAvailability::Unavailable);
    }

    #[test]
    fn local_macro_wrapping_external_seed_does_not_leak_macro_set_as_explicit() {
        let authored = parse_exact_json(r#"{"$use":"base"}"#).unwrap();
        let compiled =
            parse_exact_json(r#"{"$seed":"contracts/base.json","set":{"/sessions":[1]}}"#).unwrap();
        let local_seeds: HashSet<String> = ["base".to_string()].into();
        let res = resolve_initial_world(&compiled, Some(&authored), &local_seeds, |p| {
            if p == "contracts/base.json" {
                Some(r#"{"sessions":[],"accounts":[1]}"#.to_string())
            } else {
                None
            }
        });
        assert!(res.provenance.inherited_local_macro);
        assert!(res.provenance.inherited_external);
        assert_eq!(res.provenance.seed_files, vec!["contracts/base.json"]);
        assert!(
            res.provenance
                .explicit_authored_pointers(&res.exact)
                .is_empty(),
            "macro-inherited set override must NOT be marked explicitly authored"
        );
    }

    #[test]
    fn merge_patch_null_deletion_and_nested_sibling_provenance() {
        let authored =
            parse_exact_json(r#"{"$use":"base","patch":{"settings":{"a":null,"c":3}}}"#).unwrap();
        let compiled = parse_exact_json(r#"{"settings":{"b":2,"c":3}}"#).unwrap();
        let local_seeds: HashSet<String> = ["base".to_string()].into();
        let res = resolve_initial_world(&compiled, Some(&authored), &local_seeds, |_| None);
        assert!(res.error.is_none());
        let ptrs: Vec<String> = res
            .provenance
            .explicit_authored_pointers(&res.exact)
            .into_iter()
            .map(|(_, p)| p)
            .collect();
        assert_eq!(ptrs, vec!["/settings/c".to_string()]);

        let empty_patch_authored =
            parse_exact_json(r#"{"$use":"base","patch":{"settings":{}}}"#).unwrap();
        let res_empty =
            resolve_initial_world(&compiled, Some(&empty_patch_authored), &local_seeds, |_| {
                None
            });
        assert!(res_empty.error.is_none());
        assert!(
            res_empty
                .provenance
                .explicit_authored_pointers(&res_empty.exact)
                .is_empty(),
            "empty merge-patch object must not mark inherited settings as authored"
        );

        // Readable nested `$seed` expands to actual JSON shape while keeping sibling provenance intact.
        let nested_ok =
            parse_exact_json(r#"{"events":{"$seed":"contracts/events.json"},"own_key":[1]}"#)
                .unwrap();
        let resolved_nested =
            resolve_initial_world_exact(&nested_ok, Some(&nested_ok), &HashSet::new(), |p| {
                (p == "contracts/events.json").then(|| r#"{}"#.to_string())
            });
        assert_eq!(resolved_nested.availability, WorldAvailability::Known);
        assert!(resolved_nested.error.is_none());
        assert_eq!(resolved_nested.value["events"], serde_json::json!({}));
        assert_eq!(
            resolved_nested.provenance.seed_files,
            vec!["contracts/events.json".to_string()]
        );
        assert_eq!(
            resolved_nested
                .provenance
                .explicit_authored_pointers(&resolved_nested.exact),
            vec![("own_key".to_string(), "/own_key".to_string())]
        );

        // Missing top-level `$seed` returns `ResolvedWorld` with `WorldAvailability::Unavailable`,
        // `error: Some(("seed-file-missing", ...))`, and `provenance.inherited_external == true`.
        let missing = parse_exact_json(r#"{"$seed":"contracts/missing.json"}"#).unwrap();
        let missing_res =
            resolve_initial_world_exact(&missing, Some(&missing), &HashSet::new(), |_| None);
        assert_eq!(missing_res.availability, WorldAvailability::Unavailable);
        assert!(missing_res.provenance.inherited_external);
        assert_eq!(
            missing_res.error.as_ref().map(|(c, _)| *c),
            Some("seed-file-missing")
        );
    }
}

// Prompt: prompts/cli/scenario-hygiene.prompt.md

pub use crate::rules::negative_probes::{
    check_negative_probe_retention, DROPPED_NEGATIVE_PROBES_CODE,
};
use crate::rules::scenario_parity::{
    collect_scenario_parity_findings, CompiledScenarioParityInput,
};
use crate::rules::scope::is_fixture_dir;
use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::discovery::story_plan::PlannedFile;
use pdd_core::scenario::exact_json::{is_valid_json_pointer, parse_exact_json, ExactValue};
use pdd_core::scenario::simulation::validate_scenario_simulation_with_context;
use pdd_core::scenario::world_seed::{
    is_valid_external_seed_path, resolve_initial_world_exact, set_exact_seed_pointer, ResolvedWorld,
};
use pdd_core::scenario::{
    validate_html_selector, validate_scenario_integer_relations, V1_SCENARIO_SCHEMA,
};
use pdd_infra::path::{
    is_canonical_repo_path, is_secret_path, join_posix, normalize_posix_path, posix_dirname,
};
use serde_json::Value;
use std::collections::{BTreeSet, HashSet, VecDeque};

fn push_entry_seed(seeds: &mut Vec<String>, raw: &str) {
    let trimmed = raw.trim();
    let norm = trimmed.strip_prefix("./").unwrap_or(trimmed);
    if norm.ends_with(".prompt.md") {
        seeds.push(norm.to_string());
    }
}

fn push_adapter_target_seed(seeds: &mut Vec<String>, raw: &str) {
    if raw.ends_with(".prompt.md") && !raw.starts_with("./") {
        seeds.push(raw.to_string());
    }
}

fn collect_scenario_seed_prompts(doc: &Value) -> Vec<String> {
    let mut seeds = Vec::new();
    if let Some(ep) = doc.get("entry_path").and_then(Value::as_str) {
        push_entry_seed(&mut seeds, ep);
    }
    if let Some(eps) = doc.get("entry_paths") {
        if let Some(s) = eps.as_str() {
            push_entry_seed(&mut seeds, s);
        } else if let Some(arr) = eps.as_array() {
            for item in arr {
                if let Some(s) = item.as_str() {
                    push_entry_seed(&mut seeds, s);
                }
            }
        }
    }
    if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
        for step in steps {
            if let Some(ep) = step.get("entry_path").and_then(Value::as_str) {
                push_entry_seed(&mut seeds, ep);
            }
            if let Some(ovs) = step.get("simulation_overrides").and_then(Value::as_array) {
                for ov in ovs {
                    if let Some(target) = ov
                        .get("binding")
                        .and_then(|b| b.get("target"))
                        .and_then(Value::as_str)
                    {
                        push_adapter_target_seed(&mut seeds, target);
                    }
                }
            }
        }
    }
    if let Some(sim) = doc.get("simulation").and_then(Value::as_object) {
        for binding in sim.values() {
            if let Some(target) = binding.get("target").and_then(Value::as_str) {
                push_adapter_target_seed(&mut seeds, target);
            }
        }
    }
    seeds
}

fn collect_declared_dependencies<F>(
    doc: &Value,
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> BTreeSet<String>
where
    F: FnMut(&str) -> Option<String>,
{
    let mut declared = BTreeSet::new();
    let mut visited_prompts = HashSet::new();
    let mut queue = VecDeque::new();
    for seed in collect_scenario_seed_prompts(doc) {
        if visible_set.contains(&seed) && visited_prompts.insert(seed.clone()) {
            queue.push_back(seed);
        }
    }
    while let Some(prompt_path) = queue.pop_front() {
        let Some(text) = read_file(&prompt_path) else {
            continue;
        };
        for dep in markdown_context_paths(&text, &prompt_path, visible_set) {
            declared.insert(dep.clone());
            if dep.ends_with(".prompt.md") && visited_prompts.insert(dep.clone()) {
                queue.push_back(dep);
            }
        }
    }
    declared
}

#[allow(clippy::too_many_arguments)]
fn push_simulation_findings<F>(
    doc: &Value,
    compiled_exact: &ExactValue,
    authored_exact: Option<&ExactValue>,
    lint_suppress: &[String],
    explicit_rule_overrides: &HashSet<String>,
    unbacked_seed_enabled: bool,
    rel_path: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let authored_local_seed_names: HashSet<String> = authored_exact
        .and_then(|a| a.get("seeds"))
        .and_then(ExactValue::as_object)
        .map(|entries| entries.iter().map(|(k, _)| k.clone()).collect())
        .unwrap_or_default();
    let empty_obj = ExactValue::Object(Vec::new());
    let compiled_world = compiled_exact.get("initial_world").unwrap_or(&empty_obj);
    let authored_world = authored_exact.and_then(|a| a.get("initial_world"));

    let resolved_doc;
    let mut initial_world_seed_ok = true;
    let mut resolved_world = resolve_initial_world_exact(
        compiled_world,
        authored_world,
        &authored_local_seed_names,
        |raw| {
            if is_secret_path(raw)
                || (!visible_set.is_empty() && !is_fixture_dir(raw) && !visible_set.contains(raw))
            {
                return None;
            }
            read_file(raw)
        },
    );
    let doc_for_sim = if let Some((code, detail)) = &resolved_world.error {
        initial_world_seed_ok = false;
        findings.push(
            RawFinding::new(
                rel_path,
                1,
                10,
                *code,
                "scenario",
                crate::rules::registry::rule_default_severity(code),
                format!("(initial_world.$seed) {detail}"),
                Some("Provide a readable seed object and valid set overrides.".into()),
            )
            .with_rerun("pdd lint"),
        );
        doc
    } else if compiled_world.get("$seed").is_some()
        || !resolved_world.provenance.seed_files.is_empty()
    {
        let mut cloned = doc.clone();
        cloned["initial_world"] = resolved_world.value.clone();
        resolved_doc = cloned;
        &resolved_doc
    } else {
        doc
    };

    if push_file_seed_findings(
        doc,
        rel_path,
        initial_world_seed_ok,
        visible_set,
        read_file,
        findings,
    ) {
        resolved_world = ResolvedWorld::unavailable(compiled_world.clone());
    }

    let declared_deps = if visible_set.is_empty() {
        None
    } else {
        Some(collect_declared_dependencies(
            doc_for_sim,
            visible_set,
            read_file,
        ))
    };
    let sim_refusals = validate_scenario_simulation_with_context(
        doc_for_sim,
        |p| {
            if visible_set.is_empty() || visible_set.contains(p) {
                read_file(p)
            } else {
                None
            }
        },
        extract_prose_operations,
        declared_deps.as_ref(),
    );
    let simulation_valid = sim_refusals.is_empty();
    for r in sim_refusals {
        let loc = if r.section().is_empty() {
            String::new()
        } else {
            format!("({}) ", r.section())
        };
        let fix = (!r.hint().is_empty()).then(|| r.hint().to_string());
        findings.push(
            RawFinding::new(
                rel_path,
                1,
                10,
                r.code(),
                "scenario",
                crate::rules::registry::rule_default_severity(r.code()),
                format!("{loc}{}", r.message()),
                fix,
            )
            .with_rerun("pdd lint"),
        );
    }

    let parity_input = CompiledScenarioParityInput {
        rel_path,
        compiled_exact,
        compiled_value: doc_for_sim,
        resolved_world: &resolved_world,
        lint_suppress,
        explicit_rule_overrides,
        unbacked_seed_enabled,
        simulation_valid,
        has_dollar_simulation: doc_for_sim.get("$simulation").is_some(),
        visible_set,
        declared_deps: declared_deps.as_ref(),
    };
    collect_scenario_parity_findings(&parity_input, read_file, findings);
}

fn read_seed_repo_file<F>(
    scenario_path: &str,
    raw_seed: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> Option<(String, String)>
where
    F: FnMut(&str) -> Option<String>,
{
    let trimmed = raw_seed.trim();
    if trimmed.is_empty() || trimmed.starts_with('/') || trimmed.contains('\\') {
        return None;
    }
    let mut candidates: Vec<String> = Vec::new();
    let repo_norm = normalize_posix_path(trimmed);
    if is_canonical_repo_path(&repo_norm) {
        candidates.push(repo_norm);
    }
    let rel_norm = join_posix(posix_dirname(scenario_path), trimmed);
    if is_canonical_repo_path(&rel_norm) && !candidates.contains(&rel_norm) {
        candidates.push(rel_norm);
    }
    for path in candidates {
        if is_secret_path(&path)
            || (!visible_set.is_empty() && !is_fixture_dir(&path) && !visible_set.contains(&path))
        {
            continue;
        }
        if let Some(text) = read_file(&path) {
            return Some((path, text));
        }
    }
    None
}

struct FileSeedRef {
    section: String,
    raw_path: Option<String>,
    set_val: Option<Value>,
    has_extra_keys: bool,
}

fn read_repo_root_seed<F>(
    raw_seed: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> Option<(String, String)>
where
    F: FnMut(&str) -> Option<String>,
{
    if !is_valid_external_seed_path(raw_seed) {
        return None;
    }
    if is_secret_path(raw_seed)
        || (!visible_set.is_empty() && !is_fixture_dir(raw_seed) && !visible_set.contains(raw_seed))
    {
        return None;
    }
    read_file(raw_seed).map(|text| (raw_seed.to_string(), text))
}

/// Unwind any chained `$seed` wrappers starting from `seed_exact` (applying inner `set`
/// overrides in reverse order) so outer `set` pointers can be validated against the real
/// target payload. Returns `None` if an inner hop is missing, malformed, cyclic, or fails
/// an inner `set` (the BFS queue reports those inner errors directly).
fn resolve_seed_chain_for_set_check<F>(
    seed_exact: &ExactValue,
    seed_path: &str,
    rel_path: &str,
    is_world_seed: bool,
    ancestors: &[String],
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> Option<ExactValue>
where
    F: FnMut(&str) -> Option<String>,
{
    let mut cur = seed_exact.clone();
    let mut cur_base = seed_path.to_string();
    let mut chain_visited: HashSet<String> = ancestors.iter().cloned().collect();
    chain_visited.insert(seed_path.to_string());
    let mut inner_sets: Vec<Vec<(String, ExactValue)>> = Vec::new();
    let mut hops = 0usize;

    while let Some(raw_val) = cur.get("$seed") {
        if hops >= 32 {
            return None;
        }
        let only_allowed = cur
            .as_object()
            .is_some_and(|entries| entries.iter().all(|(k, _)| k == "$seed" || k == "set"));
        if !only_allowed {
            return None;
        }
        let raw = raw_val.as_str()?;
        let (next_path, next_text) = if is_world_seed {
            read_repo_root_seed(raw, visible_set, read_file)?
        } else {
            read_seed_repo_file(&cur_base, raw, visible_set, read_file).or_else(|| {
                if cur_base != rel_path {
                    read_seed_repo_file(rel_path, raw, visible_set, read_file)
                } else {
                    None
                }
            })?
        };
        if !chain_visited.insert(next_path.clone()) {
            return None;
        }
        if let Some(set_val) = cur.get("set") {
            let set_entries = set_val.as_object()?;
            inner_sets.push(set_entries.to_vec());
        }
        cur = parse_exact_json(&next_text).ok()?;
        cur_base = next_path;
        hops += 1;
    }

    for set_entries in inner_sets.into_iter().rev() {
        for (ptr, val) in set_entries {
            set_exact_seed_pointer(&mut cur, &ptr, val)?;
        }
    }
    Some(cur)
}

fn collect_file_seed_refs(val: &Value, section: &str, out: &mut Vec<FileSeedRef>) {
    match val {
        Value::Object(map) => {
            if let Some(seed_val) = map.get("$seed") {
                let seed_section = if section.is_empty() {
                    "$seed".to_string()
                } else {
                    format!("{section}.$seed")
                };
                out.push(FileSeedRef {
                    section: seed_section,
                    raw_path: seed_val.as_str().map(String::from),
                    set_val: map.get("set").cloned(),
                    has_extra_keys: map.keys().any(|k| k != "$seed" && k != "set"),
                });
            }
            for (k, v) in map {
                if k == "$seed" {
                    continue;
                }
                let child_sec = if section.is_empty() {
                    k.clone()
                } else {
                    format!("{section}.{k}")
                };
                collect_file_seed_refs(v, &child_sec, out);
            }
        }
        Value::Array(arr) => {
            for (idx, item) in arr.iter().enumerate() {
                let child_sec = format!("{section}[{idx}]");
                collect_file_seed_refs(item, &child_sec, out);
            }
        }
        _ => {}
    }
}

/// Recursively validate all `$seed` file references across top-level fields (`$seed`, `seeds`,
/// `initial_world`, `patch`, `set`), step fields (`input`, `patch`, `set`), and nested `$seed`
/// references inside external seed JSON files — verifying path legality, file existence, valid
/// JSON syntax, cycle freedom, wrapper shape, and `set` override pointers.
/// Returns `true` if transitive seed traversal hit the 256-file safety bound (emitting a
/// diagnostic and signalling callers to treat world as unavailable).
fn push_file_seed_findings<F>(
    doc: &Value,
    rel_path: &str,
    initial_world_seed_ok: bool,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) -> bool
where
    F: FnMut(&str) -> Option<String>,
{
    const MAX_VISITED_SEED_FILES: usize = 256;
    let mut refs = Vec::new();
    if let Some(obj) = doc.as_object() {
        if let Some(top_seed) = obj.get("$seed") {
            refs.push(FileSeedRef {
                section: "$seed".to_string(),
                raw_path: top_seed.as_str().map(String::from),
                set_val: obj.get("set").cloned(),
                has_extra_keys: false,
            });
        }
        for top_key in ["seeds", "initial_world", "patch", "set"] {
            if let Some(v) = obj.get(top_key) {
                collect_file_seed_refs(v, top_key, &mut refs);
            }
        }
        if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
            for (idx, step) in steps.iter().enumerate() {
                for field in ["input", "patch", "set"] {
                    if let Some(v) = step.get(field) {
                        collect_file_seed_refs(v, &format!("steps[{idx}].{field}"), &mut refs);
                    }
                }
            }
        }
    }
    let mut seen: HashSet<(String, String, String)> = HashSet::new();
    let mut visited_seed_files: HashSet<String> = HashSet::new();
    let mut truncated = false;
    let mut queue: VecDeque<(String, FileSeedRef, Vec<String>)> = refs
        .into_iter()
        .map(|seed_ref| (rel_path.to_string(), seed_ref, Vec::new()))
        .collect();
    while let Some((base_file, seed_ref, ancestors)) = queue.pop_front() {
        let section = seed_ref.section;
        let is_top_initial_world_seed = section == "initial_world.$seed";
        let is_world_seed = is_top_initial_world_seed || section.starts_with("initial_world.");
        if is_top_initial_world_seed && !initial_world_seed_ok {
            // `resolve_initial_world_exact` already reported the failure on `initial_world.$seed`.
            continue;
        }
        if !is_top_initial_world_seed
            && is_world_seed
            && seed_ref.has_extra_keys
            && seen.insert((
                "invalid-document".to_string(),
                section.clone(),
                "extra-keys".to_string(),
            ))
        {
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    "invalid-document",
                    "scenario",
                    crate::rules::registry::rule_default_severity("invalid-document"),
                    format!("({section}) An external seed wrapper accepts only $seed and set."),
                    Some(
                        "Remove extra keys from the $seed wrapper object or use set overrides."
                            .into(),
                    ),
                )
                .with_rerun("pdd lint"),
            );
        }
        let Some(raw_seed) = seed_ref.raw_path else {
            if is_top_initial_world_seed {
                continue;
            }
            if seen.insert((
                "seed-file-missing".to_string(),
                section.clone(),
                "non-string".to_string(),
            )) {
                findings.push(
                    RawFinding::new(
                        rel_path,
                        1,
                        10,
                        "seed-file-missing",
                        "scenario",
                        crate::rules::registry::rule_default_severity("seed-file-missing"),
                        format!("({section}) $seed must be a repository file path string."),
                        Some(format!(
                            "Set {section} in {rel_path} to a repository-relative seed JSON file path (for example \"contracts/seed-world.json\")."
                        )),
                    )
                    .with_rerun("pdd lint"),
                );
            }
            continue;
        };
        if is_world_seed && !is_top_initial_world_seed && !is_valid_external_seed_path(&raw_seed) {
            if seen.insert((
                "seed-file-missing".to_string(),
                section.clone(),
                raw_seed.clone(),
            )) {
                findings.push(
                    RawFinding::new(
                        rel_path,
                        1,
                        10,
                        "seed-file-missing",
                        "scenario",
                        crate::rules::registry::rule_default_severity("seed-file-missing"),
                        format!(
                            "({section}) Use a repository-root JSON path without a fragment for $seed, found \"{raw_seed}\"."
                        ),
                        Some(format!(
                            "Set {section} in {base_file} to a canonical repository-root JSON path (for example \"contracts/seed-world.json\")."
                        )),
                    )
                    .with_rerun("pdd lint"),
                );
            }
            continue;
        }
        let resolved_opt = if is_world_seed {
            read_repo_root_seed(&raw_seed, visible_set, read_file)
        } else {
            read_seed_repo_file(&base_file, &raw_seed, visible_set, read_file).or_else(|| {
                if base_file != rel_path {
                    read_seed_repo_file(rel_path, &raw_seed, visible_set, read_file)
                } else {
                    None
                }
            })
        };
        if let Some((resolved_seed_path, seed_text)) = resolved_opt {
            if ancestors.contains(&resolved_seed_path) {
                if seen.insert((
                    "invalid-document".to_string(),
                    section.clone(),
                    resolved_seed_path.clone(),
                )) {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            10,
                            "invalid-document",
                            "scenario",
                            crate::rules::registry::rule_default_severity("invalid-document"),
                            format!(
                                "({section}) Seed \"{resolved_seed_path}\" contains a reference cycle."
                            ),
                            Some("Break the circular $seed reference chain.".into()),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
                continue;
            }
            let exact_parsed = parse_exact_json(&seed_text);
            let value_parsed = serde_json::from_str::<Value>(&seed_text);
            let (exact_seed_val, seed_val) = match (exact_parsed, value_parsed) {
                (Ok(ev), Ok(sv)) => (ev, sv),
                (Err(err), _) => {
                    if !is_top_initial_world_seed
                        && seen.insert((
                            "invalid-document".to_string(),
                            section.clone(),
                            resolved_seed_path.clone(),
                        ))
                    {
                        findings.push(
                            RawFinding::new(
                                rel_path,
                                1,
                                10,
                                "invalid-document",
                                "scenario",
                                crate::rules::registry::rule_default_severity("invalid-document"),
                                format!(
                                    "({section}) Seed file \"{resolved_seed_path}\" contains invalid JSON: {err}."
                                ),
                                Some(format!(
                                    "Fix the JSON syntax in \"{resolved_seed_path}\"."
                                )),
                            )
                            .with_rerun("pdd lint"),
                        );
                    }
                    continue;
                }
                (_, Err(err)) => {
                    if !is_top_initial_world_seed
                        && seen.insert((
                            "invalid-document".to_string(),
                            section.clone(),
                            resolved_seed_path.clone(),
                        ))
                    {
                        findings.push(
                            RawFinding::new(
                                rel_path,
                                1,
                                10,
                                "invalid-document",
                                "scenario",
                                crate::rules::registry::rule_default_severity("invalid-document"),
                                format!(
                                    "({section}) Seed file \"{resolved_seed_path}\" contains invalid JSON: {err}."
                                ),
                                Some(format!(
                                    "Fix the JSON syntax in \"{resolved_seed_path}\"."
                                )),
                            )
                            .with_rerun("pdd lint"),
                        );
                    }
                    continue;
                }
            };
            if !is_top_initial_world_seed {
                if let Some(set_v) = seed_ref.set_val.as_ref() {
                    match set_v.as_object() {
                        None => {
                            if seen.insert((
                                "invalid-document".to_string(),
                                format!("{section}.set"),
                                resolved_seed_path.clone(),
                            )) {
                                findings.push(
                                    RawFinding::new(
                                        rel_path,
                                        1,
                                        10,
                                        "invalid-document",
                                        "scenario",
                                        crate::rules::registry::rule_default_severity("invalid-document"),
                                        format!(
                                            "({section}.set) Seed set overrides for \"{resolved_seed_path}\" must be a JSON object."
                                        ),
                                        Some("Provide a JSON object mapping RFC 6901 pointers to override values.".into()),
                                    )
                                    .with_rerun("pdd lint"),
                                );
                            }
                        }
                        Some(set_map) => {
                            let mut target_for_set = if seed_val.get("$seed").is_some() {
                                resolve_seed_chain_for_set_check(
                                    &exact_seed_val,
                                    &resolved_seed_path,
                                    rel_path,
                                    is_world_seed,
                                    &ancestors,
                                    visible_set,
                                    read_file,
                                )
                            } else {
                                Some(exact_seed_val)
                            };
                            for (ptr, val) in set_map {
                                let ptr_syntax_ok = ptr.is_empty() || is_valid_json_pointer(ptr);
                                let applied_ok = ptr_syntax_ok
                                    && match target_for_set.as_mut() {
                                        Some(target_exact) => parse_exact_json(&val.to_string())
                                            .ok()
                                            .is_some_and(|ev| {
                                                set_exact_seed_pointer(target_exact, ptr, ev)
                                                    .is_some()
                                            }),
                                        // Inner chain is broken/missing/cyclic; BFS reports the inner error.
                                        None => true,
                                    };
                                if !applied_ok
                                    && seen.insert((
                                        "invalid-pointer".to_string(),
                                        format!("{section}.set"),
                                        ptr.clone(),
                                    ))
                                {
                                    findings.push(
                                        RawFinding::new(
                                            rel_path,
                                            1,
                                            10,
                                            "invalid-pointer",
                                            "scenario",
                                            crate::rules::registry::rule_default_severity("invalid-pointer"),
                                            format!(
                                                "({section}.set) Invalid seed override pointer \"{ptr}\"."
                                            ),
                                            Some("Use a valid RFC 6901 JSON Pointer targeting an existing container in the seed.".into()),
                                        )
                                        .with_rerun("pdd lint"),
                                    );
                                }
                            }
                        }
                    }
                }
            }
            if visited_seed_files.contains(&resolved_seed_path) {
                continue;
            }
            if visited_seed_files.len() >= MAX_VISITED_SEED_FILES {
                if !truncated {
                    truncated = true;
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            10,
                            "seed-file-missing",
                            "scenario",
                            crate::rules::registry::rule_default_severity("seed-file-missing"),
                            format!(
                                "({section}) Transitive $seed graph exceeded {MAX_VISITED_SEED_FILES} files at \"{raw_seed}\"; remaining seed references could not be verified."
                            ),
                            Some(
                                "Flatten deeply chained or fan-out $seed files so transitive seed expansion stays within 256 files."
                                    .into(),
                            ),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
                continue;
            }
            visited_seed_files.insert(resolved_seed_path.clone());
            let mut next_ancestors = ancestors;
            next_ancestors.push(resolved_seed_path.clone());
            let mut nested = Vec::new();
            collect_file_seed_refs(&seed_val, &section, &mut nested);
            for nested_ref in nested {
                queue.push_back((
                    resolved_seed_path.clone(),
                    nested_ref,
                    next_ancestors.clone(),
                ));
            }
            continue;
        }
        if is_top_initial_world_seed {
            continue;
        }
        if !seen.insert((
            "seed-file-missing".to_string(),
            section.clone(),
            raw_seed.clone(),
        )) {
            continue;
        }
        findings.push(
            RawFinding::new(
                rel_path,
                1,
                10,
                "seed-file-missing",
                "scenario",
                crate::rules::registry::rule_default_severity("seed-file-missing"),
                format!(
                    "({section}) Referenced $seed file \"{raw_seed}\" does not exist in this repository."
                ),
                Some(format!(
                    "Create \"{raw_seed}\" in the repository or update {section} in {base_file} to point to an existing seed JSON file."
                )),
            )
            .with_rerun("pdd lint"),
        );
    }
    truncated
}

fn push_compiled_html_selector_findings(
    doc: &Value,
    rel_path: &str,
    findings: &mut Vec<RawFinding>,
) {
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return;
    };
    for (step, value) in steps.iter().enumerate() {
        let Some(checks) = value.get("checks").and_then(Value::as_array) else {
            continue;
        };
        for (index, check) in checks.iter().enumerate() {
            let Some(html) = check.get("html") else {
                continue;
            };
            if html.get("kind").and_then(Value::as_str) == Some("layout") {
                continue;
            }
            let Some(selector) = html.get("selector") else {
                continue;
            };
            if let Err(detail) = validate_html_selector(selector) {
                findings.push(
                    RawFinding::new(
                        rel_path,
                        1,
                        10,
                        "invalid-check",
                        "scenario",
                        crate::rules::registry::rule_default_severity("invalid-check"),
                        format!("(steps[{step}].checks[{index}].html.selector) {detail}"),
                        Some("Use a tag-prefixed HTML selector such as button#ready.".into()),
                    )
                    .with_rerun("pdd lint"),
                );
            }
        }
    }
}

pub(crate) const ADVISORY_STORY_STEP_LIMIT: usize = 15;
pub(crate) const ADVISORY_STORY_LINE_LIMIT: usize = 1000;

pub(crate) fn check_scenario_size(
    path: &str,
    step_count: usize,
    authored_lines: usize,
) -> Option<RawFinding> {
    let mut reasons = Vec::new();
    if step_count > ADVISORY_STORY_STEP_LIMIT {
        reasons.push(format!(
            "{step_count} steps (advisory limit: {ADVISORY_STORY_STEP_LIMIT})"
        ));
    }
    if authored_lines > ADVISORY_STORY_LINE_LIMIT {
        reasons.push(format!(
            "{authored_lines} lines (advisory limit: {ADVISORY_STORY_LINE_LIMIT})"
        ));
    }
    if reasons.is_empty() {
        return None;
    }
    Some(
        RawFinding::with_fix(
            path,
            1,
            12,
            "scenario-oversized",
            "scenario",
            crate::rules::registry::rule_default_severity("scenario-oversized"),
            format!("Scenario {path} has {}.", reasons.join(" and ")),
            "Split genuinely large multi-flow scenarios into <slug>.<variant>.json sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (never create .delta.json Prompt-PR forks).",
        )
        .with_rerun("pdd lint"),
    )
}

pub(crate) fn collect_planned_scenario_findings(
    file: &PlannedFile<'_>,
    visible: &HashSet<String>,
    explicit_rule_overrides: &HashSet<String>,
    unbacked_seed_enabled: bool,
    mut read_file: impl FnMut(&str) -> Option<String>,
) -> Vec<RawFinding> {
    let path = file.test.path();
    let mut findings = Vec::new();
    for warning in file.inspection.patch_warnings() {
        let detail = warning.message().trim_start_matches("Warning: ");
        findings.push(RawFinding::new(
            path,
            1,
            11,
            warning.code(),
            "scenario",
            crate::rules::registry::rule_default_severity(warning.code()),
            detail,
            None,
        ));
    }
    let authored_doc = file.authored.as_deref().and_then(|text| {
        serde_json::from_str::<Value>(text.strip_prefix('\u{feff}').unwrap_or(text)).ok()
    });
    if let Some(ref doc) = authored_doc {
        if doc["schema_version"] == V1_SCENARIO_SCHEMA && doc.get("entry_path").is_some() {
            findings.push(RawFinding::with_fix(
                path, 1, 10, "invalid-document", "scenario", crate::rules::registry::rule_default_severity("invalid-document"),
                format!("Top-level \"entry_path\" is a compact Short JSON field and is not valid in \"{V1_SCENARIO_SCHEMA}\" scenarios."),
                "Move the entry path into each step or use entry_paths.",
            ).with_rerun("pdd lint"));
        }
    }
    let authored_exact = file.exact_authored_document();
    let lint_suppress = file.lint_suppress();
    if let (Some(doc), Some(compiled_exact)) = (
        file.compiled.as_deref().and_then(|text| {
            serde_json::from_str::<Value>(text.strip_prefix('\u{feff}').unwrap_or(text)).ok()
        }),
        file.exact_document(),
    ) {
        if let Some(refusal) = validate_scenario_integer_relations(&doc) {
            findings.push(
                RawFinding::with_fix(
                    path,
                    1,
                    10,
                    refusal.code(),
                    "scenario",
                    crate::rules::registry::rule_default_severity(refusal.code()),
                    format!("({}) {}", refusal.section(), refusal.message()),
                    refusal.hint(),
                )
                .with_rerun("pdd lint"),
            );
        }
        push_simulation_findings(
            &doc,
            &compiled_exact,
            authored_exact.as_ref(),
            &lint_suppress,
            explicit_rule_overrides,
            unbacked_seed_enabled,
            path,
            visible,
            &mut read_file,
            &mut findings,
        );
        push_compiled_html_selector_findings(&doc, path, &mut findings);
        let step_count = doc
            .get("steps")
            .and_then(Value::as_array)
            .map_or(0, Vec::len);
        let authored_lines = file
            .authored
            .as_deref()
            .map(pdd_core::discovery::count_text_lines)
            .unwrap_or_else(|| file.test.raw_line_count());
        if let Some(finding) = check_scenario_size(path, step_count, authored_lines) {
            findings.push(finding);
        }
    }
    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    fn collect_scenario_compile_findings(
        scenarios: &[String],
        files: &[String],
        mut read_file: impl FnMut(&str) -> Option<String>,
    ) -> Vec<RawFinding> {
        use pdd_core::discovery::{
            discover_project_with_files,
            story_plan::{plan_for_lint, PlanOptions},
        };
        let dir = tempfile::tempdir().unwrap();
        for path in files {
            if let Some(text) = read_file(path) {
                let absolute = dir.path().join(path);
                std::fs::create_dir_all(absolute.parent().unwrap()).unwrap();
                std::fs::write(absolute, text).unwrap();
            }
        }
        let found = discover_project_with_files(dir.path(), Some(files), true).unwrap();
        let selected: Vec<_> = found
            .tests()
            .iter()
            .filter(|test| scenarios.iter().any(|path| path == test.path()))
            .collect();
        let plan = plan_for_lint(
            &found,
            &selected,
            PlanOptions {
                include_documents: true,
                ..PlanOptions::default()
            },
        );
        assert_eq!(plan.files.len(), scenarios.len());
        plan.files
            .values()
            .flat_map(|file| {
                let mut findings = collect_planned_scenario_findings(
                    file,
                    found.visible_set(),
                    &HashSet::new(),
                    false,
                    &mut read_file,
                );
                for problem in file
                    .inspection
                    .refusals()
                    .iter()
                    .filter(|p| p.code() == "invalid-check")
                {
                    findings.push(RawFinding::new(
                        file.test.path(),
                        1,
                        10,
                        problem.code(),
                        "scenario",
                        crate::rules::registry::rule_default_severity(problem.code()),
                        problem.message(),
                        None,
                    ));
                }
                findings
            })
            .collect()
    }

    #[test]
    fn nested_short_json_compiles_with_inferred_story_path() {
        let short_json = r#"{
            "entry_path": "prompts/app.prompt.md",
            "steps": [
                { "id": "s1", "op": "run", "input": {}, "checks": [["AC1", "result", "/ok", "=", true]] }
            ]
        }"#;
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let findings = collect_scenario_compile_findings(
            &["pkg/tests/flow.json".to_string()],
            &[
                "pkg/tests/flow.json".to_string(),
                "pkg/user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "pkg/tests/flow.json" => Some(short_json.to_string()),
                "pkg/user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            findings.is_empty(),
            "nested Short JSON can infer its Story path: {findings:?}"
        );
    }

    #[test]
    fn nested_short_json_with_explicit_story_path_passes() {
        let short_json = r#"{
            "story_path": "pkg/user_stories/flow.md",
            "entry_path": "prompts/app.prompt.md",
            "steps": [
                { "id": "s1", "op": "run", "input": {}, "checks": [["AC1", "result", "/ok", "=", true]] }
            ]
        }"#;
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let findings = collect_scenario_compile_findings(
            &["pkg/tests/flow.json".to_string()],
            &[
                "pkg/tests/flow.json".to_string(),
                "pkg/user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "pkg/tests/flow.json" => Some(short_json.to_string()),
                "pkg/user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            !findings.iter().any(|f| f.code == "pdd-no-story"),
            "unexpected pdd-no-story when story_path is set: {findings:?}"
        );
    }

    #[test]
    fn html_count_validates_single_element_tag_prefix_selectors() {
        let story_md = "# Board\n\n## Acceptance criteria\n\n1. Shows cards.\n";
        let ok_json = r#"{
            "entry_path": "prompts/board.prompt.md",
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {"state": {}},
                "checks": {
                    "1": [
                        ["html_count", "button", "=", 2],
                        ["html_count", "div.card", ">=", 1],
                        ["html_count", "span#score", "=", 1],
                        ["html_count", "div[data-cell=a1]", "=", 1]
                    ]
                }
            }]
        }"#;
        let ok_findings = collect_scenario_compile_findings(
            &["tests/board.json".to_string()],
            &[
                "tests/board.json".to_string(),
                "user_stories/board.md".to_string(),
            ],
            |p| match p {
                "tests/board.json" => Some(ok_json.to_string()),
                "user_stories/board.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(ok_findings.is_empty(), "{ok_findings:?}");

        for bad_sel in [".card", "#score", "ul > li", "div#board .cell"] {
            let bad_json = format!(
                r#"{{
                    "entry_path": "prompts/board.prompt.md",
                    "steps": [{{
                        "id": "open",
                        "op": "render",
                        "input": {{"state": {{}}}},
                        "checks": {{ "1": [["html_count", "{bad_sel}", "=", 2]] }}
                    }}]
                }}"#
            );
            let bad_findings = collect_scenario_compile_findings(
                &["tests/board.json".to_string()],
                &[
                    "tests/board.json".to_string(),
                    "user_stories/board.md".to_string(),
                ],
                |p| match p {
                    "tests/board.json" => Some(bad_json.clone()),
                    "user_stories/board.md" => Some(story_md.to_string()),
                    _ => None,
                },
            );
            assert!(
                bad_findings
                    .iter()
                    .any(|f| f.code == "invalid-check" && f.detail.contains("HTML selector")),
                "selector {bad_sel:?} must be rejected: {bad_findings:?}"
            );
        }
    }

    #[test]
    fn seed_path_under_fixtures_is_accepted_when_file_exists_on_disk() {
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let short_json = r#"{
            "entry_path": "prompts/app.prompt.md",
            "initial_world": {"$seed": "fixtures/seed-world.json"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"1": [["result", "/ok", "=", true]]}
            }]
        }"#;
        // Notice `fixtures/seed-world.json` is intentionally NOT in scoped_files (visible_set),
        // mirroring real repo scans where fixture dirs are excluded from lint scope.
        let findings = collect_scenario_compile_findings(
            &["tests/flow.json".to_string()],
            &[
                "tests/flow.json".to_string(),
                "user_stories/flow.md".to_string(),
                "docs/设计.md".to_string(),
            ],
            |p| match p {
                "tests/flow.json" => Some(short_json.to_string()),
                "user_stories/flow.md" => Some(story_md.to_string()),
                "fixtures/seed-world.json" => Some("{\"kv\":{}}".to_string()),
                _ => None,
            },
        );
        assert!(
            findings.is_empty(),
            "existing fixtures/$seed must not trigger seed-file-missing: {findings:?}"
        );

        // Missing fixture seed still triggers seed-file-missing.
        let missing = collect_scenario_compile_findings(
            &["tests/flow.json".to_string()],
            &[
                "tests/flow.json".to_string(),
                "user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "tests/flow.json" => Some(short_json.to_string()),
                "user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            missing.iter().any(|f| f.code == "seed-file-missing"),
            "missing fixtures/$seed must report seed-file-missing: {missing:?}"
        );
    }
}

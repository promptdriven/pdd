// Prompt: prompts/cli/scenario-hygiene.prompt.md

use crate::rules::scope::is_fixture_dir;
use crate::rules::RawFinding;
use crate::story::is_lintable_story_path;
use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::scenario::criteria::{
    classify_explicit_criteria_binding, CriteriaBindingClassification,
};
use pdd_core::scenario::simulation::{
    is_valid_rfc6901_pointer, validate_scenario_simulation_with_context,
};
use pdd_core::scenario::{
    compile_scenario, criterion_content_id, needs_scenario_compile, numbered_story_criteria,
    validate_html_selector, validate_scenario_integer_relations, SHORT_SCENARIO_SCHEMA,
    V1_SCENARIO_SCHEMA,
};
use pdd_infra::path::{
    is_canonical_repo_path, is_secret_path, join_posix, normalize_posix_path, posix_basename,
    posix_dirname, strip_suffix_ascii_ci,
};
use pdd_infra::test_paths::is_candidate_scenario_json_path;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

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

fn push_simulation_findings<F>(
    doc: &Value,
    rel_path: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let resolved_doc;
    let doc = if let Some(world) = doc
        .get("initial_world")
        .filter(|world| world.get("$seed").is_some())
    {
        match resolve_initial_world(world.clone(), |raw| {
            if is_secret_path(raw)
                || (!visible_set.is_empty() && !is_fixture_dir(raw) && !visible_set.contains(raw))
            {
                return None;
            }
            read_file(raw)
        }) {
            Ok(world) => {
                let mut resolved = doc.clone();
                resolved["initial_world"] = world;
                resolved_doc = resolved;
                &resolved_doc
            }
            Err((code, detail)) => {
                findings.push(
                    RawFinding::new(
                        rel_path,
                        1,
                        10,
                        code,
                        "scenario",
                        "error",
                        format!("(initial_world.$seed) {detail}"),
                        Some("Provide a readable seed object and valid set overrides.".into()),
                    )
                    .with_rerun("pdd lint"),
                );
                doc
            }
        }
    } else {
        doc
    };
    let declared_deps = if visible_set.is_empty() {
        None
    } else {
        Some(collect_declared_dependencies(doc, visible_set, read_file))
    };
    for r in validate_scenario_simulation_with_context(
        doc,
        |p| {
            if visible_set.is_empty() || visible_set.contains(p) {
                read_file(p)
            } else {
                None
            }
        },
        extract_prose_operations,
        declared_deps.as_ref(),
    ) {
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
                "error",
                format!("{loc}{}", r.message()),
                fix,
            )
            .with_rerun("pdd lint"),
        );
    }
}

fn has_explicit_criteria_objects(doc: &Value) -> bool {
    doc.get("criteria")
        .and_then(Value::as_array)
        .is_some_and(|arr| {
            !arr.is_empty()
                && arr.iter().any(|item| {
                    item.as_object().is_some_and(|o| {
                        o.get("id").is_some_and(Value::is_string)
                            && o.get("text").is_some_and(Value::is_string)
                    })
                })
        })
}

fn find_unbound_step_check_ids(
    doc: &Value,
    valid_story_ids: &HashSet<String>,
) -> Vec<(String, String)> {
    let mut unbound = Vec::new();
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return unbound;
    };
    for (step_idx, step) in steps.iter().enumerate() {
        let Some(checks) = step.get("checks").and_then(Value::as_array) else {
            continue;
        };
        for (chk_idx, chk) in checks.iter().enumerate() {
            let Some(c_obj) = chk.as_object() else {
                continue;
            };
            for field in ["criterion_id", "criterion"] {
                let Some(val) = c_obj.get(field) else {
                    continue;
                };
                let is_bound = val.as_str().is_some_and(|s| valid_story_ids.contains(s));
                if !is_bound {
                    let display = val
                        .as_str()
                        .map(|s| serde_json::to_string(s).unwrap_or_else(|_| format!("\"{s}\"")))
                        .unwrap_or_else(|| val.to_string());
                    unbound.push((
                        format!("steps[{step_idx}].checks[{chk_idx}].{field}"),
                        display,
                    ));
                }
            }
        }
    }
    unbound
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

fn collect_file_seed_refs(val: &Value, section: &str, out: &mut Vec<(String, Option<String>)>) {
    match val {
        Value::Object(map) => {
            if let Some(seed_val) = map.get("$seed") {
                let seed_section = if section.is_empty() {
                    "$seed".to_string()
                } else {
                    format!("{section}.$seed")
                };
                out.push((seed_section, seed_val.as_str().map(String::from)));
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

fn push_file_seed_findings<F>(
    doc: &Value,
    rel_path: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let mut refs = Vec::new();
    if let Some(obj) = doc.as_object() {
        if let Some(top_seed) = obj.get("$seed") {
            refs.push(("$seed".to_string(), top_seed.as_str().map(String::from)));
        }
        if let Some(iw) = obj.get("initial_world") {
            collect_file_seed_refs(iw, "initial_world", &mut refs);
        }
        if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
            for (idx, step) in steps.iter().enumerate() {
                if let Some(inp) = step.get("input") {
                    collect_file_seed_refs(inp, &format!("steps[{idx}].input"), &mut refs);
                }
            }
        }
    }
    let mut seen: HashSet<(String, String)> = HashSet::new();
    for (section, raw_opt) in refs {
        if section == "initial_world.$seed" {
            continue;
        }
        let Some(raw_seed) = raw_opt else {
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    "seed-file-missing",
                    "scenario",
                    "error",
                    format!("({section}) $seed must be a repository file path string."),
                    Some(format!(
                        "Set {section} in {rel_path} to a repository-relative seed JSON file path (for example \"contracts/seed-world.json\")."
                    )),
                )
                .with_rerun("pdd lint"),
            );
            continue;
        };
        if read_seed_repo_file(rel_path, &raw_seed, visible_set, read_file).is_some() {
            continue;
        }
        if !seen.insert((section.clone(), raw_seed.clone())) {
            continue;
        }
        findings.push(
            RawFinding::new(
                rel_path,
                1,
                10,
                "seed-file-missing",
                "scenario",
                "error",
                format!(
                    "({section}) Referenced $seed file \"{raw_seed}\" does not exist in this repository."
                ),
                Some(format!(
                    "Create \"{raw_seed}\" in the repository or update {section} in {rel_path} to point to an existing seed JSON file."
                )),
            )
            .with_rerun("pdd lint"),
        );
    }
}

fn resolve_initial_world(
    mut world: Value,
    mut read_seed: impl FnMut(&str) -> Option<String>,
) -> Result<Value, (&'static str, String)> {
    let mut visited = HashSet::new();
    let mut overrides = Vec::new();
    while let Some(raw) = world.get("$seed") {
        // Hosted seed wrappers accept a file reference and pointer replacements.
        if world
            .as_object()
            .is_some_and(|fields| fields.keys().any(|key| key != "$seed" && key != "set"))
        {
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
                format!("Use a repository-root JSON path without a fragment for $seed, found \"{raw}\"."),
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
        if let Some(set) = world.get("set") {
            let Some(set) = set.as_object() else {
                return Err((
                    "invalid-document",
                    format!("Seed set overrides for \"{path}\" must be a JSON object."),
                ));
            };
            overrides.push(set.clone());
        }
        world = serde_json::from_str(&text).map_err(|err| {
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
    }
    for set in overrides.into_iter().rev() {
        for (pointer, value) in set {
            if set_seed_pointer(&mut world, &pointer, value).is_none() {
                return Err((
                    "invalid-pointer",
                    format!("Invalid seed override pointer \"{pointer}\"."),
                ));
            }
        }
    }
    Ok(world)
}

fn set_seed_pointer(world: &mut Value, pointer: &str, replacement: Value) -> Option<()> {
    if !is_valid_rfc6901_pointer(pointer) {
        return None;
    }
    if pointer.is_empty() {
        if !replacement.is_object() {
            return None;
        }
        *world = replacement;
        return Some(());
    }
    let (parent, token) = pointer.rsplit_once('/')?;
    let target = world.pointer_mut(parent)?;
    if let Some(object) = target.as_object_mut() {
        object.insert(token.replace("~1", "/").replace("~0", "~"), replacement);
    } else {
        *target.pointer_mut(&pointer[parent.len()..])? = replacement;
    }
    Some(())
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
            let Some(selector) = check.get("html").and_then(|html| html.get("selector")) else {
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
                        "error",
                        format!("(steps[{step}].checks[{index}].html.selector) {detail}"),
                        Some("Use a tag-prefixed HTML selector such as button#ready.".into()),
                    )
                    .with_rerun("pdd lint"),
                );
            }
        }
    }
}

#[derive(Clone, Copy)]
struct StoryBindingSource<'a> {
    explicit: Option<&'a str>,
    paired: Option<&'a str>,
    text: Option<&'a str>,
}

fn push_compiled_criteria_binding_findings(
    raw_doc: &Value,
    effective_doc: &Value,
    rel_path: &str,
    story: StoryBindingSource<'_>,
    warn_only_legacy_unbound: bool,
    findings: &mut Vec<RawFinding>,
) {
    let StoryBindingSource {
        explicit: explicit_story,
        paired: paired_story,
        text: story_source,
    } = story;
    let raw_is_v1 =
        raw_doc.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA);
    let raw_has_explicit_criteria = has_explicit_criteria_objects(raw_doc);
    let raw_needs_compile = needs_scenario_compile(raw_doc);

    // Let runtime preflight report canonical `pdd-no-story` / `pdd-story-mismatch`.
    if raw_is_v1 && explicit_story.is_none() {
        return;
    }
    if let (Some(exp), Some(paired)) = (explicit_story, paired_story) {
        if exp != paired {
            return;
        }
    }
    let story_path = if !raw_needs_compile {
        let Some(sp) = explicit_story else {
            return;
        };
        sp
    } else {
        let Some(sp) = effective_doc
            .get("story_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .or(explicit_story)
            .or(paired_story)
        else {
            return;
        };
        sp
    };
    let Some(story_src) = story_source else {
        return;
    };
    let story_items = numbered_story_criteria(Some(story_src), true);
    if story_items.is_empty() {
        return;
    }
    let valid_story_ids: HashSet<String> = story_items
        .iter()
        .map(|text| criterion_content_id(text, story_path))
        .collect();

    match classify_explicit_criteria_binding(effective_doc, Some(story_path), Some(story_src), true)
    {
        CriteriaBindingClassification::LegacyUnbound {
            story_path: sp,
            legacy_ids,
            ..
        } => {
            let ids = legacy_ids
                .iter()
                .map(|id| serde_json::to_string(id).unwrap_or_else(|_| format!("\"{id}\"")))
                .collect::<Vec<_>>()
                .join(", ");
            let severity = if warn_only_legacy_unbound {
                "warn"
            } else {
                "error"
            };
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    "story-criterion-mismatch",
                    "scenario",
                    severity,
                    format!(
                        "(criteria) Compiled scenario uses unbound legacy criterion ID(s) {ids} instead of content-bound ac-sha256-* IDs for {sp}."
                    ),
                    Some(format!(
                        "Run `pdd test --bind-criteria {rel_path}` to bind content-hashed ac-sha256-* IDs, or rewrite {rel_path} as compact Short JSON (omitting schema_version and criteria)."
                    )),
                )
                .with_rerun("pdd lint"),
            );
            return;
        }
        CriteriaBindingClassification::StaleContentId {
            criterion_id,
            story_path: sp,
            ..
        } => {
            let id_json = serde_json::to_string(&criterion_id)
                .unwrap_or_else(|_| format!("\"{criterion_id}\""));
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    "story-criterion-mismatch",
                    "scenario",
                    "error",
                    format!(
                        "(criteria) Criterion {id_json} has a stale content-bound ID after {sp} changed."
                    ),
                    Some(format!(
                        "Review {sp} and update {rel_path}'s criteria and checks, then run `pdd test --bind-criteria {rel_path}`."
                    )),
                )
                .with_rerun("pdd lint"),
            );
            return;
        }
        CriteriaBindingClassification::TextMismatch { .. }
        | CriteriaBindingClassification::DuplicateCriterion { .. }
        | CriteriaBindingClassification::NoStoryCriteria { .. } => {
            return;
        }
        CriteriaBindingClassification::AlreadyBound { .. }
        | CriteriaBindingClassification::NotExplicit => {}
    }

    let check_doc = if raw_is_v1 && raw_has_explicit_criteria {
        raw_doc
    } else {
        effective_doc
    };
    let unbound = find_unbound_step_check_ids(check_doc, &valid_story_ids);
    if !unbound.is_empty() {
        let preview = unbound
            .iter()
            .take(4)
            .map(|(sec, id)| format!("{sec}={id}"))
            .collect::<Vec<_>>()
            .join(", ");
        let suffix = if unbound.len() > 4 {
            format!(" (+{} more)", unbound.len() - 4)
        } else {
            String::new()
        };
        findings.push(
            RawFinding::new(
                rel_path,
                1,
                10,
                "story-criterion-mismatch",
                "scenario",
                "error",
                format!(
                    "Step check references unbound criterion ID(s) ({preview}{suffix}) that do not match any content-bound ac-sha256-* ID in {story_path}."
                ),
                Some(format!(
                    "Run `pdd test --bind-criteria {rel_path}` to bind content-hashed ac-sha256-* IDs, or rewrite {rel_path} as compact Short JSON."
                )),
            )
            .with_rerun("pdd lint"),
        );
    }
}

pub fn collect_scenario_compile_findings<F>(
    scenario_paths: &[String],
    scoped_files: &[String],
    read_file: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    collect_scenario_compile_findings_with_diff_scope(scenario_paths, scoped_files, None, read_file)
}

pub fn collect_scenario_compile_findings_with_diff_scope<F>(
    scenario_paths: &[String],
    scoped_files: &[String],
    diff_direct_files: Option<&HashSet<String>>,
    mut read_file: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    if scenario_paths.is_empty() {
        return Vec::new();
    }
    let visible_set: HashSet<String> = scoped_files.iter().cloned().collect();
    let mut story_by_stem: HashMap<String, String> = HashMap::new();
    for rel in scoped_files {
        if !is_lintable_story_path(rel) {
            continue;
        }
        let base = posix_basename(rel);
        let stem = strip_suffix_ascii_ci(base, ".md").unwrap_or(base);
        story_by_stem
            .entry(stem.to_string())
            .or_insert_with(|| rel.clone());
    }

    let unique_paths: BTreeSet<&String> = scenario_paths.iter().collect();
    let mut findings = Vec::new();

    for rel_path in unique_paths {
        if is_fixture_dir(rel_path) || !is_candidate_scenario_json_path(rel_path, true) {
            continue;
        }
        let Some(raw) = read_file(rel_path) else {
            continue;
        };
        if raw.trim().is_empty() {
            continue;
        }
        let Ok(doc) = serde_json::from_str::<Value>(&raw) else {
            // Syntax errors are reported once under unified `invalid-json`.
            continue;
        };
        let Some(obj) = doc.as_object() else {
            continue;
        };
        let base = posix_basename(rel_path);
        let base_stem = base.strip_suffix(".json").unwrap_or(base);
        let primary_stem = base_stem.split('.').next().unwrap_or(base_stem);
        let is_native_cases = base_stem == "cases"
            || base_stem.ends_with("-cases")
            || obj.get("cases").is_some_and(Value::is_array)
            || obj
                .get("schema_version")
                .and_then(Value::as_str)
                .is_some_and(|s| s.starts_with("pdd.native-cases."));
        if is_native_cases {
            continue;
        }

        let parent_tests_prefix: Option<String> = rel_path
            .find("/tests/")
            .or_else(|| rel_path.find("/test/"))
            .map(|idx| format!("{}/", &rel_path[..idx]));
        let sibling_story_owned: Option<String> = parent_tests_prefix.as_ref().and_then(|pfx| {
            [base_stem, primary_stem]
                .into_iter()
                .flat_map(|s| {
                    [
                        format!("{pfx}user_stories/journeys/{s}.md"),
                        format!("{pfx}user_stories/{s}.md"),
                    ]
                })
                .find(|cand| visible_set.contains(cand.as_str()))
        });
        let paired_story = sibling_story_owned.as_deref().or_else(|| {
            story_by_stem
                .get(base_stem)
                .or_else(|| story_by_stem.get(primary_stem))
                .map(String::as_str)
        });
        let is_candidate_short = paired_story.is_some()
            || obj.get("story_path").is_some_and(Value::is_string)
            || obj.get("schema_version").and_then(Value::as_str) == Some(SHORT_SCENARIO_SCHEMA)
            || obj.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA)
            || obj.get("entry_path").is_some_and(Value::is_string)
            || obj.get("entry_paths").is_some_and(|v| {
                v.is_string()
                    || v.as_array().is_some_and(|arr| {
                        arr.iter()
                            .any(|item| item.as_str().is_some_and(|s| !s.is_empty()))
                    })
            })
            || obj
                .get("steps")
                .and_then(Value::as_array)
                .is_some_and(|steps| {
                    steps.iter().any(|s| {
                        s.as_object().is_some_and(|so| {
                            so.get("entry_path").is_some_and(Value::is_string)
                                || so.get("op").is_some_and(Value::is_string)
                                || so.get("operation").is_some_and(Value::is_string)
                                || so.get("call").is_some_and(Value::is_string)
                                || so.get("checks").is_some_and(|c| !c.is_null())
                        })
                    })
                });
        if !is_candidate_short {
            continue;
        }
        let explicit_story = obj
            .get("story_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| s.strip_prefix("./").unwrap_or(s));
        let target_story = explicit_story.or(paired_story);
        let story_source = target_story.and_then(|sp| {
            if visible_set.is_empty() || visible_set.contains(sp) {
                read_file(sp)
            } else {
                None
            }
        });

        let story_binding = StoryBindingSource {
            explicit: explicit_story,
            paired: paired_story,
            text: story_source.as_deref(),
        };
        let raw_is_v1 =
            obj.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA);
        let raw_is_full_v1 = raw_is_v1 && has_explicit_criteria_objects(&doc);
        let warn_only_legacy_unbound =
            diff_direct_files.is_some_and(|direct| !direct.contains(rel_path.as_str()));

        if raw_is_v1 && obj.contains_key("entry_path") {
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    "invalid-document",
                    "scenario",
                    "error",
                    format!(
                        "(scenario) Top-level \"entry_path\" is a compact Short JSON field and is not valid in \"{V1_SCENARIO_SCHEMA}\" scenarios."
                    ),
                    Some(format!(
                        "Remove top-level \"entry_path\" from {rel_path} (keep \"entry_path\" on each step or use \"entry_paths\"), or omit \"schema_version\" to write compact Short JSON."
                    )),
                )
                .with_rerun("pdd lint"),
            );
        }

        if !needs_scenario_compile(&doc) {
            if let Some(r) = validate_scenario_integer_relations(&doc) {
                let loc = if r.section().is_empty() {
                    String::new()
                } else {
                    format!("({}) ", r.section())
                };
                let fix = if !r.hint().is_empty() {
                    r.hint().to_string()
                } else {
                    format!("Fix the integer_relation expression in {rel_path} (use {{\"field\": \"/ptr\"}} with leading \"/\" and string {{\"integer\": \"123\"}})")
                };
                findings.push(
                    RawFinding::new(
                        rel_path,
                        1,
                        10,
                        r.code(),
                        "scenario",
                        "error",
                        format!("{loc}{}", r.message()),
                        Some(fix),
                    )
                    .with_rerun("pdd lint"),
                );
            }
            push_compiled_criteria_binding_findings(
                &doc,
                &doc,
                rel_path,
                story_binding,
                warn_only_legacy_unbound,
                &mut findings,
            );
            push_file_seed_findings(&doc, rel_path, &visible_set, &mut read_file, &mut findings);
            push_simulation_findings(&doc, rel_path, &visible_set, &mut read_file, &mut findings);
            continue;
        }

        if raw_is_full_v1 {
            push_compiled_criteria_binding_findings(
                &doc,
                &doc,
                rel_path,
                story_binding,
                warn_only_legacy_unbound,
                &mut findings,
            );
        }

        let compiled = compile_scenario(&doc, rel_path, paired_story, story_source.as_deref());
        if let Some(r) = compiled.refusal() {
            let loc = if r.section().is_empty() {
                String::new()
            } else {
                format!("({}) ", r.section())
            };
            let has_specific_code = matches!(
                r.code(),
                "invalid-simulation-binding"
                    | "invalid-pointer"
                    | "impossible-result-value-pointer"
                    | "scalar-input"
                    | "invalid-check"
            );
            let finding_code = if has_specific_code {
                r.code()
            } else {
                "compact-scenario-compile"
            };
            let detail = if has_specific_code {
                format!("{loc}{}", r.message())
            } else {
                format!(
                    "{loc}compact scenario compile failed [{}]: {}",
                    r.code(),
                    r.message()
                )
            };
            let fix = if !r.hint().is_empty() {
                r.hint().to_string()
            } else {
                format!(
                    "Fix the compact scenario structure or operator in {rel_path} (see stories.md in the pdd skill or run `pdd help prompting`)"
                )
            };
            findings.push(
                RawFinding::new(
                    rel_path,
                    1,
                    10,
                    finding_code,
                    "scenario",
                    "error",
                    detail,
                    Some(fix),
                )
                .with_rerun("pdd lint"),
            );
        } else {
            for w in compiled.warnings() {
                let raw_msg = w.message();
                let msg = raw_msg
                    .strip_prefix("Warning:")
                    .or_else(|| raw_msg.strip_prefix("warning:"))
                    .unwrap_or(raw_msg)
                    .trim();
                if msg.is_empty() {
                    continue;
                }
                if w.code() != "patch-null-deletes-key" {
                    continue;
                }
                findings.push(RawFinding::new(
                    rel_path,
                    1,
                    11,
                    w.code(),
                    "scenario",
                    "warn",
                    msg,
                    None,
                ));
            }
            if !raw_is_full_v1 {
                push_compiled_criteria_binding_findings(
                    &doc,
                    compiled.doc(),
                    rel_path,
                    story_binding,
                    warn_only_legacy_unbound,
                    &mut findings,
                );
            }
            push_file_seed_findings(
                compiled.doc(),
                rel_path,
                &visible_set,
                &mut read_file,
                &mut findings,
            );
            push_simulation_findings(
                compiled.doc(),
                rel_path,
                &visible_set,
                &mut read_file,
                &mut findings,
            );
            push_compiled_html_selector_findings(compiled.doc(), rel_path, &mut findings);
        }
    }

    findings
}

#[cfg(test)]
mod tests {
    use super::*;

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

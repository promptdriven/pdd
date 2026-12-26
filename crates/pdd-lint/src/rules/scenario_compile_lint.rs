// Prompt: prompts/cli/scenario-hygiene.prompt.md

pub use crate::rules::negative_probes::{
    check_negative_probe_retention, DROPPED_NEGATIVE_PROBES_CODE,
};
use crate::rules::scenario_parity::collect_scenario_parity_findings;
use crate::rules::scope::is_fixture_dir;
use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::discovery::story_plan::PlannedFile;
use pdd_core::scenario::simulation::{
    is_valid_rfc6901_pointer, validate_scenario_simulation_with_context,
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

fn push_simulation_findings<F>(
    doc: &Value,
    authored_doc: Option<&Value>,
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
    let parity_doc;
    let doc_for_parity = if let Some(auth) = authored_doc {
        let mut merged = doc.clone();
        if let (Some(mo), Some(ao)) = (merged.as_object_mut(), auth.as_object()) {
            for k in ["lint_suppress", "pdd_lint_suppress"] {
                if let Some(v) = ao.get(k) {
                    mo.insert(k.to_string(), v.clone());
                }
            }
            if !mo.contains_key("entry_path") {
                if let Some(ep) = ao.get("entry_path") {
                    mo.insert("entry_path".to_string(), ep.clone());
                }
            }
        }
        parity_doc = merged;
        &parity_doc
    } else {
        doc
    };
    collect_scenario_parity_findings(
        doc_for_parity,
        rel_path,
        visible_set,
        declared_deps.as_ref(),
        read_file,
        findings,
    );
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
            "warn",
            format!("Scenario {path} has {}.", reasons.join(" and ")),
            "Split genuinely large multi-flow scenarios into <slug>.<variant>.json sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (never create .delta.json Prompt-PR forks).",
        )
        .with_rerun("pdd lint"),
    )
}

pub(crate) fn collect_planned_scenario_findings(
    file: &PlannedFile<'_>,
    visible: &HashSet<String>,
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
            "warn",
            detail,
            None,
        ));
    }
    let authored_doc = file
        .authored
        .as_deref()
        .and_then(|text| serde_json::from_str::<Value>(text).ok());
    if let Some(ref doc) = authored_doc {
        if doc["schema_version"] == V1_SCENARIO_SCHEMA && doc.get("entry_path").is_some() {
            findings.push(RawFinding::with_fix(
                path, 1, 10, "invalid-document", "scenario", "error",
                format!("Top-level \"entry_path\" is a compact Short JSON field and is not valid in \"{V1_SCENARIO_SCHEMA}\" scenarios."),
                "Move the entry path into each step or use entry_paths.",
            ).with_rerun("pdd lint"));
        }
    }
    if let Some(doc) = file
        .compiled
        .as_deref()
        .and_then(|text| serde_json::from_str::<Value>(text).ok())
    {
        if let Some(refusal) = validate_scenario_integer_relations(&doc) {
            findings.push(
                RawFinding::with_fix(
                    path,
                    1,
                    10,
                    refusal.code(),
                    "scenario",
                    "error",
                    format!("({}) {}", refusal.section(), refusal.message()),
                    refusal.hint(),
                )
                .with_rerun("pdd lint"),
            );
        }
        push_file_seed_findings(&doc, path, visible, &mut read_file, &mut findings);
        push_simulation_findings(
            &doc,
            authored_doc.as_ref(),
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
                let mut findings =
                    collect_planned_scenario_findings(file, found.visible_set(), &mut read_file);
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
                        "error",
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

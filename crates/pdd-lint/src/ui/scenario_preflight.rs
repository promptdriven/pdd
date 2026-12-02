use crate::ui::app_map::{has_pointer, is_fixture_path, set_pointer, DiscoveredMapsAndTests};
use pdd_core::scenario::{
    compile_scenario, is_short_scenario_doc, needs_scenario_compile, SHORT_SCENARIO_SCHEMA,
    V1_SCENARIO_SCHEMA,
};
use pdd_core::workspace::WorkspacePolicy;
use pdd_infra::path::{join_posix, normalize_posix_path, posix_dirname};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Debug, Clone)]
pub struct ParsedPromptMeta {
    pub has_frontmatter: bool,
    pub has_embedded_interface: bool,
    pub is_native_only: bool,
    pub iface: Option<Map<String, Value>>,
    pub prose: String,
}

fn port_op_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z][A-Za-z0-9_-]*\.[A-Za-z][A-Za-z0-9_-]*$").expect("re"))
}

fn resolve_initial_world<F>(
    test_file: &str,
    initial_world: Option<&Value>,
    read_file: &mut F,
) -> (bool, Option<Value>)
where
    F: FnMut(&str) -> Result<String, String>,
{
    let Some(iw) = initial_world else {
        return (true, None);
    };
    let Some(obj) = iw.as_object() else {
        return (true, Some(iw.clone()));
    };
    let Some(raw_seed) = obj.get("$seed").and_then(Value::as_str) else {
        return (true, Some(iw.clone()));
    };
    let trimmed = raw_seed.trim();
    if trimmed.is_empty() {
        return (false, None);
    }
    let rel_cand = normalize_posix_path(&join_posix(posix_dirname(test_file), trimmed));
    let mut seed_doc = None;
    for cand in [trimmed, rel_cand.as_str()] {
        if let Ok(raw) = read_file(cand) {
            if let Ok(v) = serde_json::from_str::<Value>(&raw) {
                seed_doc = Some(v);
                break;
            }
        }
    }
    let Some(mut world) = seed_doc.filter(|v| v.is_object() || v.is_array()) else {
        return (false, None);
    };
    if let Some(set_obj) = obj.get("set").and_then(Value::as_object) {
        for (ptr, val) in set_obj {
            if !ptr.is_empty() {
                set_pointer(&mut world, ptr, val.clone());
            }
        }
    }
    if let Value::Object(ref mut wmap) = world {
        for (k, v) in obj {
            if k != "$seed" && k != "set" {
                wmap.insert(k.clone(), v.clone());
            }
        }
    }
    (true, Some(world))
}

fn schema_allows_pointer(schema: &Value, pointer: &str) -> bool {
    if pointer.is_empty() {
        return true;
    }
    let Some(rest) = pointer.strip_prefix('/') else {
        return false;
    };
    let segs: Vec<&str> = rest.split('/').collect();

    fn walk(cur: &Value, segs: &[&str]) -> bool {
        if segs.is_empty() {
            return true;
        }
        let Some(obj) = cur.as_object() else {
            return true;
        };
        for union in ["oneOf", "anyOf"] {
            if let Some(arr) = obj.get(union).and_then(Value::as_array) {
                return arr.iter().any(|branch| walk(branch, segs));
            }
        }
        if let Some(Value::Array(types)) = obj.get("type") {
            return types.iter().any(|cand| {
                let mut cloned = obj.clone();
                cloned.insert("type".into(), cand.clone());
                walk(&Value::Object(cloned), segs)
            });
        }
        let token = segs[0].replace("~1", "/").replace("~0", "~");
        let rest = &segs[1..];
        match obj.get("type").and_then(Value::as_str) {
            Some("object") => {
                if let Some(prop) = obj
                    .get("properties")
                    .and_then(Value::as_object)
                    .and_then(|p| p.get(&token))
                {
                    walk(prop, rest)
                } else {
                    obj.get("additionalProperties") != Some(&Value::Bool(false))
                }
            }
            Some("array") => {
                let is_idx = token == "0"
                    || (!token.is_empty()
                        && !token.starts_with('0')
                        && token.bytes().all(|b| b.is_ascii_digit()));
                if !is_idx {
                    return false;
                }
                match obj.get("items") {
                    Some(items) if items.is_object() => walk(items, rest),
                    _ => true,
                }
            }
            None => true,
            _ => false,
        }
    }

    walk(schema, &segs)
}

struct ClosureSummary {
    resources: HashMap<String, HashSet<String>>,
    result_schemas: HashMap<String, Value>,
    has_plain_prompt: bool,
}

fn summarize_closure(
    closure: &HashSet<String>,
    meta_cache: &HashMap<String, Option<ParsedPromptMeta>>,
) -> ClosureSummary {
    let mut resources: HashMap<String, HashSet<String>> = HashMap::new();
    let mut result_schemas: HashMap<String, Value> = HashMap::new();
    let mut has_plain_prompt = false;

    let mut add_res = |key: String, access: Option<&str>, rschema: Option<&Value>| {
        if key.is_empty() {
            return;
        }
        let set = resources.entry(key.clone()).or_default();
        if let Some(a) = access.filter(|s| !s.is_empty()) {
            set.insert(a.to_string());
        }
        if let Some(rs) = rschema.filter(|v| v.is_object()) {
            result_schemas.entry(key).or_insert_with(|| rs.clone());
        }
    };

    for p in closure {
        let Some(Some(meta)) = meta_cache.get(p) else {
            continue;
        };
        if !meta.has_embedded_interface {
            has_plain_prompt = true;
        }
        if let Some(arr) = meta
            .iface
            .as_ref()
            .and_then(|i| i.get("resources"))
            .and_then(Value::as_array)
        {
            for res in arr {
                let Some(robj) = res.as_object() else {
                    continue;
                };
                if robj.get("kind").and_then(Value::as_str) == Some("port") {
                    if let (Some(rname), Some(ops)) = (
                        robj.get("name").and_then(Value::as_str),
                        robj.get("operations").and_then(Value::as_array),
                    ) {
                        for op in ops {
                            if let Some(oname) = op
                                .get("name")
                                .and_then(Value::as_str)
                                .filter(|s| !s.is_empty())
                            {
                                let access = op
                                    .get("access")
                                    .and_then(Value::as_str)
                                    .or_else(|| robj.get("access").and_then(Value::as_str));
                                let rs =
                                    op.get("result_schema").or_else(|| op.get("output_schema"));
                                add_res(format!("{rname}.{oname}"), access, rs);
                            }
                        }
                    }
                } else if let Some(op_name) = robj.get("operation").and_then(Value::as_str) {
                    let access = robj.get("access").and_then(Value::as_str);
                    let rs = robj
                        .get("result_schema")
                        .or_else(|| robj.get("output_schema"));
                    add_res(op_name.to_string(), access, rs);
                }
            }
        }
    }

    ClosureSummary {
        resources,
        result_schemas,
        has_plain_prompt,
    }
}

pub struct ScenarioLintCtx<'a, FRead, FClosure> {
    pub files: &'a [String],
    pub policy: &'a WorkspacePolicy,
    pub prompt_filter: Option<&'a HashSet<String>>,
    pub scenario_filter: Option<&'a HashSet<String>>,
    pub test_filter: Option<&'a HashSet<String>>,
    pub include_short_diagnostics: bool,
    pub visible_prompt_set: &'a HashSet<String>,
    pub discovered: &'a DiscoveredMapsAndTests,
    pub read_file: FRead,
    pub meta_cache: &'a HashMap<String, Option<ParsedPromptMeta>>,
    pub collect_closure: FClosure,
}

pub fn lint_scenario_files<FRead, FClosure>(
    mut ctx: ScenarioLintCtx<'_, FRead, FClosure>,
    warnings: &mut Vec<(String, String)>,
) where
    FRead: FnMut(&str) -> Result<String, String>,
    FClosure: FnMut(&str) -> HashSet<String>,
{
    let mut story_path_by_stem: HashMap<String, String> = HashMap::new();
    for p in ctx.files {
        if !p.ends_with(".md") {
            continue;
        }
        let parts: Vec<&str> = p.split('/').collect();
        let Some(&base) = parts.last() else { continue };
        if base.eq_ignore_ascii_case("plan.md") || base.eq_ignore_ascii_case("readme.md") {
            continue;
        }
        if !parts[..parts.len() - 1].contains(&"user_stories") {
            continue;
        }
        let stem = &base[..base.len() - 3];
        story_path_by_stem
            .entry(stem.to_string())
            .or_insert_with(|| p.clone());
    }

    let mut checkable_scenario_entries: HashSet<String> = HashSet::new();

    for test_file in ctx.discovered.test_json_paths() {
        let in_scenario_scope = ctx.scenario_filter.is_none_or(|f| f.contains(test_file));
        let is_fixture = is_fixture_path(test_file);
        let file_name = test_file.rsplit('/').next().unwrap_or(test_file);
        let base_stem = file_name.strip_suffix(".json").unwrap_or(file_name);
        let primary_stem = base_stem.split('.').next().unwrap_or(base_stem);
        let is_cases_json = base_stem == "cases" || base_stem.ends_with("-cases");
        let paired_story_path = if !is_fixture && !is_cases_json {
            story_path_by_stem
                .get(base_stem)
                .or_else(|| story_path_by_stem.get(primary_stem))
                .cloned()
        } else {
            None
        };
        let paired_with_story = paired_story_path.is_some();

        let Ok(mut doc) = (ctx.read_file)(test_file)
            .and_then(|s| serde_json::from_str::<Value>(&s).map_err(|e| e.to_string()))
        else {
            if in_scenario_scope
                && paired_with_story
                && (ctx.scenario_filter.is_some() || ctx.prompt_filter.is_none())
            {
                warnings.push((
                    format!("{test_file}\0testjson"),
                    format!("Warning: {test_file}: scenario test file is not valid JSON; fix JSON syntax (omit \"schema_version\" for compact scenario JSON or set \"schema_version\": \"prompt-runtime.program-scenario.v1\")."),
                ));
            }
            continue;
        };
        let is_native_case = is_cases_json
            || doc.get("cases").is_some_and(Value::is_array)
            || doc
                .get("schema_version")
                .and_then(Value::as_str)
                .is_some_and(|s| s.starts_with("pdd.native-cases."));

        let is_candidate_short = !is_fixture
            && !is_native_case
            && doc.as_object().is_some_and(|o| {
                paired_with_story
                    || o.get("story_path").is_some_and(Value::is_string)
                    || o.get("schema_version").and_then(Value::as_str)
                        == Some(SHORT_SCENARIO_SCHEMA)
                    || o.get("entry_path").is_some_and(Value::is_string)
                    || o.get("entry_paths").is_some_and(|ep| {
                        ep.is_string()
                            || ep.as_array().is_some_and(|a| {
                                a.iter().any(|x| x.as_str().is_some_and(|s| !s.is_empty()))
                            })
                    })
                    || o.get("steps")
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
                        })
            });

        let mut short_compile_handled = false;
        if is_candidate_short && needs_scenario_compile(&doc) {
            short_compile_handled = is_short_scenario_doc(&doc);
            let target_story = doc
                .get("story_path")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from)
                .or_else(|| paired_story_path.clone());
            let story_source = target_story.as_deref().and_then(|sp| {
                if ctx.policy.allows(sp) {
                    (ctx.read_file)(sp).ok()
                } else {
                    None
                }
            });
            let compiled = compile_scenario(
                &doc,
                test_file,
                paired_story_path.as_deref(),
                story_source.as_deref(),
            );
            let short_prompt_match = ctx.prompt_filter.is_some_and(|pf| {
                !pf.is_empty()
                    && (doc
                        .get("entry_path")
                        .and_then(Value::as_str)
                        .is_some_and(|e| pf.contains(e))
                        || doc
                            .get("entry_paths")
                            .and_then(Value::as_str)
                            .is_some_and(|e| pf.contains(e))
                        || doc
                            .get("entry_paths")
                            .and_then(Value::as_array)
                            .is_some_and(|a| {
                                a.iter().filter_map(Value::as_str).any(|e| pf.contains(e))
                            })
                        || doc
                            .get("steps")
                            .and_then(Value::as_array)
                            .is_some_and(|steps| {
                                steps.iter().any(|s| {
                                    s.get("entry_path")
                                        .and_then(Value::as_str)
                                        .is_some_and(|e| pf.contains(e))
                                        || s.get("call")
                                            .and_then(Value::as_str)
                                            .and_then(|c| c.split_once(':'))
                                            .is_some_and(|(p, _)| !p.is_empty() && pf.contains(p))
                                })
                            }))
            });
            let short_test_match = ctx.test_filter.is_some_and(|tf| {
                !tf.is_empty()
                    && (tf.contains(test_file)
                        || paired_story_path
                            .as_deref()
                            .is_some_and(|sp| tf.contains(sp))
                        || doc
                            .get("story_path")
                            .and_then(Value::as_str)
                            .is_some_and(|sp| tf.contains(sp)))
            });
            let has_any_filter = ctx.prompt_filter.is_some() || ctx.test_filter.is_some();
            let matches_short_filter = if ctx.scenario_filter.is_some() {
                in_scenario_scope
            } else {
                !has_any_filter || short_test_match || short_prompt_match
            };

            if let Some(refusal) = compiled.refusal() {
                if ctx.include_short_diagnostics && matches_short_filter {
                    let loc = if refusal.section().is_empty() {
                        String::new()
                    } else {
                        format!(" ({})", refusal.section())
                    };
                    let text = format!(
                        "Warning: {test_file}{loc}: compact scenario compile failed [{}]: {}",
                        refusal.code(),
                        refusal.message()
                    );
                    warnings.push((
                        format!("{test_file}\0shortrefusal\0{}", refusal.code()),
                        text,
                    ));
                }
            } else {
                if ctx.include_short_diagnostics && matches_short_filter {
                    for w in compiled.warnings() {
                        let msg = w.message().trim();
                        if !msg.is_empty() {
                            warnings
                                .push((format!("{test_file}\0shortwarn\0{msg}"), msg.to_string()));
                        }
                    }
                }
                doc = compiled.doc().clone();
            }
        }

        let looks_like_scenario = !is_fixture
            && !is_native_case
            && doc.as_object().is_some_and(|o| {
                paired_with_story
                    || o.get("story_path").is_some_and(Value::is_string)
                    || o.get("steps")
                        .and_then(Value::as_array)
                        .is_some_and(|steps| {
                            steps.iter().any(|s| {
                                s.as_object().is_some_and(|so| {
                                    (so.get("entry_path").is_some_and(Value::is_string)
                                        || so.get("operation").is_some_and(Value::is_string))
                                        && so.get("checks").is_some_and(Value::is_array)
                                })
                            })
                        })
            });

        if in_scenario_scope
            && looks_like_scenario
            && !short_compile_handled
            && doc.get("schema_version").and_then(Value::as_str) != Some(V1_SCENARIO_SCHEMA)
        {
            let matches_filter = if ctx.scenario_filter.is_some() {
                true
            } else {
                ctx.prompt_filter.is_none_or(|pf| {
                    doc.get("steps")
                        .and_then(Value::as_array)
                        .is_some_and(|steps| {
                            steps.iter().any(|s| {
                                s.get("entry_path")
                                    .and_then(Value::as_str)
                                    .is_some_and(|e| pf.contains(e))
                            })
                        })
                })
            };
            if matches_filter {
                let sv_json = doc
                    .get("schema_version")
                    .map(|v| serde_json::to_string(v).unwrap_or_else(|_| "null".to_string()))
                    .unwrap_or_else(|| "null".to_string());
                warnings.push((
                    format!("{test_file}\0testschema"),
                    format!("Warning: {test_file}: scenario schema_version {sv_json} is invalid; omit \"schema_version\" for compact scenario JSON or set \"schema_version\": \"prompt-runtime.program-scenario.v1\"."),
                ));
            }
        }

        if is_fixture
            || is_native_case
            || doc.get("schema_version").and_then(Value::as_str) != Some(V1_SCENARIO_SCHEMA)
        {
            continue;
        }
        let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
            continue;
        };

        if let Some(app_maps) = doc.get("app_maps").and_then(Value::as_array) {
            for map_cand in app_maps.iter().filter_map(Value::as_str) {
                let norm = map_cand
                    .trim()
                    .strip_prefix("./")
                    .unwrap_or(map_cand.trim());
                let Some(map_doc) = ctx.discovered.parsed_app_maps().get(norm) else {
                    continue;
                };
                if let Some(screens) = map_doc.get("screens").and_then(Value::as_array) {
                    for s in screens {
                        if let Some(pp) = s.get("prompt_path").and_then(Value::as_str) {
                            if ctx.visible_prompt_set.contains(pp)
                                && !ctx
                                    .meta_cache
                                    .get(pp)
                                    .and_then(Option::as_ref)
                                    .is_some_and(|m| m.is_native_only)
                            {
                                checkable_scenario_entries.insert(pp.to_string());
                            }
                        }
                    }
                }
                for key in ["handlers", "timers"] {
                    if let Some(arr) = map_doc.get(key).and_then(Value::as_array) {
                        for item in arr {
                            if let Some(pp) = item
                                .get("handler")
                                .and_then(|h| h.get("prompt_path"))
                                .and_then(Value::as_str)
                            {
                                if ctx.visible_prompt_set.contains(pp)
                                    && !ctx
                                        .meta_cache
                                        .get(pp)
                                        .and_then(Option::as_ref)
                                        .is_some_and(|m| m.is_native_only)
                                {
                                    checkable_scenario_entries.insert(pp.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }

        let in_repo_steps: Vec<&str> = steps
            .iter()
            .filter_map(|s| s.get("entry_path").and_then(Value::as_str))
            .filter(|ep| ctx.visible_prompt_set.contains(*ep))
            .collect();
        for &ep in &in_repo_steps {
            if !ctx
                .meta_cache
                .get(ep)
                .and_then(Option::as_ref)
                .is_some_and(|m| m.is_native_only)
            {
                checkable_scenario_entries.insert(ep.to_string());
            }
        }
        if !in_scenario_scope || in_repo_steps.is_empty() {
            continue;
        }

        let mut step_closures: HashMap<String, HashSet<String>> = HashMap::new();
        let mut all_closure_prompts: HashSet<String> = HashSet::new();
        for &ep in &in_repo_steps {
            let closure = step_closures
                .entry(ep.to_string())
                .or_insert_with(|| (ctx.collect_closure)(ep));
            all_closure_prompts.extend(closure.iter().cloned());
        }
        if ctx.scenario_filter.is_none() {
            if let Some(pf) = ctx.prompt_filter {
                if !all_closure_prompts.iter().any(|p| pf.contains(p)) {
                    continue;
                }
            }
        }

        let (world_resolvable, resolved_world) =
            resolve_initial_world(test_file, doc.get("initial_world"), &mut ctx.read_file);
        let criteria_by_id: HashMap<String, String> = doc
            .get("criteria")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|c| {
                        let id = c.get("id").and_then(Value::as_str)?;
                        let text = c.get("text").and_then(Value::as_str).unwrap_or("");
                        Some((id.to_string(), text.to_string()))
                    })
                    .collect()
            })
            .unwrap_or_default();

        let whole_summary = summarize_closure(&all_closure_prompts, ctx.meta_cache);
        if let Some(sim_map) = doc.get("simulation").and_then(Value::as_object) {
            for (op_key, raw_sim) in sim_map {
                if !port_op_re().is_match(op_key) {
                    if whole_summary.has_plain_prompt {
                        warnings.push((
                            format!("{test_file}\0simfmt\0{op_key}"),
                            format!("Warning: {test_file}: simulation key \"{op_key}\" must have <port>.<operation> form"),
                        ));
                    }
                    continue;
                }

                let sim_binding = raw_sim
                    .get("binding")
                    .filter(|v| v.is_object())
                    .unwrap_or(raw_sim);
                if let Some(rvp) = sim_binding
                    .get("result_value_pointer")
                    .and_then(Value::as_str)
                {
                    if let Some(r_schema) = whole_summary.result_schemas.get(op_key) {
                        if !schema_allows_pointer(r_schema, rvp) {
                            warnings.push((
                                format!("{test_file}\0simrvpschema\0{op_key}"),
                                format!("Warning: {test_file}: simulation \"{op_key}\" result_value_pointer \"{rvp}\" is excluded by \"{op_key}\" result_schema (impossible-result-value-pointer)"),
                            ));
                        }
                    }
                    if !rvp.is_empty() {
                        if let Some(tpl) = sim_binding
                            .as_object()
                            .and_then(|o| o.get("result_template"))
                        {
                            if !has_pointer(Some(tpl), rvp) {
                                warnings.push((
                                    format!("{test_file}\0simrvptpl\0{op_key}"),
                                    format!("Warning: {test_file}: simulation \"{op_key}\" result_template is missing result_value_pointer \"{rvp}\" (missing-result-placeholder)"),
                                ));
                            }
                        }
                    }
                }
            }
        }

        for (idx, step) in steps.iter().enumerate() {
            let Some(overrides) = step
                .get("simulation_overrides")
                .filter(|v| v.is_object() || v.is_array())
            else {
                continue;
            };
            let Some(ep) = step
                .get("entry_path")
                .and_then(Value::as_str)
                .filter(|p| ctx.visible_prompt_set.contains(*p))
            else {
                continue;
            };
            let step_label = step
                .get("step_id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from)
                .unwrap_or_else(|| format!("steps[{idx}]"));
            let closure = step_closures
                .get(ep)
                .cloned()
                .unwrap_or_else(|| (ctx.collect_closure)(ep));
            let summary = summarize_closure(&closure, ctx.meta_cache);
            let checked_ids: HashSet<&str> = step
                .get("checks")
                .and_then(Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter_map(|ch| ch.get("criterion_id").and_then(Value::as_str))
                        .filter(|s| !s.is_empty())
                        .collect()
                })
                .unwrap_or_default();

            let mut entries: Vec<(&str, &Value, &str, &str, String)> = Vec::new();
            match overrides {
                Value::Array(arr) => {
                    for (row_idx, row) in arr.iter().enumerate() {
                        if !row.is_object() {
                            continue;
                        }
                        let op_key = row.get("operation").and_then(Value::as_str).unwrap_or("");
                        let binding = row.get("binding").filter(|v| v.is_object()).unwrap_or(row);
                        let cid = row
                            .get("criterion_id")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let fq = row
                            .get("failure_quote")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        entries.push((op_key, binding, cid, fq, row_idx.to_string()));
                    }
                }
                Value::Object(map) => {
                    warnings.push((
                        format!("{test_file}\0ovshape\0{step_label}"),
                        format!("Warning: {test_file} ({step_label}): simulation_overrides should be an array of {{operation, criterion_id, failure_quote, reason, binding}} objects"),
                    ));
                    for (op_key, val) in map {
                        let binding = val.get("binding").filter(|v| v.is_object()).unwrap_or(val);
                        let cid = val
                            .get("criterion_id")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let fq = val
                            .get("failure_quote")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        entries.push((op_key.as_str(), binding, cid, fq, op_key.clone()));
                    }
                }
                _ => {}
            }

            for (op_key, binding, cid, fquote, row_key) in entries {
                if !port_op_re().is_match(op_key) {
                    warnings.push((
                        format!("{test_file}\0ovfmt\0{step_label}\0{row_key}"),
                        format!("Warning: {test_file} ({step_label}): simulation_overrides operation \"{op_key}\" must have <port>.<operation> form"),
                    ));
                    continue;
                }
                match summary.resources.get(op_key) {
                    None => {
                        if !summary.has_plain_prompt {
                            warnings.push((
                                format!("{test_file}\0ovres\0{step_label}\0{row_key}"),
                                format!("Warning: {test_file} ({step_label}): simulation_overrides port \"{op_key}\" is not declared in reachable Runtime interface resources for {ep}"),
                            ));
                        }
                    }
                    Some(declared) => {
                        if binding.get("action").and_then(Value::as_str) == Some("port.write")
                            && !declared.contains("read")
                            && !declared.contains("write")
                            && !declared.contains("read_write")
                        {
                            warnings.push((
                                format!("{test_file}\0ovacc\0{step_label}\0{row_key}"),
                                format!("Warning: {test_file} ({step_label}): port.write simulation_overrides on \"{op_key}\" requires read or write port access in reachable Runtime interface resources"),
                            ));
                        }
                    }
                }
                if binding.get("action").and_then(Value::as_str) == Some("port.write") {
                    if let Some(wp) = binding.get("world_pointer").and_then(Value::as_str) {
                        if world_resolvable && !has_pointer(resolved_world.as_ref(), wp) {
                            warnings.push((
                                format!("{test_file}\0ovwp\0{step_label}\0{row_key}"),
                                format!("Warning: {test_file} ({step_label}): simulation_overrides \"{op_key}\" world_pointer \"{wp}\" is missing from initial_world"),
                            ));
                        }
                    }
                }
                if let Some(ov_rvp) = binding.get("result_value_pointer").and_then(Value::as_str) {
                    if let Some(ov_schema) = summary.result_schemas.get(op_key) {
                        if !schema_allows_pointer(ov_schema, ov_rvp) {
                            warnings.push((
                                format!("{test_file}\0ovrvpschema\0{step_label}\0{row_key}"),
                                format!("Warning: {test_file} ({step_label}): simulation_overrides \"{op_key}\" result_value_pointer \"{ov_rvp}\" is excluded by \"{op_key}\" result_schema (impossible-result-value-pointer)"),
                            ));
                        }
                    }
                    if !ov_rvp.is_empty() {
                        if let Some(tpl) =
                            binding.as_object().and_then(|o| o.get("result_template"))
                        {
                            if !has_pointer(Some(tpl), ov_rvp) {
                                warnings.push((
                                    format!("{test_file}\0ovrvptpl\0{step_label}\0{row_key}"),
                                    format!("Warning: {test_file} ({step_label}): simulation_overrides \"{op_key}\" result_template is missing result_value_pointer \"{ov_rvp}\" (missing-result-placeholder)"),
                                ));
                            }
                        }
                    }
                }
                if cid.is_empty() || !checked_ids.contains(cid) {
                    warnings.push((
                        format!("{test_file}\0ovcid\0{step_label}\0{row_key}"),
                        format!("Warning: {test_file} ({step_label}): simulation_overrides \"{op_key}\" criterion_id \"{cid}\" is not checked by step {step_label}"),
                    ));
                } else if !fquote.trim().is_empty()
                    && !criteria_by_id
                        .get(cid)
                        .is_some_and(|txt| txt.contains(fquote))
                {
                    warnings.push((
                        format!("{test_file}\0ovfq\0{step_label}\0{row_key}"),
                        format!("Warning: {test_file} ({step_label}): simulation_overrides \"{op_key}\" failure_quote \"{fquote}\" is absent from criterion {cid}"),
                    ));
                }
            }
        }
    }

    let mut story_reachable: BTreeSet<String> = BTreeSet::new();
    for entry in &checkable_scenario_entries {
        let closure = (ctx.collect_closure)(entry);
        if ctx
            .prompt_filter
            .is_some_and(|pf| !closure.iter().any(|p| pf.contains(p)))
        {
            continue;
        }
        story_reachable.extend(closure);
    }
    for prompt in story_reachable {
        if ctx.prompt_filter.is_some_and(|pf| !pf.contains(&prompt)) {
            continue;
        }
        let Some(meta) = ctx.meta_cache.get(&prompt).and_then(Option::as_ref) else {
            continue;
        };
        if meta.is_native_only || (meta.has_embedded_interface && !meta.has_frontmatter) {
            continue;
        }
        for dep in (ctx.collect_closure)(&prompt) {
            if dep == prompt {
                continue;
            }
            if ctx
                .meta_cache
                .get(&dep)
                .and_then(Option::as_ref)
                .is_some_and(|m| m.is_native_only)
            {
                warnings.push((
                    format!("{prompt}\0native\0{dep}"),
                    format!("Warning: {prompt}: checkable prompt links kind: native-only prompt {dep} (invert the dependency and inject a <port>.<op> port so Story checks do not skip)"),
                ));
            }
        }
    }
}

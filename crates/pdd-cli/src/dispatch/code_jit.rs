// Prompt: prompts/cli/code-space-jit-router.prompt.md

use super::RunCliOptions;
use crate::parser::ParsedPlan;
use pdd_core::{
    code_jit::{
        reverse_sync::{Edit, History, Phase},
        *,
    },
    discovery::{
        discover_project, extract_prose_operations, select_tests, DiscoveredProject, MatchedTest,
    },
    project_entry::resolve_project_entry_in_dir,
    verification_records::scenario_prompts,
};
use pdd_infra::git::git_root;
use pdd_runtime::{
    code_jit::*,
    compiled_test::{
        binding::{load_code_config, resolve_code_binding, validate_command_spec, CodeConfig},
        exact_json::ExactValue,
    },
    run_call_captured_with_world, run_compiled_test_captured, run_compiled_test_with_verbose,
    CallRequest,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet, VecDeque},
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
};

fn command(v: &Value) -> io::Result<Vec<String>> {
    validate_command_spec(v, false).map_err(io::Error::other)
}

fn is_interpret_only(v: &Value) -> bool {
    v["interpret_only"] == true || v["kind"] == "interpret-only"
}

fn is_jit_target(v: &Value) -> bool {
    v.get("start").is_some() || is_interpret_only(v)
}

fn binding(v: &Value) -> io::Result<Binding> {
    let start = v
        .get("start")
        .ok_or_else(|| io::Error::other("missing-binding"))?;
    Ok(Binding {
        kind: v["kind"].as_str().unwrap_or("cli").into(),
        start: command(start)?,
        build: v.get("build").map(command).transpose()?.unwrap_or_default(),
        env: match v.get("env") {
            Some(e) if e.is_array() => serde_json::from_value(e.clone())?,
            _ => vec![],
        },
    })
}

fn surface(plan: &ParsedPlan) -> &'static str {
    let has = |s: &str| plan.options.contains_key(s);
    match plan.local.as_str() {
        "runtime-check" => "test",
        "mcp" => "mcp",
        _ if has("--call") => "--call",
        _ if has("--shell") => "--cli --shell",
        _ if has("--cli") => "--cli",
        _ if has("--serve") => "--serve",
        _ if has("--page") => "--page",
        _ => match plan.operands.first().map(String::as_str) {
            Some(".") | None => "pdd .",
            Some(p) if p.ends_with(".prompt.md") => "prompt",
            _ => "story",
        },
    }
}

fn is_root_journey_story(story_path: Option<&str>) -> bool {
    let Some(sp) = story_path else {
        return false;
    };
    let Some(rest) = sp.strip_prefix("user_stories/journeys/") else {
        return false;
    };
    rest.ends_with(".md") && !rest.contains('/')
}

/// Mirror `selectJourneys` from `@promptdriven/runtime-client/src/runtime/product-composition.mjs`.
/// Returns `None` when the selector is empty, invalid, or ambiguous so the hosted runner
/// reports its standard exit-2 diagnostic without falsely checking unrelated Stories.
fn select_journey_tests<'a>(
    tests: &'a [MatchedTest],
    operands: &[String],
) -> Option<Vec<&'a MatchedTest>> {
    if operands.len() > 1 {
        return None;
    }
    let candidates: Vec<&MatchedTest> = tests
        .iter()
        .filter(|t| is_root_journey_story(t.story_path()))
        .collect();
    if operands.is_empty() {
        return (!candidates.is_empty()).then_some(candidates);
    }
    let selector = operands[0].as_str();
    let exact: Vec<&MatchedTest> = candidates
        .iter()
        .copied()
        .filter(|t| t.path() == selector || t.story_path() == Some(selector))
        .collect();
    let matches = if !exact.is_empty() {
        exact
    } else {
        let prefix_dash = format!("{selector}-");
        let prefix_dot = format!("{selector}.");
        candidates
            .iter()
            .copied()
            .filter(|t| {
                t.story_path()
                    .and_then(|sp| sp.strip_prefix("user_stories/journeys/"))
                    .and_then(|rest| rest.strip_suffix(".md"))
                    .is_some_and(|name| {
                        name == selector
                            || name.starts_with(&prefix_dash)
                            || name.starts_with(&prefix_dot)
                    })
            })
            .collect()
    };
    let unique_stories: BTreeSet<&str> = matches.iter().filter_map(|t| t.story_path()).collect();
    if unique_stories.len() != 1 {
        return None;
    }
    Some(matches)
}

fn read_regular_json(path: &Path, limit: u64) -> Option<Value> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.file_type().is_file() || meta.len() > limit {
        return None;
    }
    let text = fs::read_to_string(path).ok()?;
    serde_json::from_str(&text).ok()
}

/// Read the runtime client's `--lf` last-failed Story set when the local test cache
/// is valid and consistent with the repo's cache binding and invalidation markers.
fn load_last_failed_stories(
    root: &Path,
    env: &BTreeMap<String, String>,
) -> Option<BTreeSet<String>> {
    const MAX_CACHE_BYTES: u64 = 1024 * 1024;
    let cache_dir = root.join(".pdd").join("cache").join("test");
    let stories_doc = read_regular_json(&cache_dir.join("stories.json"), MAX_CACHE_BYTES)?;
    let failed_doc = read_regular_json(&cache_dir.join("lastfailed.json"), MAX_CACHE_BYTES)?;
    if stories_doc.get("schema_version").and_then(Value::as_u64) != Some(1)
        || failed_doc.get("schema_version").and_then(Value::as_u64) != Some(1)
    {
        return None;
    }
    let epoch = stories_doc.get("epoch").and_then(Value::as_str)?;
    if failed_doc.get("epoch").and_then(Value::as_str) != Some(epoch) {
        return None;
    }
    let generation = stories_doc.get("generation").and_then(Value::as_u64)?;
    if failed_doc.get("generation").and_then(Value::as_u64) != Some(generation) {
        return None;
    }
    let state_dir = env
        .get("PDD_STATE_DIR")
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            env.get("HOME")
                .filter(|s| !s.trim().is_empty())
                .map(|h| PathBuf::from(h).join(".pdd").join("runtime"))
        });
    if let Some(state_root) = state_dir {
        let canonical = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        let repo_key = hex::encode(Sha256::digest(canonical.to_string_lossy().as_bytes()));
        let marker_dir = state_root.join("test-cache-invalidations").join(&repo_key);
        if marker_dir.is_dir()
            && fs::read_dir(&marker_dir)
                .ok()
                .is_some_and(|mut it| it.next().is_some())
        {
            return None;
        }
        let binding_path = state_root
            .join("test-cache-bindings")
            .join(format!("{repo_key}.json"));
        if binding_path.exists() {
            let binding = read_regular_json(&binding_path, 1024)?;
            if binding.get("schema_version").and_then(Value::as_u64) != Some(1)
                || binding.get("epoch").and_then(Value::as_str) != Some(epoch)
            {
                return None;
            }
        }
    }
    let stories_map = stories_doc.get("stories")?.as_object()?;
    let failed_map = failed_doc.get("stories")?.as_object()?;
    let mut out = BTreeSet::new();
    for (story_path, flag) in failed_map {
        if flag.as_bool() != Some(true) {
            return None;
        }
        if stories_map
            .get(story_path)
            .and_then(|row| row.get("outcome"))
            .and_then(Value::as_str)
            != Some("failed")
        {
            return None;
        }
        out.insert(story_path.clone());
    }
    Some(out)
}

fn selected_step_owners(test: &MatchedTest, step_ids: &BTreeSet<String>) -> BTreeSet<String> {
    let mut owners = BTreeSet::new();
    let Some(doc) = test.doc() else {
        return owners;
    };
    let default_entry = doc.get("entry_path").and_then(Value::as_str).unwrap_or("");
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return owners;
    };
    for (index, step) in steps.iter().enumerate() {
        let id = step
            .get("step_id")
            .or_else(|| step.get("id"))
            .and_then(Value::as_str)
            .map(String::from)
            .unwrap_or_else(|| format!("step-{}", index + 1));
        if step_ids.contains(&id) {
            let owner = step
                .get("entry_path")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .unwrap_or(default_entry);
            if !owner.is_empty() {
                owners.insert(owner.to_owned());
            }
        }
    }
    owners
}

fn story_has_prompt_only_step_for_owner(test: &MatchedTest, target_owner: &str) -> bool {
    let prompt_only: HashSet<&str> = test
        .prompt_only_steps()
        .iter()
        .map(String::as_str)
        .collect();
    if prompt_only.is_empty() {
        return false;
    }
    if let Some(doc) = test.doc() {
        let default_entry = doc.get("entry_path").and_then(Value::as_str).unwrap_or("");
        if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
            if !steps.is_empty() {
                return steps.iter().enumerate().any(|(index, step)| {
                    let id = step
                        .get("step_id")
                        .or_else(|| step.get("id"))
                        .and_then(Value::as_str)
                        .map(String::from)
                        .unwrap_or_else(|| format!("step-{}", index + 1));
                    let owner = step
                        .get("entry_path")
                        .and_then(Value::as_str)
                        .filter(|s| !s.trim().is_empty())
                        .unwrap_or(default_entry);
                    owner == target_owner && prompt_only.contains(id.as_str())
                });
            }
        }
    }
    true
}

fn story_has_legacy_code_binding(case: &MatchedTest, legacy_config: &CodeConfig) -> bool {
    let owners = scenario_prompts(case);
    if owners.is_empty() {
        return false;
    }
    let doc_impl = case
        .doc()
        .and_then(|d| d.get("interface"))
        .and_then(Value::as_object)
        .filter(|m| m.get("implementation").is_some_and(|v| !v.is_null()));
    owners.iter().all(|owner| {
        let resolved = resolve_code_binding(owner, doc_impl, legacy_config);
        resolved.binding.is_some()
    })
}

fn redact_str_secrets(s: &str, secrets: &[String]) -> String {
    let mut out = s.to_owned();
    for sec in secrets {
        if !sec.is_empty() && out.contains(sec.as_str()) {
            out = out.replace(sec.as_str(), "[REDACTED]");
        }
    }
    out
}

fn number_matches_secret(n: &serde_json::Number, sec: &str) -> bool {
    if sec.is_empty() {
        return false;
    }
    let rendered = n.to_string();
    if rendered == sec || (sec.len() >= 4 && rendered.contains(sec)) {
        return true;
    }
    let trimmed = sec.trim();
    if let Ok(sec_i) = trimmed.parse::<i128>() {
        if n.as_i64().map(i128::from) == Some(sec_i) {
            return true;
        }
    }
    if let Ok(sec_u) = trimmed.parse::<u128>() {
        if n.as_u64().map(u128::from) == Some(sec_u) {
            return true;
        }
    }
    if trimmed.contains('.') {
        if let (Ok(sec_f), Some(nf)) = (trimmed.parse::<f64>(), n.as_f64()) {
            if sec_f.is_finite() && nf == sec_f {
                return true;
            }
        }
    }
    false
}

fn redact_json_secrets(val: &mut Value, secrets: &[String]) {
    if secrets.is_empty() {
        return;
    }
    match val {
        Value::String(s) => {
            *s = redact_str_secrets(s, secrets);
        }
        Value::Bool(b) => {
            let rendered = if *b { "true" } else { "false" };
            if secrets
                .iter()
                .any(|sec| !sec.is_empty() && sec.eq_ignore_ascii_case(rendered))
            {
                *val = Value::String("[REDACTED]".into());
            }
        }
        Value::Number(n) => {
            if secrets.iter().any(|sec| number_matches_secret(n, sec)) {
                *val = Value::String("[REDACTED]".into());
            }
        }
        Value::Array(items) => {
            for item in items {
                redact_json_secrets(item, secrets);
            }
        }
        Value::Object(map) => {
            let keys: Vec<String> = map.keys().cloned().collect();
            for k in keys {
                if let Some(mut v) = map.remove(&k) {
                    redact_json_secrets(&mut v, secrets);
                    let new_k = redact_str_secrets(&k, secrets);
                    map.insert(new_k, v);
                }
            }
        }
        _ => {}
    }
}

fn json_contains_secret(val: &Value, secrets: &[String]) -> bool {
    if secrets.is_empty() {
        return false;
    }
    match val {
        Value::String(s) => secrets.iter().any(|sec| !sec.is_empty() && s.contains(sec)),
        Value::Bool(b) => {
            let rendered = if *b { "true" } else { "false" };
            secrets
                .iter()
                .any(|sec| !sec.is_empty() && sec.eq_ignore_ascii_case(rendered))
        }
        Value::Number(n) => secrets.iter().any(|sec| number_matches_secret(n, sec)),
        Value::Array(arr) => arr.iter().any(|item| json_contains_secret(item, secrets)),
        Value::Object(map) => map.iter().any(|(k, v)| {
            secrets.iter().any(|sec| !sec.is_empty() && k.contains(sec))
                || json_contains_secret(v, secrets)
        }),
        _ => false,
    }
}

fn story_is_purely_local_for_targets(
    test: &MatchedTest,
    targets: &serde_json::Map<String, Value>,
) -> bool {
    if !test.prompt_only_steps().is_empty() {
        return false;
    }
    let owners = scenario_prompts(test);
    !owners.is_empty()
        && owners.iter().all(|o| {
            targets
                .get(o)
                .is_some_and(|v| v.get("start").is_some() && !is_interpret_only(v))
        })
}

fn story_step_split(test: &MatchedTest, local: &BTreeMap<String, Required>) -> (bool, bool) {
    let prompt_only: HashSet<&str> = test
        .prompt_only_steps()
        .iter()
        .map(String::as_str)
        .collect();
    if let Some(doc) = test.doc() {
        let default_entry = doc.get("entry_path").and_then(Value::as_str).unwrap_or("");
        if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
            if !steps.is_empty() {
                let mut has_local = false;
                let mut has_hosted = false;
                for (index, step) in steps.iter().enumerate() {
                    let id = step
                        .get("step_id")
                        .or_else(|| step.get("id"))
                        .and_then(Value::as_str)
                        .map(String::from)
                        .unwrap_or_else(|| format!("step-{}", index + 1));
                    let owner = step
                        .get("entry_path")
                        .and_then(Value::as_str)
                        .filter(|s| !s.trim().is_empty())
                        .unwrap_or(default_entry);
                    if !owner.is_empty()
                        && local.contains_key(owner)
                        && !prompt_only.contains(id.as_str())
                    {
                        has_local = true;
                    } else {
                        has_hosted = true;
                    }
                }
                return (has_local, has_hosted);
            }
        }
    }
    let owners = scenario_prompts(test);
    let has_local = owners.iter().any(|o| local.contains_key(o));
    let has_hosted = !prompt_only.is_empty() || owners.iter().any(|o| !local.contains_key(o));
    (has_local, has_hosted)
}

fn parse_hosted_call_outcome(
    exit_code: i32,
    stdout: Option<String>,
) -> io::Result<HostedStepOutcome> {
    let raw = stdout.unwrap_or_default();
    let parsed: Value = serde_json::from_str(raw.trim())
        .map_err(|_| io::Error::other(format!("hosted-step-unavailable (exit {exit_code})")))?;
    let ai_calls = parsed
        .get("usage")
        .and_then(|u| u.get("calls"))
        .and_then(Value::as_u64);
    let raw_base_rev = parsed.get("base_world_revision").and_then(Value::as_u64);
    let raw_expected_rev = parsed
        .get("expected_world_revision")
        .and_then(Value::as_u64);
    // If both revision fields are present and contradict each other, force a mismatch.
    // Defer contradictory revision detection into `advance_session_turn` so
    // `uncertain-effect` still takes precedence over `revision-mismatch` per contract.
    let revision_contradiction =
        matches!((raw_base_rev, raw_expected_rev), (Some(a), Some(b)) if a != b);
    let base_world_revision = raw_base_rev.or(raw_expected_rev);
    let world_revision = parsed.get("world_revision").and_then(Value::as_u64);
    let side_effect_started = parsed
        .get("side_effect_started")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let world = parsed
        .get("next_world")
        .filter(|v| !v.is_null())
        .or_else(|| parsed.get("world"))
        .map(ExactValue::from_serde);
    let calls = parsed.get("calls").map(ExactValue::from_serde);
    let world_available = world.is_some();
    let calls_available = calls.is_some();
    let explicit_unknown = parsed.get("outcome").and_then(Value::as_str) == Some("unknown");
    let has_non_null_error = parsed.get("error").is_some_and(|e| !e.is_null());
    if exit_code == 0
        && parsed.get("ok") == Some(&Value::Bool(true))
        && !explicit_unknown
        && !has_non_null_error
    {
        if let Some(result) = parsed.get("result") {
            return Ok(HostedStepOutcome {
                result: Some(ExactValue::from_serde(result)),
                error: None,
                has_error: false,
                world,
                calls,
                world_available,
                calls_available,
                ai_calls,
                base_world_revision,
                world_revision,
                revision_contradiction,
                side_effect_started,
                outcome: Outcome::Returned,
            });
        }
        return Ok(HostedStepOutcome {
            result: None,
            error: None,
            has_error: true,
            world,
            calls,
            world_available,
            calls_available,
            ai_calls,
            base_world_revision,
            world_revision,
            revision_contradiction,
            side_effect_started,
            outcome: Outcome::Unknown,
        });
    }
    if has_non_null_error
        && (explicit_unknown
            || side_effect_started
            || (exit_code == 1 && parsed.get("ok") == Some(&Value::Bool(false))))
    {
        let err_val = &parsed["error"];
        let err_code = err_val
            .get("code")
            .and_then(Value::as_str)
            .or_else(|| err_val.as_str());
        let unknown_code = matches!(
            err_code,
            Some("uncertain-effect" | "execution-unknown" | "revision-mismatch")
        );
        let infra_code = matches!(
            err_code,
            Some(
                "runtime_unavailable"
                    | "state_dir_unwritable"
                    | "auth_required"
                    | "network_error"
                    | "timeout"
            )
        );
        if explicit_unknown || unknown_code || (infra_code && side_effect_started) {
            return Ok(HostedStepOutcome {
                result: None,
                error: Some(ExactValue::from_serde(err_val)),
                has_error: true,
                world,
                calls,
                world_available,
                calls_available,
                ai_calls,
                base_world_revision,
                world_revision,
                revision_contradiction,
                side_effect_started: side_effect_started || err_code == Some("uncertain-effect"),
                outcome: Outcome::Unknown,
            });
        }
        if !infra_code {
            return Ok(HostedStepOutcome {
                result: None,
                error: Some(ExactValue::from_serde(err_val)),
                has_error: true,
                world,
                calls,
                world_available,
                calls_available,
                ai_calls,
                base_world_revision,
                world_revision,
                revision_contradiction,
                side_effect_started,
                outcome: Outcome::DomainError,
            });
        }
    }
    if explicit_unknown || side_effect_started {
        return Ok(HostedStepOutcome {
            result: None,
            error: None,
            has_error: true,
            world,
            calls,
            world_available,
            calls_available,
            ai_calls,
            base_world_revision,
            world_revision,
            revision_contradiction,
            side_effect_started,
            outcome: Outcome::Unknown,
        });
    }
    let msg = parsed
        .get("error")
        .and_then(|e| {
            e.get("message")
                .or_else(|| e.get("code"))
                .and_then(Value::as_str)
                .or_else(|| e.as_str())
        })
        .unwrap_or("hosted step failed");
    Err(io::Error::other(format!("hosted-step-failed: {msg}")))
}

/// None delegates to the hosted bridge. Once a local process starts, every
/// failure is terminal, including a lost reply from a side-effecting operation.
pub(super) fn dispatch(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
) -> Option<i32> {
    dispatch_with_selection(plan, opts, call, None, false)
}

/// Enforce freshness and safety blockers (such as `ci-stale`, `conflict`,
/// `failed-contract`, or `unverified`) for a specific set of test paths without
/// running local code when no blocker fires.
pub(super) fn check_blockers_for_selection(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    selected_paths: &[String],
) -> Option<i32> {
    check_blockers_for_plan(plan, opts, Some(selected_paths), true)
}

/// Enforce freshness and safety blockers (such as `ci-stale`, `conflict`,
/// `failed-contract`, or lost baseline) for a plan without executing local code.
#[derive(Default, Clone, Copy)]
pub(super) struct CodeJitExtras<'a> {
    pub exclude_fixture_projects: Option<bool>,
    pub stale_summary: Option<&'a Value>,
}

fn merge_extra_json(mut base: Value, extra: Option<&Value>) -> Value {
    if let (Some(dst), Some(src)) = (base.as_object_mut(), extra.and_then(Value::as_object)) {
        for (k, v) in src {
            dst.insert(k.clone(), v.clone());
        }
    }
    base
}

pub(super) fn check_blockers_for_plan(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    selected_paths: Option<&[String]>,
    affected_scoped: bool,
) -> Option<i32> {
    match route(
        plan,
        opts,
        None,
        selected_paths,
        affected_scoped,
        true,
        CodeJitExtras::default(),
    ) {
        Ok(_) => None,
        Err(e) => {
            if plan.options.contains_key("--json") {
                println!(
                    "{}",
                    json!({
                        "ok": false,
                        "engine": "blocked",
                        "error": {
                            "code": "blocked",
                            "message": e.to_string(),
                        },
                        "prompt_proven": false,
                        "exit_code": 1,
                    })
                );
            }
            eprintln!("blocked: {e}");
            Some(1)
        }
    }
}

pub(super) fn dispatch_with_selection(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
    selected_paths: Option<&[String]>,
    affected_scoped: bool,
) -> Option<i32> {
    dispatch_with_selection_extras(
        plan,
        opts,
        call,
        selected_paths,
        affected_scoped,
        CodeJitExtras::default(),
    )
}

pub(super) fn dispatch_with_selection_extras(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
    selected_paths: Option<&[String]>,
    affected_scoped: bool,
    extras: CodeJitExtras<'_>,
) -> Option<i32> {
    let json_call = call.is_some_and(|c| c.json);
    let json_out = json_call || plan.options.contains_key("--json");
    match route(
        plan,
        opts,
        call,
        selected_paths,
        affected_scoped,
        false,
        extras,
    ) {
        Ok(None)
            if plan.command_id == "door.check" || plan.options.contains_key("--door-check") =>
        {
            if json_call {
                println!(
                    "{}",
                    json!({
                        "ok": false,
                        "error": {
                            "code": "local_door_required",
                            "message": "blocked: local Door required",
                        },
                        "engine": "blocked",
                        "prompt_proven": false,
                    })
                );
            } else {
                eprintln!("blocked: local Door required");
            }
            Some(1)
        }
        Ok(code) => code,
        Err(e) => {
            if json_call {
                println!(
                    "{}",
                    json!({
                        "ok": false,
                        "error": {
                            "code": "local_door_error",
                            "message": e.to_string(),
                        },
                        "engine": "blocked",
                        "prompt_proven": false,
                    })
                );
            } else if json_out {
                println!(
                    "{}",
                    json!({
                        "ok": false,
                        "engine": "blocked",
                        "error": {
                            "code": "blocked",
                            "message": e.to_string(),
                        },
                        "prompt_proven": false,
                        "exit_code": 1,
                    })
                );
                eprintln!("blocked: {e}");
            } else {
                eprintln!("blocked: {e}");
            }
            Some(1)
        }
    }
}

fn route(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
    selected_paths: Option<&[String]>,
    affected_scoped: bool,
    check_blockers_only: bool,
    extras: CodeJitExtras<'_>,
) -> io::Result<Option<i32>> {
    let has = |s: &str| plan.options.contains_key(s);
    let surface = surface(plan);
    let test = surface == "test";
    let forced = has("--no-jit") || has("--interpreter-only") || has("--mock");
    if [
        "--read",
        "--retry",
        "--files",
        "--explain-bindings",
        "--reconcile",
        "--reconcile-stale",
        "--stop",
        "--save-last",
    ]
    .iter()
    .any(|s| has(s))
        || (!check_blockers_only
            && (crate::live_local::cli_bridge::has_explicit_local_proof_flags(&plan.options)
                || has("--host-mode")
                || has("--surfaces")))
        || surface == "mcp"
            && opts
                .env
                .get("PDD_INTERNAL_MCP_SNAPSHOT")
                .is_some_and(|v| v == "1")
    {
        return Ok(None);
    }
    let requested = plan.options.get("--target").and_then(|t| t.as_str());
    let is_door_check = has("--door-check") || plan.command_id == "door.check";
    let hosted_selector = check_blockers_only || is_hosted_only_selector(plan, test);
    let hosted = || {
        if (test && !has("--target") && !has("--jit") && !hosted_selector) || forced {
            eprintln!("Interpreter");
        }
        Ok(None)
    };
    let Some(root) = git_root(opts.cwd) else {
        return Ok(None);
    };
    let config = load_code_config(&root, None);
    // Only explicit Code-Space JIT targets (build/start or interpret_only) enter
    // the JIT router. Legacy `code.commands` and non-`start` entries stay strictly
    // reserved for explicit `--target code` / `--target both` compiled tests.
    let mut targets = serde_json::Map::new();
    let mut legacy_entries = serde_json::Map::new();
    let mut legacy_targets = serde_json::Map::new();
    for (k, v) in config.entries {
        if is_jit_target(&v) {
            targets.insert(k, v);
        } else {
            legacy_entries.insert(k, v);
        }
    }
    for (k, v) in config.targets {
        if is_jit_target(&v) {
            targets.insert(k, v);
        } else {
            legacy_targets.insert(k, v);
        }
    }
    let legacy_config = CodeConfig {
        present: config.present,
        valid: config.valid,
        commands: config.commands,
        entries: legacy_entries,
        targets: legacy_targets,
        error: config.error,
    };
    // Keep the complete JIT binding map for the workspace approval fingerprint.
    if surface == "mcp" && !targets.values().any(|target| target["kind"] == "mcp") {
        return Ok(None);
    }
    let has_stored_trust = Workspace::has_stored_state(&root);
    if targets.is_empty() && !has_stored_trust {
        if requested.is_some() || has("--jit") || hosted_selector {
            return Ok(None);
        }
        return hosted();
    }
    let found =
        discover_project(&root, false).map_err(|e| io::Error::other(e.message().to_owned()))?;
    let mut selected_cases: Vec<&MatchedTest> = Vec::new();
    let mut has_selection_error = false;
    let mut primary_owner: Option<String> = None;
    let mut initial_owners: BTreeSet<String> = BTreeSet::new();
    let mut unbound_selected_owners: BTreeSet<String> = BTreeSet::new();
    let mut directly_requested: BTreeSet<String> = BTreeSet::new();
    let selected_owned;
    if test {
        if let Some(paths) = selected_paths {
            let wanted: BTreeSet<&str> = paths.iter().map(String::as_str).collect();
            selected_cases = found
                .tests()
                .iter()
                .filter(|t| wanted.contains(t.path()))
                .collect();
            if selected_cases.is_empty() {
                return Ok(None);
            }
        } else if has("--journeys") {
            let Some(cases) = select_journey_tests(found.tests(), &plan.operands) else {
                return Ok(None);
            };
            selected_cases = cases;
        } else {
            selected_owned = select_tests(&found, &plan.operands);
            has_selection_error =
                !selected_owned.unknown().is_empty() || !selected_owned.untested().is_empty();
            selected_cases = selected_owned.selected().iter().collect();
            if selected_cases.is_empty() {
                if requested.is_some() || has("--jit") || hosted_selector {
                    return Ok(None);
                }
                return hosted();
            }
        }
        if has("--lf") && !has("--cache-clear") {
            if let Some(failed_stories) = load_last_failed_stories(&root, opts.env) {
                let failures: Vec<&MatchedTest> = selected_cases
                    .iter()
                    .copied()
                    .filter(|t| {
                        t.story_path()
                            .is_some_and(|story_path| failed_stories.contains(story_path))
                    })
                    .collect();
                if !failures.is_empty() {
                    selected_cases = failures;
                }
            }
        }
        let step_filter: Option<BTreeSet<String>> = if has("--step") {
            Some(
                super::check_options::opt_list(&plan.options, "--step")
                    .into_iter()
                    .collect(),
            )
        } else {
            None
        };
        for t in &selected_cases {
            let owners: BTreeSet<String> = match &step_filter {
                Some(step_ids) => selected_step_owners(t, step_ids),
                None => scenario_prompts(t),
            };
            for owner in owners {
                if targets.contains_key(&owner) {
                    initial_owners.insert(owner.clone());
                    directly_requested.insert(owner);
                } else if has_stored_trust {
                    unbound_selected_owners.insert(owner);
                }
            }
        }
    } else {
        let mut word = call
            .and_then(|c| c.prompt.clone())
            .or_else(|| plan.operands.first().cloned())
            .unwrap_or_default();
        if word == "." || word.is_empty() {
            let entry = resolve_project_entry_in_dir(&root);
            if !entry.valid && entry.present {
                return Err(io::Error::other("invalid entry"));
            }
            let entry_word = entry.entry.unwrap_or_default();
            // For `pdd mcp`, ignore a non-MCP project `entry` (e.g. a CLI prompt) so a
            // ready local MCP target still runs offline.
            let use_entry = !entry_word.is_empty()
                && (surface != "mcp"
                    || targets
                        .get(entry_word.strip_prefix("./").unwrap_or(&entry_word))
                        .is_some_and(|t| t["kind"] == "mcp"));
            if use_entry {
                word = entry_word;
            } else {
                let candidates: Vec<_> = targets
                    .iter()
                    .filter(|(_, v)| surface != "mcp" || v["kind"] == "mcp")
                    .collect();
                if candidates.len() != 1 {
                    return hosted();
                }
                word = candidates[0].0.clone();
            }
        }
        let owner = word.strip_prefix("./").unwrap_or(&word);
        if surface == "mcp"
            && !targets
                .get(owner)
                .is_some_and(|target| target["kind"] == "mcp")
        {
            return Ok(None);
        }
        if targets.contains_key(owner) {
            primary_owner = Some(owner.into());
            initial_owners.insert(owner.into());
            directly_requested.insert(owner.into());
        } else {
            let selected = select_tests(&found, std::slice::from_ref(&word));
            let owners: BTreeSet<_> = selected
                .selected()
                .iter()
                .flat_map(scenario_prompts)
                .collect();
            if owners.len() > 1 && owners.iter().any(|p| targets.contains_key(p)) {
                return Err(io::Error::other("mixed-session-unavailable"));
            }
            if let Some(owner) = owners.first().filter(|p| targets.contains_key(*p)) {
                primary_owner = Some(owner.clone());
                initial_owners.insert(owner.clone());
                directly_requested.insert(owner.clone());
            } else if has_stored_trust {
                if owner.ends_with(".prompt.md") && root.join(owner).is_file() {
                    unbound_selected_owners.insert(owner.into());
                }
                for o in owners {
                    unbound_selected_owners.insert(o);
                }
            }
        }
    }
    if initial_owners.is_empty() && unbound_selected_owners.is_empty() {
        if requested.is_some() || has("--jit") || hosted_selector {
            return Ok(None);
        }
        return hosted();
    }
    // Scope `--target both` refusal strictly to selected Stories/owners that use a
    // `start` binding so legacy Stories in the same repo retain strict parity.
    if requested == Some("both")
        && initial_owners
            .iter()
            .any(|o| targets.get(o).is_some_and(|v| v.get("start").is_some()))
    {
        return Err(io::Error::other(
            "strict parity unavailable for build/start bindings",
        ));
    }
    if !forced
        && !check_blockers_only
        && [
            "--serve-token",
            "--serve-header",
            "--trust-proxy",
            "--allow-origins",
        ]
        .iter()
        .any(|s| has(s))
    {
        return Err(io::Error::other("unsupported local options"));
    }
    let bindings = targets
        .iter()
        .filter(|(_, v)| !is_interpret_only(v))
        .map(|(k, v)| Ok((k.clone(), binding(v)?)))
        .collect::<io::Result<BTreeMap<_, _>>>()?;
    let workspace = Workspace::open(&root, bindings)?;
    if has("--approve-workspace") {
        if forced {
            return Err(io::Error::other(
                "cannot approve during forced interpretation",
            ));
        }
        workspace.approve()?;
    }
    let ci = has("--ci") || is_ci_env(opts.env);
    let dev = has("--dev") && !ci && !test;
    // Enforce stored freshness/conflict/lost-baseline guards for selected prompts whose
    // `start` binding was removed from `pdd.json`, so deleting a target cannot bypass CI guards.
    for owner in &unbound_selected_owners {
        let unit = Unit::discover(
            &found,
            owner,
            Vec::new(),
            format!("pdd-{}", env!("CARGO_PKG_VERSION")),
        );
        let Ok(initial_snapshot) = unit.capture(&root) else {
            continue;
        };
        let trust = workspace.inspect_stored_trust(owner, &initial_snapshot)?;
        let history = workspace.history(owner)?;
        let receipt = trust.receipt.as_ref();
        let baseline = receipt
            .map(Receipt::baseline)
            .or(trust.prior_baseline.as_ref());
        if baseline.is_none() && !trust.lost_baseline && !trust.failed_contract && history.is_none()
        {
            continue;
        }
        // Re-evaluate against the baseline's tracked input paths so removing a binding
        // from `pdd.json` still classifies stale/conflict accurately while flagging any
        // tracked file deleted from disk as `unknown`.
        let (snapshot_res, effective_snapshot) = if let Some(base) = baseline {
            let full_unit = Unit::discover(
                &found,
                owner,
                base.unit().inputs().to_vec(),
                format!("pdd-{}", env!("CARGO_PKG_VERSION")),
            );
            match full_unit.capture(&root) {
                Ok(snap) => (Ok(snap.clone()), snap),
                Err(d) => (Err(d), initial_snapshot),
            }
        } else {
            (Ok(initial_snapshot.clone()), initial_snapshot)
        };
        let mut turn = Turn {
            surface: surface.into(),
            ci,
            dev,
            no_jit: forced || hosted_selector,
            ..Default::default()
        };
        let mut state = if baseline.is_some() {
            classify_code_unit_freshness(
                baseline,
                snapshot_res.as_ref().map_err(|d| d.clone()),
                receipt,
                Policy::default(),
            )
            .state
        } else {
            State::PromptOnly
        };
        let snapshot = effective_snapshot;
        if trust.failed_contract || receipt.is_some_and(|r| r.failed(&snapshot)) {
            turn.failed = true;
        } else if trust.lost_baseline {
            state = State::MissingOrUnknown;
        } else if let Some(h) = history.as_ref() {
            if h.phase == Phase::Blocked || h.failure.is_some() {
                turn.failed = true;
                state = h.state;
            } else if h.phase == Phase::Conflict {
                state = State::Conflict;
            } else if h.phase == Phase::Held {
                state = State::MissingOrUnknown;
            }
        }
        let d = route_session_turn(state, &turn);
        if d.route == "blocked" && d.reason != "unsupported" {
            return Err(io::Error::other(d.reason));
        }
    }
    if initial_owners.is_empty() {
        if requested.is_some() || has("--jit") || hosted_selector {
            return Ok(None);
        }
        return hosted();
    }
    let mut local = BTreeMap::new();
    let mut hosted_reasons: BTreeMap<String, &'static str> = BTreeMap::new();
    let mut cold_expand_cases: BTreeMap<&str, &MatchedTest> = BTreeMap::new();
    let mut cold = BTreeSet::new();
    let mut dev_outcomes: BTreeMap<String, pdd_core::code_jit::reverse_sync::Outcome> =
        BTreeMap::new();

    let mut queue: VecDeque<String> = initial_owners.iter().cloned().collect();
    let mut seen_owners: BTreeSet<String> = initial_owners;

    while let Some(owner) = queue.pop_front() {
        let target = &targets[&owner];
        let interpret_only = is_interpret_only(target);
        let mut turn = Turn {
            surface: surface.into(),
            ci,
            dev,
            interpret_only,
            no_jit: forced || hosted_selector,
            ..Default::default()
        };
        if interpret_only {
            // Still evaluate stored trust, history, and freshness before routing to
            // `interpret-only` so toggling `"interpret_only": true` cannot bypass
            // higher-priority guards (`failed-contract`, `conflict`, `unknown`, `ci-stale`).
            let paths: Vec<String> =
                serde_json::from_value(target.get("inputs").cloned().unwrap_or(json!([])))?;
            let unit = Unit::discover(
                &found,
                &owner,
                paths,
                format!("pdd-{}", env!("CARGO_PKG_VERSION")),
            );
            let snapshot = unit
                .capture(&root)
                .map_err(|d| io::Error::other(format!("{} {:?}", d.reason, d.paths)))?;
            let trust = workspace.inspect_stored_trust(&owner, &snapshot)?;
            let history = workspace.history(&owner)?;
            let receipt = trust.receipt.as_ref();
            let baseline = receipt
                .map(Receipt::baseline)
                .or(trust.prior_baseline.as_ref());
            let mut state = if baseline.is_some() {
                classify_code_unit_freshness(baseline, Ok(&snapshot), receipt, Policy::default())
                    .state
            } else {
                State::PromptOnly
            };
            if trust.failed_contract || receipt.is_some_and(|r| r.failed(&snapshot)) {
                turn.failed = true;
            } else if trust.lost_baseline {
                state = State::MissingOrUnknown;
            } else if let Some(h) = history.as_ref() {
                if h.phase == Phase::Blocked || h.failure.is_some() {
                    turn.failed = true;
                    state = h.state;
                } else if h.phase == Phase::Conflict {
                    state = State::Conflict;
                } else if h.phase == Phase::Held {
                    state = State::MissingOrUnknown;
                }
            }
            let d = route_session_turn(state, &turn);
            if d.route == "blocked" {
                return Err(io::Error::other(d.reason));
            }
            if !hosted_selector && (requested.is_some() || has("--offline")) {
                return Err(io::Error::other("interpret-only"));
            }
            hosted_reasons.insert(owner, d.reason);
            continue;
        }
        // Enqueue declared nested Door callees so they undergo the same trust and
        // freshness checks, pass their own Stories when cold, and are bound into the
        // shared DoorPool when ready. If a callee's binding was removed from `pdd.json`,
        // check its stored baseline too so removing a callee cannot bypass CI guards.
        if target["kind"].as_str() == Some("door") {
            for (callee, _) in target_invokes(target) {
                if targets.contains_key(&callee) {
                    if !test || directly_requested.contains(&owner) {
                        directly_requested.insert(callee.clone());
                    }
                    if seen_owners.insert(callee.clone()) {
                        queue.push_back(callee);
                    }
                } else if has_stored_trust {
                    unbound_selected_owners.insert(callee);
                }
            }
        }
        let b = workspace.binding(&owner)?;
        turn.boundary = Some(b.kind.clone());
        if !check_blockers_only && route_session_turn(State::Ready, &turn).reason == "unsupported" {
            return Err(io::Error::other("unsupported"));
        }
        let paths: Vec<String> =
            serde_json::from_value(target.get("inputs").cloned().unwrap_or(json!([])))?;
        let toolchain = unit_toolchain_id(target)?;
        let mut unit = Unit::discover(&found, &owner, paths, toolchain);
        let unowned = unit.owned().is_empty() && target["unowned"] == true;
        if unowned {
            unit = unit.with_unowned_sources(serde_json::from_value(target["sources"].clone())?);
        }
        let snapshot = unit
            .capture(&root)
            .map_err(|d| io::Error::other(format!("{} {:?}", d.reason, d.paths)))?;
        let policy = Policy {
            declared_unowned: unowned,
            ..Default::default()
        };
        let required = Required {
            stem: owner.clone(),
            snapshot,
            policy,
        };
        let now = &required.snapshot;
        let trust = workspace.workspace_trust(&owner, now)?;
        let history = workspace.history(&owner)?;
        let receipt = trust.receipt.as_ref();
        let baseline = receipt
            .map(Receipt::baseline)
            .or(trust.prior_baseline.as_ref());
        let decision = classify_code_unit_freshness(baseline, Ok(now), receipt, policy);
        let mut state = decision.state;
        let mut development = None;
        if trust.failed_contract || receipt.is_some_and(|r| r.failed(now)) {
            turn.failed = true;
        } else if trust.route == Route::Interpreter {
            turn.trust = Some("new".into());
            // Preserve `Stale`, `Conflict`, and real missing-input `MissingOrUnknown`
            // derived from a prior baseline (but NOT cold `unknown-baseline` on a brand-new
            // unapproved unit) so an unapproved `pdd.json` change cannot mask CI stale-code,
            // conflict, or deleted-tracked-input guards.
            if !matches!(state, State::Stale | State::Conflict)
                && !(state == State::MissingOrUnknown && decision.reason != "unknown-baseline")
            {
                state = State::Unverified;
            }
            if !hosted_selector {
                eprintln!(
                    "approval-required: review pdd.json and use pdd test --approve-workspace"
                );
            }
        } else if let Some(h) = history
            .as_ref()
            .filter(|h| h.phase == Phase::Blocked || h.failure.is_some())
        {
            turn.failed = true;
            state = h.state;
        } else if decision.reverse || history.as_ref().is_some_and(|h| h.phase != Phase::Idle) {
            let prior = if let Some(h) = history {
                h
            } else {
                let old = baseline.ok_or_else(|| io::Error::other("unknown-baseline"))?;
                History {
                    unit: owner.clone(),
                    callers: vec![],
                    code: old.code_revision(),
                    prompt: old.prompt_hash.clone(),
                    state: State::Ready,
                    phase: Phase::Idle,
                    regular: None,
                    charges: 0,
                    failure: None,
                    held: None,
                }
            };
            if unit_missing(now) {
                return Err(io::Error::other("missing-code"));
            }
            let edit: Edit = serde_json::from_value(
                json!({"prior":prior,"event":"dispatch","bound":true,"granted":dev}),
            )?;
            let outcome =
                workspace.reconcile(edit.observed_files(baseline.unwrap_or(now), now), || false)?;
            state = outcome.snapshot.state;
            turn.dev = outcome.development_allowed(&now.code_revision());
            development = Some(outcome);
        } else if trust.lost_baseline {
            state = State::MissingOrUnknown;
        } else if trust.route == Route::Blocked {
            return Err(io::Error::other("intent-required"));
        } else if (decision.reason == "unknown-baseline"
            || (matches!(decision.reason, "proof-changed" | "receipt-required")
                && receipt.is_none_or(|r| !r.passed())
                && trust.prior_baseline.is_some()))
            && !unit_missing(now)
            && !forced
        {
            if hosted_selector {
                // Hosted-only selectors only enforce freshness/safety blockers
                // and never run cold verification.
                hosted_reasons.insert(owner, "cold");
                continue;
            }
            if !test {
                // Direct `--door-check` / `pdd door check` must never execute unrelated
                // cold Stories or spend AI calls outside the rolled-back transaction.
                if is_door_check {
                    return Err(io::Error::other(
                        "local Door unverified; run pdd test first",
                    ));
                }
                // Direct `--call` without a passing receipt delegates to Interpreter
                // rather than running unrelated Stories before the requested call.
                if call.is_some() {
                    hosted_reasons.insert(owner, "cold");
                    continue;
                }
                // Other direct runs only cold-verify if every Story for this owner is
                // 100% pure local (0 AI calls); otherwise delegate to Interpreter.
                let owner_cases: Vec<&MatchedTest> = found
                    .tests()
                    .iter()
                    .filter(|t| scenario_prompts(t).contains(&owner))
                    .collect();
                if owner_cases.is_empty()
                    || !owner_cases
                        .iter()
                        .all(|t| story_is_purely_local_for_targets(t, &targets))
                {
                    hosted_reasons.insert(owner, "cold");
                    continue;
                }
            }
            cold.insert(owner.clone());
            // For non-affected runs of a directly requested owner, expand to the
            // owner's prompt-scoped local Stories (and pull in any bound co-owners
            // those Stories require) so warming verifies local behavior and admits
            // the prompt to `RealCodeHandoff` without deadlocking on mixed Stories
            // that share state with prompt-only modules.
            if !affected_scoped && directly_requested.contains(&owner) {
                let mut found_for_owner = false;
                for case in found
                    .tests()
                    .iter()
                    .filter(|t| scenario_prompts(t).contains(&owner))
                {
                    found_for_owner = true;
                    if story_is_purely_local_for_targets(case, &targets) {
                        cold_expand_cases.insert(case.path(), case);
                        for co in scenario_prompts(case) {
                            if targets.contains_key(&co) && seen_owners.insert(co.clone()) {
                                queue.push_back(co);
                            }
                        }
                    }
                }
                if !found_for_owner {
                    return Err(io::Error::other("missing-local-stories"));
                }
            }
            local.insert(owner, required);
            continue;
        } else if (decision.reason == "unknown-baseline"
            || (matches!(decision.reason, "proof-changed" | "receipt-required")
                && receipt.is_none()
                && trust.prior_baseline.is_some()))
            && forced
            && !trust.lost_baseline
        {
            state = State::Unverified;
        }
        turn.all_ready = state == State::Ready;
        let d = route_session_turn(state, &turn);
        if d.build_eligible {
            let _ = plan_build(&BuildRequest {
                state,
                qualifies: false,
                agents: 1,
                explicit: false,
                failed_before: false,
                verified: None,
                existing: true,
            });
        }
        match d.route {
            "blocked" => {
                return Err(io::Error::other(format!(
                    "{owner}: {} ({})",
                    d.reason, decision.reason
                )))
            }
            "Interpreter" => {
                if !hosted_selector && (requested.is_some() || has("--offline")) {
                    return Err(io::Error::other(d.reason));
                }
                hosted_reasons.insert(owner, d.reason);
            }
            _ => {
                if let Some(outcome) = development {
                    dev_outcomes.insert(owner.clone(), outcome);
                }
                local.insert(owner, required);
            }
        }
    }

    // Check stored freshness/conflict/lost-baseline guards for any unbound Door callee
    // discovered while walking `invokes` (e.g., when a callee binding was removed from `pdd.json`).
    for owner in &unbound_selected_owners {
        if targets.contains_key(owner) {
            continue;
        }
        let unit = Unit::discover(
            &found,
            owner,
            Vec::new(),
            format!("pdd-{}", env!("CARGO_PKG_VERSION")),
        );
        let Ok(initial_snapshot) = unit.capture(&root) else {
            continue;
        };
        let trust = workspace.inspect_stored_trust(owner, &initial_snapshot)?;
        let history = workspace.history(owner)?;
        let receipt = trust.receipt.as_ref();
        let baseline = receipt
            .map(Receipt::baseline)
            .or(trust.prior_baseline.as_ref());
        if baseline.is_none() && !trust.lost_baseline && history.is_none() && !trust.failed_contract
        {
            continue;
        }
        let (snapshot_res, effective_snapshot) = if let Some(base) = baseline {
            let full_unit = Unit::discover(
                &found,
                owner,
                base.unit().inputs().to_vec(),
                format!("pdd-{}", env!("CARGO_PKG_VERSION")),
            );
            match full_unit.capture(&root) {
                Ok(snap) => (Ok(snap.clone()), snap),
                Err(d) => (Err(d), initial_snapshot),
            }
        } else {
            (Ok(initial_snapshot.clone()), initial_snapshot)
        };
        let mut turn = Turn {
            surface: surface.into(),
            ci,
            dev,
            no_jit: forced || hosted_selector,
            ..Default::default()
        };
        let mut state = if baseline.is_some() {
            classify_code_unit_freshness(
                baseline,
                snapshot_res.as_ref().map_err(|d| d.clone()),
                receipt,
                Policy::default(),
            )
            .state
        } else {
            State::PromptOnly
        };
        if trust.failed_contract || receipt.is_some_and(|r| r.failed(&effective_snapshot)) {
            turn.failed = true;
        } else if trust.lost_baseline {
            state = State::MissingOrUnknown;
        } else if let Some(h) = history.as_ref() {
            if h.phase == Phase::Blocked || h.failure.is_some() {
                turn.failed = true;
                state = h.state;
            } else if h.phase == Phase::Conflict {
                state = State::Conflict;
            } else if h.phase == Phase::Held {
                state = State::MissingOrUnknown;
            }
        }
        let d = route_session_turn(state, &turn);
        if d.route == "blocked" && d.reason != "unsupported" {
            return Err(io::Error::other(d.reason));
        }
    }

    // Resolve Door callee dependencies before starting any local Door caller:
    // 1. A declared `invokes` callee that does not exist as a prompt file in the repo OR
    //    is bound to a non-Door kind (e.g. `cli`) must block before starting the caller.
    //    A callee that is an existing prompt without code is allowed: the caller can verify
    //    its own prompt-scoped local Stories, and any Story that invokes the prompt-only
    //    callee falls back cleanly to the Interpreter.
    // 2. If a declared bound Door callee is routed to the Interpreter (e.g. stale outside CI
    //    or `interpret-only`), demote the caller rather than failing with `door-invoke-denied`.
    if !hosted_selector {
        for owner in local.keys() {
            if let Some(t) = targets
                .get(owner)
                .filter(|t| t["kind"].as_str() == Some("door"))
            {
                if target_invokes(t)
                    .iter()
                    .any(|(callee, _)| match targets.get(callee) {
                        Some(c) => !is_interpret_only(c) && c["kind"].as_str() != Some("door"),
                        None => !is_safe_handoff_rel_path(callee) || !root.join(callee).is_file(),
                    })
                {
                    return Err(io::Error::other("missing-binding"));
                }
            }
        }
    }
    loop {
        let demote: Vec<String> = local
            .keys()
            .filter(|owner| {
                targets.get(*owner).is_some_and(|t| {
                    t["kind"].as_str() == Some("door")
                        && target_invokes(t).iter().any(|(callee, _)| {
                            targets.contains_key(callee) && !local.contains_key(callee)
                        })
                })
            })
            .cloned()
            .collect();
        if demote.is_empty() {
            break;
        }
        if !hosted_selector && (requested.is_some() || has("--offline")) {
            return Err(io::Error::other("callee-unavailable"));
        }
        for owner in demote {
            local.remove(&owner);
            cold.remove(&owner);
            hosted_reasons.insert(owner, "callee-interpreter");
        }
    }

    // Hosted-only selectors and unknown/untested selections delegate once all
    // selected JIT-bound units have passed freshness and safety guards above.
    if hosted_selector || has_selection_error {
        return Ok(None);
    }

    if !test {
        let primary = primary_owner
            .as_deref()
            .ok_or_else(|| io::Error::other("missing-binding"))?;
        if !local.contains_key(primary) {
            if let Some(reason) = hosted_reasons.get(primary) {
                eprintln!("{primary}: Interpreter ({reason})");
            }
            return Ok(None);
        }
    }

    let mut all_cases: BTreeMap<&str, &MatchedTest> = BTreeMap::new();
    if test {
        for case in &selected_cases {
            all_cases.insert(case.path(), *case);
        }
    }
    for (path, case) in cold_expand_cases {
        all_cases.insert(path, case);
    }

    let mut pure_local_cases: Vec<&MatchedTest> = Vec::new();
    let mut mixed_cases: Vec<&MatchedTest> = Vec::new();
    let mut legacy_code_tests: Vec<String> = Vec::new();
    let mut hosted_only_tests: Vec<String> = Vec::new();
    for case in all_cases.values().copied() {
        let (has_local, has_hosted) = story_step_split(case, &local);
        if has_local && has_hosted {
            if !test {
                if let Some(primary) = primary_owner.as_deref() {
                    eprintln!("{primary}: Interpreter (cold)");
                }
                return Ok(None);
            }
            if requested.is_some() || has("--offline") {
                return Err(io::Error::other("mixed-session-unavailable"));
            }
            mixed_cases.push(case);
        } else if has_local {
            pure_local_cases.push(case);
        } else if requested == Some("code") && story_has_legacy_code_binding(case, &legacy_config) {
            legacy_code_tests.push(case.path().to_owned());
        } else {
            hosted_only_tests.push(case.path().to_owned());
        }
    }
    legacy_code_tests.sort();
    legacy_code_tests.dedup();
    hosted_only_tests.sort();
    hosted_only_tests.dedup();

    if !hosted_only_tests.is_empty() && (requested.is_some() || has("--offline")) {
        return Err(io::Error::other("local code unavailable"));
    }
    if pure_local_cases.is_empty()
        && mixed_cases.is_empty()
        && !legacy_code_tests.is_empty()
        && requested == Some("code")
    {
        return Ok(None);
    }
    if local.is_empty() {
        for (owner, reason) in &hosted_reasons {
            eprintln!("{owner}: Interpreter ({reason})");
        }
        // Under `pdd test --jit`, returning `Ok(None)` would fall through to the legacy
        // Client JIT executor (`dispatch_jit` -> `run_jit`), which could compile or run
        // local artifacts for a stale or unapproved unit. Run the Interpreter directly.
        if test && has("--jit") && !hosted_only_tests.is_empty() {
            let mut base = super::build_test_check_options(plan);
            base.affected = false;
            let ext = pdd_runtime::CheckOptionsExt {
                base,
                ..Default::default()
            };
            return Ok(Some(pdd_runtime::run_check_ext(
                opts.cwd,
                &hosted_only_tests,
                &ext,
                opts.env,
            )));
        }
        return Ok(None);
    }

    let mut summary = RunSummary::default();
    let mut executed_hosted = BTreeSet::new();
    let max_total_calls = super::check_options::opt_u64(&plan.options, "--max-total-calls");
    let single_request = has("--single-request");
    let mut spent_hosted_calls: u64 = 0;
    let mut hosted_requests_sent: u64 = 0;
    // Collect non-empty values of local-only allowlisted env keys so they can never
    // cross into hosted Interpreter requests through shared world or step references.
    let mut local_secret_values: Vec<String> = Vec::new();
    for owner in local.keys() {
        if let Ok(b) = workspace.binding(owner) {
            for key in &b.env {
                if let Some(val) = opts.env.get(key).filter(|v| !v.is_empty()) {
                    if !local_secret_values.contains(val) {
                        local_secret_values.push(val.clone());
                    }
                }
            }
        }
    }
    if !pure_local_cases.is_empty() || !mixed_cases.is_empty() {
        let skip_verification = has("--lf")
            || has("--step")
            || has("--scenario-only")
            || crate::live_local::cli_bridge::has_explicit_local_proof_flags(&plan.options)
            || has("--dry-run");
        let exclude_fixtures = extras
            .exclude_fixture_projects
            .unwrap_or(plan.operands.is_empty() && selected_paths.is_none());
        let all_planned_cases: Vec<&MatchedTest> = pure_local_cases
            .iter()
            .chain(mixed_cases.iter())
            .copied()
            .collect();
        let local_verification = (test && !skip_verification).then(|| {
            let owned_cases: Vec<MatchedTest> =
                all_planned_cases.iter().map(|t| (*t).clone()).collect();
            pdd_core::verification_records::VerificationRun::capture(
                &found,
                &owned_cases,
                true,
                exclude_fixtures,
            )
        });
        let mut executed_local = BTreeSet::new();
        let mut passed_local_run_paths = BTreeSet::<&str>::new();
        let mut callee_interpreter_paths = BTreeSet::<&str>::new();
        let mut minted = BTreeSet::new();
        let mut passed_local_tests = BTreeSet::<String>::new();
        let max_calls = super::check_options::opt_u64(&plan.options, "--max-calls");
        let no_repo_metadata = has("--no-repo-metadata");
        let fresh_hosted = has("--fresh") || has("--cache-clear");

        let emit_failure =
            |err: &io::Error,
             executed_local: &BTreeSet<String>,
             executed_hosted: &BTreeSet<String>,
             hosted_reasons: &BTreeMap<String, &'static str>,
             local_verification: Option<pdd_core::verification_records::VerificationRun>,
             failed_case_path: &str|
             -> i32 {
                let engine = if !executed_hosted.is_empty() && !executed_local.is_empty() {
                    "mixed"
                } else if !executed_hosted.is_empty() {
                    "Interpreter"
                } else {
                    "local code"
                };
                for owner in executed_local {
                    eprintln!("{owner}: local code (0 AI calls)");
                }
                for owner in executed_hosted {
                    let reason = hosted_reasons.get(owner).copied().unwrap_or("prompt-only");
                    eprintln!("{owner}: Interpreter ({reason})");
                }
                if has("--json") {
                    println!(
                        "{}",
                        merge_extra_json(
                            json!({
                                "ok": false,
                                "engine": engine,
                                "error": err.to_string(),
                                "prompt_proven": false,
                                "exit_code": 1,
                            }),
                            extras.stale_summary,
                        )
                    );
                }
                if let Some(verification) = local_verification {
                    let mut ran_set: BTreeSet<String> = all_planned_cases
                        .iter()
                        .map(|t| t.path().to_string())
                        .collect();
                    ran_set.insert(failed_case_path.to_owned());
                    verification.save_failed(
                        pdd_core::verification_records::VerificationScope::Code,
                        &ran_set,
                    );
                }
                eprintln!("Story failed: {err}");
                1
            };

        // Phase A: Execute purely-local Stories first so prompt-scoped local verification
        // completes and mints receipts before any mixed Story runs or falls back to the
        // Interpreter with `RealCodeHandoff`.
        for case in &pure_local_cases {
            let mut case_local = BTreeSet::new();
            let res = run_stories_with_hosted(
                &found,
                &[*case],
                &targets,
                |owner| local.contains_key(owner),
                |owner| {
                    let unit = local
                        .get(owner)
                        .ok_or_else(|| io::Error::other("missing-binding"))?
                        .clone();
                    let opening = open_executor_with_setup(&workspace, &targets[owner])?;
                    if cold.contains(owner) {
                        Executor::stories(opening, unit)
                    } else if unit.policy.declared_unowned {
                        Executor::unowned(opening, unit)
                    } else {
                        Executor::verified(opening, vec![unit])
                    }
                },
                |owner| {
                    case_local.insert(owner.to_owned());
                },
                |_owner| {},
                |owner| {
                    let failed = &local[owner];
                    if !failed.policy.declared_unowned {
                        workspace.record_failure(owner, &failed.snapshot)?;
                    }
                    Ok(())
                },
                |_, _, _, _, _, _, _, _| Err(io::Error::other("mixed-session-unavailable")),
            );
            match res {
                Ok(case_summary) => {
                    executed_local.extend(case_local);
                    summary.local_turns += case_summary.local_turns;
                    passed_local_run_paths.insert(case.path());
                }
                Err(err) if err.to_string() == "door-callee-interpreter" => {
                    if requested.is_some() || has("--offline") {
                        return Err(io::Error::other("callee-unavailable"));
                    }
                    if !test {
                        if let Some(primary) = primary_owner.as_deref() {
                            eprintln!("{primary}: Interpreter (callee-interpreter)");
                        }
                        return Ok(None);
                    }
                    for owner in scenario_prompts(case) {
                        if local.contains_key(&owner) {
                            hosted_reasons.insert(owner, "callee-interpreter");
                        }
                    }
                    callee_interpreter_paths.insert(case.path());
                    hosted_only_tests.push(case.path().to_owned());
                }
                Err(err) => {
                    executed_local.extend(case_local);
                    if !executed_local.is_empty() || !executed_hosted.is_empty() {
                        return Ok(Some(emit_failure(
                            &err,
                            &executed_local,
                            &executed_hosted,
                            &hosted_reasons,
                            local_verification,
                            case.path(),
                        )));
                    }
                    return Err(err);
                }
            }
        }

        // Phase B: Admit every prompt whose own prompt-scoped local Stories passed by
        // minting its local receipt immediately (breaking the deadlock where mixed Stories
        // sharing data with a prompt-only module could not pass locally before handoff).
        for owner in &executed_local {
            let prompt_scoped_local_stories: Vec<&MatchedTest> = found
                .tests()
                .iter()
                .filter(|t| {
                    let owners = scenario_prompts(t);
                    owners.contains(owner)
                        && !callee_interpreter_paths.contains(t.path())
                        && !story_has_prompt_only_step_for_owner(t, owner)
                        && owners.iter().all(|o| {
                            local.contains_key(o)
                                && targets.get(o).is_some_and(|v| {
                                    v.get("start").is_some() && !is_interpret_only(v)
                                })
                        })
                })
                .collect();
            let complete_local = !prompt_scoped_local_stories.is_empty()
                && prompt_scoped_local_stories
                    .iter()
                    .all(|t| passed_local_run_paths.contains(t.path()));
            if complete_local {
                if cold.contains(owner) {
                    workspace.record_pass(owner, &local[owner].snapshot, Origin::LocalStoryRun)?;
                    minted.insert(owner.clone());
                }
                for t in &prompt_scoped_local_stories {
                    passed_local_tests.insert(t.path().to_string());
                }
            }
        }

        // Phase C: Execute mixed Stories. When hosted replies carry matching revision
        // evidence, mixed execution completes directly; when a hosted reply omits revision
        // completely (or local code invokes a declared prompt-only callee), fall back to
        // running that Story wholly on the Interpreter (carrying `RealCodeHandoff` + `executeReal`).
        for case in &mixed_cases {
            let mut case_local = BTreeSet::new();
            let mut case_hosted = BTreeSet::new();
            let mut hosted_runner_invoked = BTreeSet::new();
            let res = run_stories_with_hosted(
                &found,
                &[*case],
                &targets,
                |owner| local.contains_key(owner),
                |owner| {
                    let unit = local
                        .get(owner)
                        .ok_or_else(|| io::Error::other("missing-binding"))?
                        .clone();
                    let opening = open_executor_with_setup(&workspace, &targets[owner])?;
                    if cold.contains(owner) && !minted.contains(owner) {
                        Executor::stories(opening, unit)
                    } else if unit.policy.declared_unowned {
                        Executor::unowned(opening, unit)
                    } else {
                        Executor::verified(opening, vec![unit])
                    }
                },
                |owner| {
                    case_local.insert(owner.to_owned());
                },
                |owner| {
                    case_hosted.insert(owner.to_owned());
                },
                |owner| {
                    let failed = &local[owner];
                    if !failed.policy.declared_unowned {
                        workspace.record_failure(owner, &failed.snapshot)?;
                    }
                    Ok(())
                },
                |_test,
                 owner,
                 op,
                 input,
                 current_world,
                 expected_rev,
                 _has_expected_error,
                 new_session| {
                    if single_request && hosted_requests_sent >= 1 {
                        return Err(io::Error::other("single-request-exceeded"));
                    }
                    let step_input = input.to_serde();
                    if json_contains_secret(&step_input, &local_secret_values)
                        || json_contains_secret(current_world, &local_secret_values)
                    {
                        return Err(io::Error::other("local-secret-leak-blocked"));
                    }
                    let mut step_remaining_cap: Option<u64> = None;
                    let effective_max_calls = if let Some(total_cap) = max_total_calls {
                        if spent_hosted_calls >= total_cap {
                            return Err(io::Error::other(format!(
                                "max-total-calls-exceeded ({spent_hosted_calls}/{total_cap})"
                            )));
                        }
                        let remaining = total_cap - spent_hosted_calls;
                        let granted = max_calls.map_or(remaining, |m| m.min(remaining));
                        step_remaining_cap = Some(granted);
                        Some(granted)
                    } else {
                        max_calls
                    };
                    let req = CallRequest {
                        target: owner.to_owned(),
                        operation: op.to_owned(),
                        input: step_input,
                        prompt: Some(owner.to_owned()),
                        fresh: fresh_hosted,
                        new_session,
                        max_calls: effective_max_calls,
                        json: true,
                        quiet: true,
                        no_repo_metadata,
                    };
                    hosted_requests_sent = hosted_requests_sent.saturating_add(1);
                    hosted_runner_invoked.insert(owner.to_owned());
                    let (code, stdout) = run_call_captured_with_world(
                        opts.cwd,
                        &req,
                        (!current_world.is_null()).then_some(current_world),
                        Some(expected_rev),
                        opts.env,
                    );
                    let outcome = parse_hosted_call_outcome(code, stdout)?;
                    // If hosted usage is unknown under an explicit `--max-total-calls` budget,
                    // charge the full allowance granted to this step conservatively so later
                    // steps cannot exceed the user's cap.
                    let charged = match (outcome.ai_calls, step_remaining_cap) {
                        (Some(n), _) => n,
                        (None, Some(granted)) => granted,
                        (None, None) => 1,
                    };
                    spent_hosted_calls = spent_hosted_calls.saturating_add(charged);
                    Ok(outcome)
                },
            );
            case_hosted.extend(hosted_runner_invoked);
            match res {
                Ok(case_summary) => {
                    executed_local.extend(case_local);
                    executed_hosted.extend(case_hosted);
                    summary.local_turns += case_summary.local_turns;
                    summary.hosted_turns += case_summary.hosted_turns;
                    summary.hosted_ai_calls =
                        match (summary.hosted_ai_calls, case_summary.hosted_ai_calls) {
                            (Some(acc), Some(n)) => Some(acc.saturating_add(n)),
                            _ => None,
                        };
                    passed_local_run_paths.insert(case.path());
                }
                Err(err)
                    if matches!(
                        err.to_string().as_str(),
                        "hosted-revision-omitted" | "door-callee-interpreter"
                    ) =>
                {
                    if single_request && hosted_requests_sent >= 1 {
                        return Err(io::Error::other("single-request-exceeded"));
                    }
                    if err.to_string() == "door-callee-interpreter" {
                        for owner in scenario_prompts(case) {
                            if local.contains_key(&owner) {
                                hosted_reasons.insert(owner, "callee-interpreter");
                            }
                        }
                    }
                    hosted_only_tests.push(case.path().to_owned());
                }
                Err(err) => {
                    executed_local.extend(case_local);
                    executed_hosted.extend(case_hosted);
                    if !executed_local.is_empty() || !executed_hosted.is_empty() {
                        return Ok(Some(emit_failure(
                            &err,
                            &executed_local,
                            &executed_hosted,
                            &hosted_reasons,
                            local_verification,
                            case.path(),
                        )));
                    }
                    return Err(err);
                }
            }
        }

        // Phase D: For units that have no purely-local Stories at all, mint a receipt if
        // every Story mentioning that owner completed and passed in the mixed run above.
        for owner in &executed_local {
            if minted.contains(owner) {
                continue;
            }
            let owner_stories: Vec<&MatchedTest> = found
                .tests()
                .iter()
                .filter(|t| scenario_prompts(t).contains(owner))
                .collect();
            let complete = !owner_stories.is_empty()
                && owner_stories.iter().all(|t| {
                    passed_local_run_paths.contains(t.path())
                        && !story_has_prompt_only_step_for_owner(t, owner)
                });
            if complete {
                if cold.contains(owner) {
                    workspace.record_pass(owner, &local[owner].snapshot, Origin::LocalStoryRun)?;
                    minted.insert(owner.clone());
                }
                for t in &owner_stories {
                    passed_local_tests.insert(t.path().to_string());
                }
            }
        }
        hosted_only_tests.sort();
        hosted_only_tests.dedup();
        if let Some(verification) = local_verification {
            if !passed_local_tests.is_empty() {
                verification.save_passed(
                    pdd_core::verification_records::VerificationScope::Code,
                    &passed_local_tests,
                );
            }
        }
        for owner in &executed_local {
            let Some(req_unit) = local.get(owner) else {
                continue;
            };
            let reason = if minted.contains(owner) {
                "verified Stories"
            } else if cold.contains(owner) {
                "local Stories"
            } else if dev_outcomes.contains_key(owner) {
                "unverified"
            } else if req_unit.policy.declared_unowned {
                "declared-unowned"
            } else {
                "ready"
            };
            eprintln!("{owner}: local code ({reason}, 0 AI calls)");
        }
    }
    for owner in &executed_hosted {
        let reason = hosted_reasons.get(owner).copied().unwrap_or("prompt-only");
        eprintln!("{owner}: Interpreter ({reason})");
    }
    if !test {
        let primary = primary_owner.ok_or_else(|| io::Error::other("missing-binding"))?;
        let required = local
            .get(&primary)
            .ok_or_else(|| io::Error::other("missing-binding"))?
            .clone();
        let owner = &required.stem;
        let target = &targets[owner];
        let emit_direct_labels = || {
            for unit_owner in local.keys() {
                let reason = if dev_outcomes.contains_key(unit_owner) {
                    "unverified"
                } else if local[unit_owner].policy.declared_unowned {
                    "declared-unowned"
                } else {
                    "ready"
                };
                eprintln!("{unit_owner}: local code ({reason}, 0 AI calls)");
            }
        };
        let open_direct_executor = |unit_owner: &str| -> io::Result<Executor> {
            let unit = local
                .get(unit_owner)
                .ok_or_else(|| io::Error::other("missing-binding"))?
                .clone();
            let opening = open_executor_with_setup(&workspace, &targets[unit_owner])?;
            if let Some(outcome) = dev_outcomes.get(unit_owner) {
                Executor::development(opening, unit, outcome)
            } else if unit.policy.declared_unowned {
                Executor::unowned(opening, unit)
            } else {
                Executor::verified(opening, vec![unit])
            }
        };
        return match workspace.binding(owner)?.kind.as_str() {
            "cli" => {
                let args = plan.operands.get(1..).unwrap_or_default();
                if has("--shell") {
                    use std::io::IsTerminal;
                    if !io::stdin().is_terminal() || !io::stdout().is_terminal() {
                        return Err(io::Error::other("tty-required"));
                    }
                    let host = open_direct_executor(owner)?;
                    emit_direct_labels();
                    return Ok(Some(host.shell(args)?.code().unwrap_or(1)));
                }
                let host = open_direct_executor(owner)?;
                emit_direct_labels();
                let mut input = vec![];
                if !opts.stdin_is_tty {
                    io::stdin().read_to_end(&mut input)?;
                }
                let output = host.cli(args, &input)?;
                io::stdout().write_all(&output.stdout)?;
                io::stderr().write_all(&output.stderr)?;
                Ok(Some(output.status.code().unwrap_or(1)))
            }
            "mcp" => {
                let host = open_direct_executor(owner)?;
                emit_direct_labels();
                relay_mcp(host).map(Some)
            }
            "http" => {
                let port = match plan.options.get("--serve") {
                    Some(v) => match v.as_str() {
                        Some(s) => s
                            .parse::<u16>()
                            .map_err(|_| io::Error::other("invalid-serve-port"))?,
                        None => 8080,
                    },
                    None => 0,
                };
                let host = open_direct_executor(owner)?;
                emit_direct_labels();
                let open_browser =
                    has("--page") && should_open_browser(has("--no-open"), Some(opts.env));
                serve_http_with_options(
                    host,
                    port,
                    target["ready"].as_str().unwrap_or("/"),
                    open_browser,
                    Some(opts.env),
                )
                .map(Some)
            }
            "door" => {
                let comparison_only = has("--door-check") || plan.command_id == "door.check";
                let json_out = call.map_or(has("--json"), |c| c.json);
                let direct_op: Option<(String, Value)> = if let Some(req) = call {
                    Some((req.operation.clone(), req.input.clone()))
                } else if comparison_only {
                    return Err(io::Error::other("use --call OP"));
                } else if let Some(op) = plan.operands.get(1) {
                    let input = match plan.operands.get(2) {
                        Some(raw) => {
                            serde_json::from_str(raw).unwrap_or_else(|_| Value::String(raw.clone()))
                        }
                        None => Value::Object(Default::default()),
                    };
                    Some((op.clone(), input))
                } else if !opts.stdin_is_tty {
                    let mut raw = String::new();
                    io::stdin().read_to_string(&mut raw)?;
                    if raw.trim().is_empty() {
                        None
                    } else {
                        let parsed: Value = serde_json::from_str(raw.trim())
                            .map_err(|_| io::Error::other("invalid-door-input"))?;
                        let op = parsed
                            .get("op")
                            .or_else(|| parsed.get("operation"))
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                            .ok_or_else(|| io::Error::other("invalid-door-input"))?
                            .to_owned();
                        let input = parsed
                            .get("input")
                            .cloned()
                            .unwrap_or_else(|| Value::Object(Default::default()));
                        Some((op, input))
                    }
                } else {
                    None
                };

                let Some((operation, input)) = direct_op else {
                    let _pool =
                        open_door_graph(owner, "__ready__", &targets, open_direct_executor)?;
                    emit_direct_labels();
                    if json_out {
                        println!(
                            "{}",
                            json!({
                                "ok": true,
                                "ready": true,
                                "prompt": owner,
                                "boundary": "door",
                                "engine": "local code",
                                "prompt_proven": false,
                                "ai_calls": 0,
                            })
                        );
                    } else {
                        println!("{owner}: Door ready (use --call OP to invoke an operation)");
                    }
                    return Ok(Some(0));
                };

                let mut pool = open_door_graph(owner, &operation, &targets, open_direct_executor)?;
                emit_direct_labels();
                let invocation = Call {
                    prompt: owner.clone(),
                    op: operation,
                    input,
                };
                let step = match pool.run_step(invocation, comparison_only) {
                    Ok(step) => step,
                    Err(err)
                        if err.to_string() == "door-callee-interpreter"
                            && !comparison_only
                            && !has("--offline")
                            && requested.is_none() =>
                    {
                        eprintln!("{owner}: Interpreter (callee-interpreter)");
                        return Ok(None);
                    }
                    Err(err) => {
                        let safe_msg = redact_str_secrets(&err.to_string(), &local_secret_values);
                        if json_out {
                            println!(
                                "{}",
                                json!({
                                    "ok": false,
                                    "error": {
                                        "code": "local_door_error",
                                        "message": safe_msg,
                                    },
                                    "engine": "local code",
                                    "prompt_proven": false,
                                })
                            );
                        } else {
                            eprintln!("error: {safe_msg}");
                        }
                        return Ok(Some(1));
                    }
                };
                if let Some(door_err) = step.error {
                    let mut err_val = json!(door_err);
                    redact_json_secrets(&mut err_val, &local_secret_values);
                    if json_out {
                        println!(
                            "{}",
                            json!({
                                "ok": false,
                                "error": err_val,
                                "engine": "local code",
                                "prompt_proven": false,
                                "transaction": step.transaction,
                            })
                        );
                    } else {
                        let code = err_val
                            .get("code")
                            .and_then(Value::as_str)
                            .unwrap_or("door-error");
                        eprintln!("error: {code}");
                    }
                    return Ok(Some(1));
                }
                let mut result_val = step.result.unwrap_or(Value::Null);
                redact_json_secrets(&mut result_val, &local_secret_values);
                if json_out {
                    println!(
                        "{}",
                        json!({"ok":true,"result":result_val,"engine":"local code","prompt_proven":false,"transaction":step.transaction})
                    )
                } else {
                    println!("{result_val}")
                }
                Ok(Some(0))
            }
            _ => Err(io::Error::other("unsupported")),
        };
    }
    if !legacy_code_tests.is_empty() {
        if has("--json") && (summary.local_turns > 0 || summary.hosted_turns > 0) {
            let (code, captured) = run_compiled_test_captured(
                opts.cwd,
                &legacy_code_tests,
                super::check_options::opt_str(&plan.options, "--ports"),
                opts.env,
            );
            let legacy_json: Option<Value> = captured
                .as_deref()
                .and_then(|raw| serde_json::from_str(raw.trim()).ok());
            let engine = if summary.hosted_turns > 0 {
                "mixed"
            } else {
                "local code"
            };
            println!(
                "{}",
                json!({
                    "engine": engine,
                    "accounting": summarize_session_accounting(
                        summary.local_turns,
                        summary.hosted_turns,
                        summary.hosted_ai_calls
                    ),
                    "ai_calls": summary.hosted_ai_calls,
                    "prompt_proven": false,
                    "legacy": legacy_json,
                    "exit_code": code
                })
            );
            return Ok(Some(code));
        }
        let code = run_compiled_test_with_verbose(
            opts.cwd,
            &legacy_code_tests,
            has("--json"),
            has("--verbose"),
            super::check_options::opt_str(&plan.options, "--ports"),
            opts.env,
        );
        return Ok(Some(code));
    }
    if !hosted_only_tests.is_empty() {
        if single_request && hosted_requests_sent >= 1 {
            return Err(io::Error::other("single-request-exceeded"));
        }
        let mut base = super::build_test_check_options(plan);
        base.affected = false;
        if let Some(total_cap) = max_total_calls {
            if spent_hosted_calls >= total_cap {
                return Err(io::Error::other(format!(
                    "max-total-calls-exceeded ({spent_hosted_calls}/{total_cap})"
                )));
            }
            base.max_total_calls = Some(total_cap - spent_hosted_calls);
        }
        let mut ext = pdd_runtime::CheckOptionsExt {
            base,
            real_code: real_code_handoff(plan, opts, true),
            ..Default::default()
        };
        if has("--json") && (summary.local_turns > 0 || summary.hosted_turns > 0) {
            ext.suppress_stdout = true;
            let mut run =
                pdd_runtime::run_check_ext_captured(opts.cwd, &hosted_only_tests, &ext, opts.env);
            if run.exit_code == 0 {
                run.save_prompt_verification();
            } else if run.exit_code == 1 {
                run.save_prompt_failure();
            }
            let (code, captured) = (run.exit_code, run.stdout);
            let hosted_json: Option<Value> = captured
                .as_deref()
                .and_then(|raw| serde_json::from_str(raw.trim()).ok());
            let story_step_count = |test_path: &str| -> u64 {
                all_cases
                    .get(test_path)
                    .and_then(|t| fs::read_to_string(root.join(t.path())).ok())
                    .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
                    .and_then(|doc| {
                        doc.get("steps")
                            .and_then(Value::as_array)
                            .map(|s| s.len() as u64)
                    })
                    .filter(|&n| n > 0)
                    .unwrap_or(1)
            };
            let mut executed_hosted_paths: Vec<String> = Vec::new();
            let completed_hosted_turns = match &hosted_json {
                Some(v) => v
                    .get("rows")
                    .and_then(Value::as_array)
                    .map(|rows| {
                        rows.iter()
                            .filter(|row| {
                                matches!(
                                    row.get("state").and_then(Value::as_str),
                                    Some("passed" | "failed")
                                )
                            })
                            .map(|row| {
                                if let Some(tp) = row.get("test").and_then(Value::as_str) {
                                    executed_hosted_paths.push(tp.to_owned());
                                }
                                let is_passed =
                                    row.get("state").and_then(Value::as_str) == Some("passed");
                                row.get("steps")
                                    .and_then(Value::as_array)
                                    .map(|s| s.len() as u64)
                                    .or_else(|| row.get("turns").and_then(Value::as_u64))
                                    .or_else(|| {
                                        if is_passed {
                                            row.get("test")
                                                .and_then(Value::as_str)
                                                .map(story_step_count)
                                        } else {
                                            // Do not assume unexecuted trailing steps ran on a failed row.
                                            Some(1)
                                        }
                                    })
                                    .filter(|&n| n > 0)
                                    .unwrap_or(1)
                            })
                            .sum()
                    })
                    .unwrap_or_else(|| {
                        if code == 0 {
                            executed_hosted_paths.extend(hosted_only_tests.iter().cloned());
                            hosted_only_tests.iter().map(|p| story_step_count(p)).sum()
                        } else {
                            0
                        }
                    }),
                None => 0,
            };
            if completed_hosted_turns > 0 {
                for (owner, reason) in &hosted_reasons {
                    if !executed_hosted.contains(owner) {
                        eprintln!("{owner}: Interpreter ({reason})");
                    }
                }
                for path in &executed_hosted_paths {
                    eprintln!("{path}: Interpreter");
                }
                summary.hosted_turns += completed_hosted_turns;
                let batch_calls = hosted_json.as_ref().and_then(|v| {
                    v.get("ai_calls")
                        .and_then(Value::as_u64)
                        .or_else(|| v.pointer("/usage/calls").and_then(Value::as_u64))
                        .or_else(|| v.pointer("/usage/ai_calls").and_then(Value::as_u64))
                });
                match (summary.hosted_ai_calls, batch_calls) {
                    (Some(prev), Some(n)) => summary.hosted_ai_calls = Some(prev + n),
                    (_, None) => summary.hosted_ai_calls = None,
                    (None, _) => {}
                }
            }
            let engine = if summary.hosted_turns > 0 {
                "mixed"
            } else {
                "local code"
            };
            println!(
                "{}",
                merge_extra_json(
                    json!({
                        "engine": engine,
                        "accounting": summarize_session_accounting(
                            summary.local_turns,
                            summary.hosted_turns,
                            summary.hosted_ai_calls
                        ),
                        "ai_calls": summary.hosted_ai_calls,
                        "prompt_proven": false,
                        "hosted": hosted_json,
                        "exit_code": code
                    }),
                    extras.stale_summary,
                )
            );
            return Ok(Some(code));
        }
        for (owner, reason) in &hosted_reasons {
            if !executed_hosted.contains(owner) {
                eprintln!("{owner}: Interpreter ({reason})");
            }
        }
        for path in &hosted_only_tests {
            eprintln!("{path}: Interpreter");
        }
        return Ok(Some(pdd_runtime::run_check_ext(
            opts.cwd,
            &hosted_only_tests,
            &ext,
            opts.env,
        )));
    }
    if has("--json") {
        let engine = if summary.hosted_turns > 0 {
            "mixed"
        } else {
            "local code"
        };
        println!(
            "{}",
            merge_extra_json(
                json!({
                    "engine": engine,
                    "accounting": summarize_session_accounting(
                        summary.local_turns,
                        summary.hosted_turns,
                        summary.hosted_ai_calls
                    ),
                    "ai_calls": summary.hosted_ai_calls,
                    "prompt_proven": false,
                    "exit_code": 0
                }),
                extras.stale_summary,
            )
        )
    }
    Ok(Some(0))
}

fn unit_missing(now: &Snapshot) -> bool {
    now.unit().owned().is_empty()
}

fn strip_windows_verbatim_path(path: PathBuf) -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(s) = path.to_str() {
            if let Some(stripped) = s.strip_prefix(r"\\?\") {
                if !stripped.starts_with(r"UNC\") {
                    return PathBuf::from(stripped);
                }
            }
        }
    }
    path
}

fn is_safe_handoff_rel_path(path: &str) -> bool {
    if path.is_empty()
        || path.len() > 1024
        || path.contains('\0')
        || Path::new(path).is_absolute()
        || path.starts_with('/')
        || path.starts_with('\\')
    {
        return false;
    }
    let bytes = path.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    !path.split(['/', '\\']).any(|seg| seg == "..")
}

fn sha256_file_contained(canon_root: &Path, rel: &str) -> Option<String> {
    const MAX_HANDOFF_HASH_FILE_BYTES: u64 = 64 * 1024 * 1024;
    if !is_safe_handoff_rel_path(rel) {
        return None;
    }
    let target = fs::canonicalize(canon_root.join(rel)).ok()?;
    let target = strip_windows_verbatim_path(target);
    if !target.starts_with(canon_root) || target == canon_root {
        return None;
    }
    let meta = fs::metadata(&target).ok()?;
    if !meta.is_file() || meta.len() > MAX_HANDOFF_HASH_FILE_BYTES {
        return None;
    }
    let bytes = fs::read(&target).ok()?;
    if bytes.len() as u64 > MAX_HANDOFF_HASH_FILE_BYTES {
        return None;
    }
    Some(hex::encode(Sha256::digest(&bytes)))
}

fn collect_unit_operations(
    canon_root: &Path,
    owner: &str,
    target: &Value,
    found: &DiscoveredProject,
) -> Vec<String> {
    let mut ops = BTreeSet::new();
    if let Some(arr) = target.get("operations").and_then(Value::as_array) {
        for v in arr {
            if let Some(op) = v.as_str().filter(|s| !s.is_empty() && !s.contains('\0')) {
                ops.insert(op.to_owned());
            }
        }
    }
    if let Some(mod_ops) = target
        .pointer("/setup/modules")
        .and_then(Value::as_object)
        .and_then(|m| m.get(owner))
        .and_then(|entry| entry.get("operations"))
        .and_then(Value::as_object)
    {
        for op in mod_ops.keys() {
            if !op.is_empty() && !op.contains('\0') {
                ops.insert(op.clone());
            }
        }
    }
    if ops.is_empty() {
        if let Ok(prompt_src) = fs::read_to_string(canon_root.join(owner)) {
            for op in extract_prose_operations(&prompt_src) {
                if !op.is_empty() && !op.contains('\0') {
                    ops.insert(op);
                }
            }
        }
        for test in found.tests() {
            if let Some(doc) = test.doc() {
                if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
                    let default_entry = doc.get("entry_path").and_then(Value::as_str);
                    for step in steps {
                        let step_entry = step
                            .get("entry_path")
                            .and_then(Value::as_str)
                            .or(default_entry);
                        if step_entry == Some(owner) {
                            if let Some(op) = step
                                .get("operation")
                                .or_else(|| step.get("op"))
                                .and_then(Value::as_str)
                                .filter(|s| !s.is_empty() && !s.contains('\0'))
                            {
                                ops.insert(op.to_owned());
                            }
                        }
                    }
                }
            }
        }
    }
    ops.into_iter().collect()
}

pub(crate) fn is_ci_env(env: &BTreeMap<String, String>) -> bool {
    env.get("CI")
        .is_some_and(|v| !v.is_empty() && v != "0" && !v.eq_ignore_ascii_case("false"))
}

fn is_hosted_only_selector(plan: &ParsedPlan, is_check: bool) -> bool {
    let has = |s: &str| plan.options.contains_key(s);
    let requested = plan.options.get("--target").and_then(|t| t.as_str());
    let is_door_check = has("--door-check") || plan.command_id == "door.check";
    let check_blockers_only = is_check
        && [
            "--lint",
            "--local",
            "--files",
            "--read",
            "--retry",
            "--explain-bindings",
            "--reconcile",
            "--reconcile-stale",
        ]
        .iter()
        .any(|s| has(s));
    check_blockers_only
        || (is_check
            && (has("--lf")
                || has("--step")
                || has("--journeys")
                || has("--scenario-only")
                || (has("--single-request") && !has("--jit"))
                || ((has("--cache-clear") || has("--fresh"))
                    && !has("--jit")
                    && requested.is_none())))
        || (!is_check && has("--fresh") && !has("--jit") && !is_door_check)
}

fn parse_target_door_setup(target: &Value) -> io::Result<Option<DoorSetup>> {
    if target["kind"].as_str() != Some("door") {
        if target.get("setup").is_some() {
            return Err(io::Error::other("wrong-boundary"));
        }
        return Ok(None);
    }
    let has_explicit_setup = target.get("setup").is_some();
    let has_fixed_time = target.get("fixed_time").and_then(Value::as_str).is_some();
    if !has_explicit_setup && !has_fixed_time {
        return Ok(None);
    }
    let mut setup: DoorSetup = match target.get("setup") {
        Some(raw) => serde_json::from_value(raw.clone())
            .map_err(|_| io::Error::other("door-invalid-setup"))?,
        None => DoorSetup::default(),
    };
    if setup.declared_errors.is_empty() {
        if let Some(arr) = target.get("errors").and_then(Value::as_array) {
            let mut errs = BTreeSet::new();
            for code in arr.iter().filter_map(Value::as_str) {
                if !code.is_empty() && !code.starts_with("door-") {
                    errs.insert(code.to_owned());
                }
            }
            setup.declared_errors = errs.into_iter().collect();
        }
    }
    if setup.fixed_time.is_none() {
        setup.fixed_time = target
            .get("fixed_time")
            .and_then(Value::as_str)
            .map(String::from);
    }
    validate_door_setup(&setup, None)?;
    // Preserve explicit `"setup": {}` so adapters awaiting a setup frame still receive it.
    if has_explicit_setup || setup != DoorSetup::default() {
        Ok(Some(setup))
    } else {
        Ok(None)
    }
}

fn unit_toolchain_id(target: &Value) -> io::Result<String> {
    let base = format!("pdd-{}", env!("CARGO_PKG_VERSION"));
    if let Some(setup) = parse_target_door_setup(target)? {
        let bytes = serde_json::to_vec(&setup).map_err(io::Error::other)?;
        let digest = hex::encode(Sha256::digest(&bytes));
        return Ok(format!("{base}#setup:{}", &digest[..16]));
    }
    Ok(base)
}

fn open_executor_with_setup(workspace: &Workspace, target: &Value) -> io::Result<Opening> {
    match parse_target_door_setup(target)? {
        Some(setup) => Ok(Opening::from((workspace.clone(), setup))),
        None => Ok(Opening::from(workspace.clone())),
    }
}

fn hash_dirty_dir_recursive(hasher: &mut Sha256, dir: &Path, depth: usize) -> io::Result<()> {
    if depth > 32 {
        return Err(io::Error::other("dirty-dir-depth"));
    }
    hasher.update(b"dir-begin\0");
    // Never spawn `git` inside an untrusted nested repository (its `.git/config` could run
    // hooks/fsmonitor/clean filters). Hash `.git/HEAD` bytes as a plain file read if present,
    // then hash all non-`.git` files and subdirectories directly.
    let nested_git_head = dir.join(".git").join("HEAD");
    if let Ok(meta) = fs::symlink_metadata(&nested_git_head) {
        if meta.is_file() && meta.len() <= 4096 {
            hasher.update(b"nested-head\0");
            let mut file = fs::File::open(&nested_git_head)?;
            io::copy(&mut file, hasher)?;
            hasher.update(b"\0");
        }
    }
    let mut children: Vec<(String, PathBuf)> = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name == ".git" {
            continue;
        }
        children.push((name, entry.path()));
    }
    children.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, child) in children {
        hasher.update(b"child\0");
        hasher.update(name.as_bytes());
        hasher.update(b"\0");
        let meta = fs::symlink_metadata(&child)?;
        if meta.file_type().is_symlink() {
            hasher.update(b"symlink\0");
            let target = fs::read_link(&child)?;
            hasher.update(target.to_string_lossy().as_bytes());
            hasher.update(b"\0");
        } else if meta.is_file() {
            hasher.update(b"file\0");
            hasher.update(meta.len().to_le_bytes());
            let mut file = fs::File::open(&child)?;
            io::copy(&mut file, hasher)?;
            hasher.update(b"\0");
        } else if meta.is_dir() {
            hash_dirty_dir_recursive(hasher, &child, depth + 1)?;
        } else {
            return Err(io::Error::other("dirty-special-file"));
        }
    }
    hasher.update(b"dir-end\0");
    Ok(())
}

fn hash_dirty_workspace_path(
    hasher: &mut Sha256,
    base_dir: &Path,
    rel: &[u8],
    depth: usize,
) -> io::Result<()> {
    hasher.update(b"path\0");
    hasher.update(rel);
    hasher.update(b"\0");
    let rel_str = std::str::from_utf8(rel).map_err(|_| io::Error::other("dirty-nonutf8"))?;
    let trimmed = rel_str.trim_end_matches('/');
    if !is_safe_handoff_rel_path(trimmed) {
        return Err(io::Error::other("dirty-unsafe-path"));
    }
    // Walk relative path components from base_dir without crossing symlinked parent dirs.
    let mut cur = base_dir.to_path_buf();
    let comps: Vec<&str> = trimmed
        .split(['/', '\\'])
        .filter(|s| !s.is_empty() && *s != ".")
        .collect();
    for parent_seg in comps.iter().take(comps.len().saturating_sub(1)) {
        cur.push(parent_seg);
        match fs::symlink_metadata(&cur) {
            Ok(pm) if pm.file_type().is_symlink() => {
                hasher.update(b"symlink-parent\0");
                let target = fs::read_link(&cur)?;
                hasher.update(target.to_string_lossy().as_bytes());
                hasher.update(b"\0");
                return Ok(());
            }
            Ok(_) => {}
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                hasher.update(b"missing\0");
                return Ok(());
            }
            Err(err) => return Err(err),
        }
    }
    let full = base_dir.join(trimmed);
    let meta = match fs::symlink_metadata(&full) {
        Ok(m) => m,
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            hasher.update(b"missing\0");
            return Ok(());
        }
        Err(err) => return Err(err),
    };
    if meta.file_type().is_symlink() {
        hasher.update(b"symlink\0");
        let target = fs::read_link(&full)?;
        hasher.update(target.to_string_lossy().as_bytes());
        hasher.update(b"\0");
    } else if meta.is_file() {
        hasher.update(b"file\0");
        hasher.update(meta.len().to_le_bytes());
        let mut file = fs::File::open(&full)?;
        io::copy(&mut file, hasher)?;
        hasher.update(b"\0");
    } else if meta.is_dir() {
        hash_dirty_dir_recursive(hasher, &full, depth + 1)?;
    } else {
        return Err(io::Error::other("dirty-special-file"));
    }
    Ok(())
}

fn resolve_handoff_commit(
    canon_root: &Path,
    found: &DiscoveredProject,
    units: &BTreeMap<String, pdd_runtime::RealCodeUnit>,
    unit_digests: &BTreeMap<String, (String, String)>,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    let is_git_repo = canon_root.join(".git").exists();
    let mut git_head = std::process::Command::new("git");
    git_head
        .current_dir(canon_root)
        .args(["rev-parse", "--verify", "HEAD"]);
    if let Some(path) = env.get("PATH") {
        git_head.env("PATH", path);
    }
    let head = git_head
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .filter(|s| (s.len() == 40 || s.len() == 64) && s.bytes().all(|b| b.is_ascii_hexdigit()));

    let mut git_status = std::process::Command::new("git");
    git_status.current_dir(canon_root).args([
        "status",
        "--porcelain=v1",
        "-z",
        "--untracked-files=all",
        "--ignore-submodules=all",
    ]);
    if let Some(path) = env.get("PATH") {
        git_status.env("PATH", path);
    }
    let status_bytes = git_status
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| o.stdout);

    // Fail closed if Git status failed inside a Git repository (never emit a partial dirty hash).
    if (is_git_repo || head.is_some()) && status_bytes.is_none() {
        return None;
    }

    if let (Some(ref sha), Some(ref st)) = (&head, &status_bytes) {
        if st.is_empty() {
            return Some(sha.to_ascii_lowercase());
        }
    }

    let mut hasher = Sha256::new();
    hasher.update(b"dirty-v4\0");
    hasher.update(head.as_deref().unwrap_or("no-head").as_bytes());
    hasher.update(b"\0");
    if let Some(st) = status_bytes.as_deref() {
        hasher.update(st);
        hasher.update(b"\0");
        let mut entries = st.split(|&b| b == 0);
        while let Some(entry) = entries.next() {
            if entry.len() < 4 {
                continue;
            }
            let x = entry[0];
            let y = entry[1];
            let path_bytes = &entry[3..];
            hash_dirty_workspace_path(&mut hasher, canon_root, path_bytes, 0).ok()?;
            if matches!(x, b'R' | b'C') || matches!(y, b'R' | b'C') {
                if let Some(orig) = entries.next() {
                    hasher.update(b"orig\0");
                    hasher.update(orig);
                    hasher.update(b"\0");
                }
            }
        }
    } else {
        // Non-Git workspace: hash all visible project files (prompts, stories, tests, code, config).
        let mut project_files: BTreeSet<String> = found.visible().iter().cloned().collect();
        if canon_root.join("pdd.json").exists() {
            project_files.insert("pdd.json".to_owned());
        }
        for rel in project_files {
            hash_dirty_workspace_path(&mut hasher, canon_root, rel.as_bytes(), 0).ok()?;
        }
    }
    hasher.update(b"units\0");
    for (prompt, unit) in units {
        hasher.update(prompt.as_bytes());
        hasher.update(b"\0");
        if let Some((prompt_hash, proof_hash)) = unit_digests.get(prompt) {
            hasher.update(prompt_hash.as_bytes());
            hasher.update(b"\0");
            hasher.update(proof_hash.as_bytes());
            hasher.update(b"\0");
        }
        hasher.update(unit.kind.as_bytes());
        hasher.update(b"\0");
        hasher.update(unit.cwd.as_bytes());
        hasher.update(b"\0");
        for arg in &unit.program {
            hasher.update(arg.as_bytes());
            hasher.update(b"\0");
        }
        for (file, hash) in &unit.file_hashes {
            hasher.update(file.as_bytes());
            hasher.update(b"=");
            hasher.update(hash.as_bytes());
            hasher.update(b"\0");
        }
        if let Some(setup) = &unit.setup {
            let setup_bytes = serde_json::to_vec(setup).ok()?;
            hasher.update(&setup_bytes);
            hasher.update(b"\0");
        }
    }
    let digest = hex::encode(hasher.finalize());
    Some(format!("dirty:{}", &digest[..32]))
}

/// Builds the host-to-client `RealCodeHandoff` payload for a mixed Check or Try run.
/// Fails closed (returns `None`) whenever opt-out flags apply, workspace trust is missing,
/// or zero units are currently authorized for local execution by the unified tracker.
/// Return the set of prompt paths whose current `pdd test` invocation will route to local
/// Code-Space execution, so `pdd test --stale` requires code evidence rather than hosted-only
/// proof for those prompts.
pub(super) fn local_code_required_prompts(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
) -> BTreeSet<String> {
    real_code_handoff(plan, opts, true)
        .map(|h| h.units.into_keys().collect())
        .unwrap_or_default()
}

pub(crate) fn real_code_handoff(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    is_check: bool,
) -> Option<pdd_runtime::RealCodeHandoff> {
    let has = |s: &str| plan.options.contains_key(s);
    if has("--no-jit")
        || has("--interpreter-only")
        || has("--mock")
        || crate::live_local::cli_bridge::has_explicit_local_proof_flags(&plan.options)
        || has("--host-mode")
        || has("--surfaces")
    {
        return None;
    }
    if plan
        .options
        .get("--target")
        .and_then(|v| v.as_str())
        .is_some()
    {
        return None;
    }
    if is_hosted_only_selector(plan, is_check) {
        return None;
    }
    if !is_check && (has("--stop") || has("--save-last")) {
        return None;
    }

    let root = git_root(opts.cwd).unwrap_or_else(|| opts.cwd.to_path_buf());
    let canon_root = strip_windows_verbatim_path(fs::canonicalize(&root).ok()?);
    let worktree = canon_root.to_str()?.to_owned();
    if worktree.is_empty() || worktree.len() > 1024 || worktree.contains('\0') {
        return None;
    }

    let config = load_code_config(&root, None);
    if !config.present || !config.valid {
        return None;
    }
    let mut targets = serde_json::Map::new();
    for (k, v) in config.entries {
        if is_jit_target(&v) {
            targets.insert(k, v);
        }
    }
    for (k, v) in config.targets {
        if is_jit_target(&v) {
            targets.insert(k, v);
        }
    }
    if targets.is_empty() || !Workspace::has_stored_state(&root) {
        return None;
    }

    let mut bindings = BTreeMap::new();
    for (owner, target) in &targets {
        if is_interpret_only(target) {
            continue;
        }
        let Ok(b) = binding(target) else {
            return None;
        };
        bindings.insert(owner.clone(), b);
    }
    if bindings.is_empty() {
        return None;
    }
    let workspace = Workspace::open(&root, bindings).ok()?;
    let found = discover_project(&root, false).ok()?;
    let ci = has("--ci") || is_ci_env(opts.env);
    // Mixed/hosted Try fallback must never authorize `unverified` units (reserved strictly for
    // local code-only `--dev` Try handled directly by `code_jit::dispatch`).
    let dev = false;
    let surf = if is_check { "test" } else { "prompt" };

    let mut units = BTreeMap::new();
    let mut unit_digests = BTreeMap::new();
    for (owner, target) in &targets {
        if is_interpret_only(target) || !is_safe_handoff_rel_path(owner) {
            continue;
        }
        let Ok(b) = workspace.binding(owner) else {
            continue;
        };
        if validate_binding(b).is_err() {
            continue;
        }
        let Ok(paths) = serde_json::from_value::<Vec<String>>(
            target.get("inputs").cloned().unwrap_or(json!([])),
        ) else {
            continue;
        };
        let Ok(toolchain) = unit_toolchain_id(target) else {
            continue;
        };
        let mut unit = Unit::discover(&found, owner, paths, toolchain);
        let unowned = unit.owned().is_empty() && target["unowned"] == true;
        if unowned {
            let Ok(sources) = serde_json::from_value::<BTreeSet<String>>(target["sources"].clone())
            else {
                continue;
            };
            unit = unit.with_unowned_sources(sources);
        }
        let Ok(snapshot) = unit.capture(&root) else {
            continue;
        };
        let policy = Policy {
            declared_unowned: unowned,
            ..Default::default()
        };
        let Ok(trust) = workspace.workspace_trust(owner, &snapshot) else {
            continue;
        };
        let Ok(history) = workspace.history(owner) else {
            continue;
        };
        let receipt = trust.receipt.as_ref();
        if trust.failed_contract
            || trust.lost_baseline
            || receipt.is_some_and(|r| r.failed(&snapshot))
            || matches!(trust.route, Route::Interpreter | Route::Blocked)
        {
            continue;
        }
        if let Some(h) = history.as_ref() {
            if matches!(h.phase, Phase::Blocked | Phase::Conflict | Phase::Held)
                || h.failure.is_some()
            {
                continue;
            }
        }
        let baseline = receipt
            .map(Receipt::baseline)
            .or(trust.prior_baseline.as_ref());
        let decision = classify_code_unit_freshness(baseline, Ok(&snapshot), receipt, policy);
        let state = decision.state;
        let state_label = match state {
            State::Ready if trust.route == Route::Local => "ready",
            State::DeclaredUnowned => "declared-unowned",
            State::Unverified if dev => {
                let code_rev = snapshot.code_revision();
                let allowed = history.as_ref().is_some_and(|h| {
                    h.unit == *owner
                        && h.code == code_rev
                        && h.prompt == snapshot.prompt_hash
                        && h.state == State::Unverified
                        && !matches!(h.phase, Phase::Blocked | Phase::Conflict | Phase::Held)
                });
                if !allowed {
                    continue;
                }
                "unverified"
            }
            _ => continue,
        };
        let turn = Turn {
            surface: surf.into(),
            boundary: Some(b.kind.clone()),
            ci,
            dev,
            all_ready: state == State::Ready,
            ..Default::default()
        };
        if route_session_turn(state, &turn).route != "local code" {
            continue;
        }

        let Ok(setup) = parse_target_door_setup(target) else {
            continue;
        };
        let required = Required {
            stem: owner.clone(),
            snapshot: snapshot.clone(),
            policy,
        };
        if !is_build_warm(&workspace, &required, setup.as_ref()) {
            continue;
        }

        let (unit_cwd_path, unit_cwd) =
            if let Some(rel_cwd) = target.get("cwd").and_then(Value::as_str) {
                if !is_safe_handoff_rel_path(rel_cwd) {
                    continue;
                }
                let Ok(canon_cwd) = fs::canonicalize(canon_root.join(rel_cwd)) else {
                    continue;
                };
                let canon_cwd = strip_windows_verbatim_path(canon_cwd);
                if !canon_cwd.starts_with(&canon_root) || !canon_cwd.is_dir() {
                    continue;
                }
                let Some(cwd_str) = canon_cwd.to_str() else {
                    continue;
                };
                (canon_cwd.clone(), cwd_str.to_owned())
            } else {
                (canon_root.clone(), worktree.clone())
            };

        let Ok((program, start_files)) = resolve_handoff_program(&canon_root, &unit_cwd_path, b)
        else {
            continue;
        };

        let unit_env: BTreeMap<String, String> = b
            .env
            .iter()
            .filter_map(|k| opts.env.get(k).map(|v| (k.clone(), v.clone())))
            .collect();

        let mut file_set: BTreeSet<String> = snapshot
            .unit()
            .owned()
            .iter()
            .map(|f| f.replace('\\', "/"))
            .collect();
        if let Some(target_file) = target
            .get("file")
            .and_then(Value::as_str)
            .filter(|s| is_safe_handoff_rel_path(s))
        {
            file_set.insert(target_file.replace('\\', "/"));
        }
        for start_file in start_files {
            file_set.insert(start_file);
        }
        let mut setup_pin_mismatch = false;
        let mut setup_referenced: BTreeSet<String> = BTreeSet::new();
        if let Some(s) = &setup {
            if let Some(sf) = s.file.as_deref() {
                if !is_safe_handoff_rel_path(sf) {
                    continue;
                }
                let norm = sf.replace('\\', "/");
                setup_referenced.insert(norm.clone());
                file_set.insert(norm);
            }
            for m in s.modules.values() {
                if m.swap.is_none() {
                    if !is_safe_handoff_rel_path(&m.file) {
                        setup_pin_mismatch = true;
                        break;
                    }
                    let norm = m.file.replace('\\', "/");
                    setup_referenced.insert(norm.clone());
                    file_set.insert(norm);
                }
                for target_type in m.errors.values() {
                    if let Some((err_file, _)) = target_type.split_once('#') {
                        if !is_safe_handoff_rel_path(err_file) {
                            setup_pin_mismatch = true;
                            break;
                        }
                        let norm = err_file.replace('\\', "/");
                        setup_referenced.insert(norm.clone());
                        file_set.insert(norm);
                    }
                }
                if setup_pin_mismatch {
                    break;
                }
            }
            if let Some(explicit_hashes) = &s.file_hashes {
                for fp in explicit_hashes.keys() {
                    if !is_safe_handoff_rel_path(fp) {
                        setup_pin_mismatch = true;
                        break;
                    }
                    file_set.insert(fp.replace('\\', "/"));
                }
            }
        }
        if setup_pin_mismatch {
            continue;
        }

        let files: Vec<String> = file_set.into_iter().collect();
        let mut file_hashes = BTreeMap::new();
        let mut hash_failed = false;
        for f in &files {
            match sha256_file_contained(&canon_root, f) {
                Some(h) => {
                    file_hashes.insert(f.clone(), h);
                }
                None => {
                    hash_failed = true;
                    break;
                }
            }
        }
        if hash_failed {
            continue;
        }
        if let Some(explicit_hashes) = setup.as_ref().and_then(|s| s.file_hashes.as_ref()) {
            let pins_match = explicit_hashes.iter().all(|(fp, expected)| {
                let norm = fp.replace('\\', "/");
                file_hashes
                    .get(&norm)
                    .is_some_and(|actual| actual.eq_ignore_ascii_case(expected))
            });
            if !pins_match {
                continue;
            }
        }
        // Directory-target or omitted-target Python doors require complete `setup.file_hashes`
        // covering every referenced non-swapped/error file; skip only this invalid unit rather
        // than rejecting the entire handoff later in `RealCodeHandoff::is_valid`.
        if pdd_runtime::code_jit::is_bundled_python_door_without_file_target(
            &canon_root,
            &b.kind,
            &program,
        ) {
            let Some(explicit_hashes) = setup.as_ref().and_then(|s| s.file_hashes.as_ref()) else {
                continue;
            };
            if explicit_hashes.is_empty() {
                continue;
            }
            let normalized_pins: BTreeSet<String> = explicit_hashes
                .keys()
                .map(|fp| fp.replace('\\', "/"))
                .collect();
            if setup_referenced.is_empty()
                || !setup_referenced
                    .iter()
                    .all(|rf| normalized_pins.contains(rf))
            {
                continue;
            }
        }
        let operations = collect_unit_operations(&canon_root, owner, target, &found);

        unit_digests.insert(
            owner.clone(),
            (snapshot.prompt_hash.clone(), snapshot.proof_hash.clone()),
        );
        units.insert(
            owner.clone(),
            pdd_runtime::RealCodeUnit {
                prompt: owner.clone(),
                state: state_label.to_owned(),
                kind: b.kind.clone(),
                program,
                cwd: unit_cwd,
                env: unit_env,
                operations,
                files,
                file_hashes,
                setup,
            },
        );
    }

    if units.is_empty() {
        return None;
    }
    let commit = resolve_handoff_commit(&canon_root, &found, &units, &unit_digests, opts.env)?;
    let handoff = pdd_runtime::RealCodeHandoff {
        schema_version: pdd_runtime::REAL_CODE_HANDOFF_SCHEMA_VERSION.to_owned(),
        commit,
        worktree,
        units,
    };
    handoff.is_valid(dev).then_some(handoff)
}

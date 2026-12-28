// Prompt: prompts/cli/compiled-test.prompt.md

//! Compiled Code Test Runner (`pdd test --target code` and `pdd test --target both`):
//! Runs Story scenarios directly against declared `cli`, `http`, or `mcp` code targets
//! (`pdd.json` `code.targets` / `code.entries` / `code.commands` or interface `implementation`),
//! supporting `--ports real`, `shell: false`, stateful HTTP/MCP sessions, `$step_result`
//! chaining, and exact arbitrary-precision `BigInt` JSON (`#3650`, `#3651`, `#3777`).

pub mod binding;
pub mod blind_build;
pub mod checks;
pub mod ergonomics;
pub use pdd_core::scenario::exact_json;
pub mod target_both;
pub mod transports;

use binding::{load_code_config, resolve_code_binding, validate_command_spec, CodeBinding};
use checks::{
    evaluate_code_check, resolve_step_input_refs, CodeCheckResult, PriorStepOutcome,
    StepObservation,
};
use exact_json::{stringify_exact_json, stringify_exact_json_pretty, BigInt, ExactValue};
use pdd_core::discovery::story_plan::{
    plan as plan_story_tests, summarize, PlanOptions, RunResults, StoryPlan, Verdict,
    NAMED_CRITERIA_WARNING,
};
use pdd_core::discovery::{
    discover_project, read_prompt, select_tests, AffectedCiMode, DiscoveredProject, MatchedTest,
};
use pdd_core::ownership::normalize_candidate_rel;
use pdd_core::verification_records::{VerificationRun, VerificationScope};
use pdd_infra::git::{git_root, resolve_commit};
use pdd_infra::subprocess::{run_direct_command, write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use transports::{
    build_http_request, parse_http_route_title, run_cli_step, HttpSession, McpSession,
    TransportOutcome,
};

const CLI_RESULT_PATHS: &[&str] = &["", "/stdout", "/stderr", "/exit_code"];

#[derive(Debug, Clone, Default)]
pub struct CodeTestOptions {
    pub implementation_root: Option<PathBuf>,
    pub dry: bool,
    pub ports: Option<String>,
    pub affected_mode: Option<AffectedCiMode>,
    pub selected_code_scenarios: Option<Vec<String>>,
    pub affected_fallback_reason: Option<String>,
    pub exclude_fixture_projects: Option<bool>,
    pub stale_summary: Option<Value>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CodeScenarioStepPlan {
    pub runnable_step_ids: Vec<String>,
    pub skipped_prompt_only_ids: Vec<String>,
    pub skipped_prompt_only: usize,
    pub eligible_for_code_record: bool,
    pub empty_exit_code: i32,
}

/// Partitions a scenario's ordered `steps` for `pdd test --target code` into code-runnable
/// steps and inline `"target": "prompt"` steps, and determines whether the scenario may
/// emit a `code` verification record.
pub fn plan_code_scenario_steps(
    steps: &[Value],
    affected_mode: Option<AffectedCiMode>,
) -> CodeScenarioStepPlan {
    if affected_mode == Some(AffectedCiMode::PromptOnly) {
        return CodeScenarioStepPlan {
            runnable_step_ids: Vec::new(),
            skipped_prompt_only_ids: Vec::new(),
            skipped_prompt_only: 0,
            eligible_for_code_record: false,
            empty_exit_code: 0,
        };
    }

    let mut runnable_step_ids = Vec::new();
    let mut skipped_prompt_only_ids = Vec::new();
    for (index, step) in steps.iter().enumerate() {
        let step_id = step
            .get("step_id")
            .or_else(|| step.get("id"))
            .and_then(Value::as_str)
            .filter(|s| !s.trim().is_empty())
            .map(String::from)
            .unwrap_or_else(|| format!("step-{}", index + 1));
        if step.get("target").and_then(Value::as_str) == Some("prompt") {
            skipped_prompt_only_ids.push(step_id);
        } else {
            runnable_step_ids.push(step_id);
        }
    }
    let skipped_prompt_only = skipped_prompt_only_ids.len();
    let eligible_for_code_record = skipped_prompt_only == 0 && !runnable_step_ids.is_empty();
    let empty_exit_code = if runnable_step_ids.is_empty() { 5 } else { 0 };
    CodeScenarioStepPlan {
        runnable_step_ids,
        skipped_prompt_only_ids,
        skipped_prompt_only,
        eligible_for_code_record,
        empty_exit_code,
    }
}

#[derive(Debug, Clone)]
pub struct RecordedRunEntry {
    pub story: String,
    pub scenario: String,
    pub step_id: String,
    pub entry_path: String,
    pub operation: String,
    pub kind: String,
    pub binding: CodeBinding,
    pub words: Vec<String>,
    pub input: ExactValue,
    pub input_schema: Value,
}

pub struct CodeTestExecution {
    executed: bool,
    legacy_criteria: bool,
    pub exit: i32,
    pub report: Option<ExactValue>,
    pub runs: Vec<RecordedRunEntry>,
    pub error: Option<String>,
    pub root: Option<PathBuf>,
    pub found: Option<DiscoveredProject>,
    pub selected: Vec<MatchedTest>,
    verification: Option<VerificationRun>,
}

pub(crate) fn merge_json_extra(raw_json: &str, extra: &Value) -> String {
    if let (Ok(mut base), Some(extra_map)) =
        (serde_json::from_str::<Value>(raw_json), extra.as_object())
    {
        if let Some(base_map) = base.as_object_mut() {
            for (k, v) in extra_map {
                base_map.entry(k.clone()).or_insert_with(|| v.clone());
            }
            if let Ok(out) = serde_json::to_string(&base) {
                return out;
            }
        }
    }
    raw_json.to_string()
}

pub fn parse_safe_cli_command(command: &str) -> Option<Vec<String>> {
    validate_command_spec(&Value::String(command.to_string()), false).ok()
}

fn unrun_step(step_id: &str, reason: &str) -> ExactValue {
    ExactValue::Object(vec![
        (
            "step_id".to_string(),
            ExactValue::String(step_id.to_string()),
        ),
        (
            "status".to_string(),
            ExactValue::String("not run".to_string()),
        ),
        ("reason".to_string(), ExactValue::String(reason.to_string())),
    ])
}

fn skipped_prompt_only_step(step_id: &str) -> ExactValue {
    ExactValue::Object(vec![
        (
            "step_id".to_string(),
            ExactValue::String(step_id.to_string()),
        ),
        (
            "status".to_string(),
            ExactValue::String("skipped_prompt_only".to_string()),
        ),
        (
            "reason".to_string(),
            ExactValue::String(
                "Step marked \"target\": \"prompt\" (Prompt-Space-only).".to_string(),
            ),
        ),
    ])
}

fn missing_command_msg(entry: &str) -> String {
    format!(
        "CLI implementation command is missing or unsupported. {entry} has no Runtime interface, so add \"code\": {{\"commands\": {{\"{entry}\": \"COMMAND\"}}}} to pdd.json (whitespace-separated argv, no shell)."
    )
}

fn plain_cli_input_schema() -> Value {
    serde_json::json!({
        "type": "object",
        "properties": {
            "argv": { "type": "array", "items": { "type": "string" } },
            "stdin": { "type": "string" }
        },
        "required": ["argv"],
        "additionalProperties": false
    })
}

fn plain_http_input_schema() -> Value {
    serde_json::json!({
        "type": "object",
        "properties": {
            "method": { "type": "string" },
            "path": { "type": "string" },
            "query": { "type": "object" },
            "headers": { "type": "object" },
            "params": { "type": "object" },
            "body": {}
        },
        "additionalProperties": false
    })
}

fn is_valid_cli_input(input: &ExactValue) -> bool {
    let Some(entries) = input.as_object() else {
        return false;
    };
    if !entries.iter().all(|(k, _)| k == "argv" || k == "stdin") {
        return false;
    }
    let Some(argv) = input.get("argv").and_then(ExactValue::as_array) else {
        return false;
    };
    if !argv.iter().all(|x| x.as_str().is_some()) {
        return false;
    }
    if let Some(stdin) = input.get("stdin") {
        if stdin.as_str().is_none() {
            return false;
        }
    }
    true
}

fn has_world_or_calls_check(checks: &[ExactValue]) -> bool {
    checks.iter().any(|c| {
        matches!(
            c.get("target").and_then(ExactValue::as_str),
            Some("world" | "calls")
        ) || matches!(
            c.get("ref_target").and_then(ExactValue::as_str),
            Some("world" | "calls")
        ) || matches!(
            c.get("value")
                .and_then(|v| v.get("ref_target"))
                .and_then(ExactValue::as_str),
            Some("world" | "calls")
        )
    })
}

struct StepPlan {
    kind: String,
    binding: CodeBinding,
    entry: Option<Map<String, Value>>,
    input_schema: Value,
}

fn validate_step_plan(
    step: &ExactValue,
    doc: &ExactValue,
    found: &DiscoveredProject,
    root: &Path,
    code_config: &binding::CodeConfig,
    ports_override: Option<&str>,
) -> Result<StepPlan, ExactValue> {
    let step_id = step
        .get("step_id")
        .and_then(ExactValue::as_str)
        .unwrap_or("");
    let initial_world = doc.get("initial_world");
    let simulation = doc.get("simulation");
    if (initial_world.is_some() && !initial_world.is_some_and(ExactValue::is_object))
        || (simulation.is_some() && !simulation.is_some_and(ExactValue::is_object))
    {
        return Err(unrun_step(
            step_id,
            "Scenario world and port simulation are not supported.",
        ));
    }

    let entry_path = step
        .get("entry_path")
        .and_then(ExactValue::as_str)
        .unwrap_or("");
    let operation = step
        .get("operation")
        .and_then(ExactValue::as_str)
        .unwrap_or("");

    let prompt = match read_prompt(root, found.visible_set(), entry_path, found.workspace()) {
        Ok(p) => p,
        Err(_) => return Err(unrun_step(step_id, "Entry prompt is unavailable.")),
    };

    let plain = prompt.error() == Some("interface-missing") && prompt.interface_obj().is_none();
    let mut entry_opt: Option<Map<String, Value>> = None;
    let mut is_cli_conv = false;
    let mut is_http_route = false;

    if !plain {
        let Some(iface) = prompt.interface_obj() else {
            return Err(unrun_step(step_id, "Entry interface is malformed."));
        };
        let Some(entries) = iface.get("entries").and_then(Value::as_array) else {
            return Err(unrun_step(step_id, "Entry interface is malformed."));
        };
        let Some(conventions) = iface.get("conventions").and_then(Value::as_array) else {
            return Err(unrun_step(step_id, "Entry interface is malformed."));
        };
        if !entries.iter().all(Value::is_object) || !conventions.iter().all(Value::is_object) {
            return Err(unrun_step(step_id, "Entry interface is malformed."));
        }
        if let Some(res) = iface.get("resources") {
            if !res.is_array() {
                return Err(unrun_step(step_id, "Entry interface is malformed."));
            }
        }
        if let Some(calls) = iface.get("calls") {
            if !calls.is_array() {
                return Err(unrun_step(step_id, "Entry interface is malformed."));
            }
        }
        let Some((idx, ent_val)) = entries
            .iter()
            .enumerate()
            .find(|(_, e)| e.get("operation").and_then(Value::as_str) == Some(operation))
        else {
            return Err(unrun_step(step_id, "Entry is unavailable."));
        };
        let Some(ent_obj) = ent_val.as_object() else {
            return Err(unrun_step(step_id, "Entry is unavailable."));
        };
        if !ent_obj.get("input_schema").is_some_and(Value::is_object)
            || !ent_obj.get("result_schema").is_some_and(Value::is_object)
        {
            return Err(unrun_step(
                step_id,
                "Entry schemas are missing or malformed.",
            ));
        }
        is_cli_conv = ["input_schema", "result_schema"].iter().all(|key| {
            let expected_path = format!("/entries/{idx}/{key}");
            conventions.iter().any(|c| {
                c.get("path").and_then(Value::as_str) == Some(expected_path.as_str())
                    && c.get("convention").and_then(Value::as_str) == Some("cli")
            })
        });
        is_http_route = parse_http_route_title(
            ent_obj
                .get("input_schema")
                .and_then(|s| s.get("title"))
                .and_then(Value::as_str),
        )
        .is_some();
        entry_opt = Some(ent_obj.clone());
    }

    let resolved_binding = resolve_code_binding(entry_path, entry_opt.as_ref(), code_config);
    let ports_mode = ports_override
        .or_else(|| {
            resolved_binding
                .binding
                .as_ref()
                .and_then(|b| b.ports.as_deref())
        })
        .unwrap_or("sim");

    let step_checks = step
        .get("checks")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[]);

    if ports_mode != "real" {
        if let Some(ov) = step.get("simulation_overrides") {
            let is_empty = ov.as_object().is_some_and(|m| m.is_empty())
                || ov.as_array().is_some_and(|a| a.is_empty());
            if !is_empty {
                return Err(unrun_step(
                    step_id,
                    "Step simulation overrides are not supported.",
                ));
            }
        }
        let world_non_empty = initial_world
            .and_then(ExactValue::as_object)
            .is_some_and(|m| !m.is_empty());
        let sim_non_empty = simulation
            .and_then(ExactValue::as_object)
            .is_some_and(|m| !m.is_empty());
        if world_non_empty || sim_non_empty {
            return Err(unrun_step(
                step_id,
                "Scenario world and port simulation are not supported.",
            ));
        }
        if !plain {
            let has_res = prompt
                .interface_obj()
                .and_then(|i| i.get("resources"))
                .and_then(Value::as_array)
                .is_some_and(|a| !a.is_empty());
            let has_calls = prompt
                .interface_obj()
                .and_then(|i| i.get("calls"))
                .and_then(Value::as_array)
                .is_some_and(|a| !a.is_empty());
            if has_res || has_calls {
                return Err(unrun_step(
                    step_id,
                    "Entry resources or calls cannot be supplied to code.",
                ));
            }
        }
        if has_world_or_calls_check(step_checks) {
            return Err(unrun_step(
                step_id,
                "World and calls checks require a port simulator or --ports real.",
            ));
        }
    }

    let kind = resolved_binding.binding.as_ref().map(|b| b.kind.as_str());
    if kind == Some("door") {
        return Err(unrun_step(
            step_id,
            "Door target execution requires a scenario kernel door runtime.",
        ));
    }
    if !plain && is_cli_conv && kind.is_some() && kind != Some("cli") {
        return Err(unrun_step(
            step_id,
            "CLI implementation command is missing or unsupported.",
        ));
    }

    let Some(binding) = resolved_binding.binding else {
        if !plain {
            if let Some(ref err) = resolved_binding.error {
                return Err(unrun_step(
                    step_id,
                    &format!("CLI implementation command is missing or unsupported: {err}"),
                ));
            }
            if !is_cli_conv && !is_http_route {
                return Err(unrun_step(step_id, "Entry is not a CLI."));
            }
            let msg = if is_cli_conv {
                "CLI implementation command is missing or unsupported.".to_string()
            } else {
                format!("Target binding is missing for {entry_path}.")
            };
            return Err(unrun_step(step_id, &msg));
        }
        // Plain-Markdown prompt without binding: validate CLI step shape first (#3641).
        if !step.get("input").is_some_and(is_valid_cli_input) {
            return Err(unrun_step(step_id, "CLI input is unsupported."));
        }
        if step_checks.iter().any(|c| {
            c.get("target").and_then(ExactValue::as_str) == Some("result")
                && !c
                    .get("path")
                    .and_then(ExactValue::as_str)
                    .is_some_and(|p| CLI_RESULT_PATHS.contains(&p))
        }) {
            return Err(unrun_step(step_id, "A check is unsupported."));
        }
        if let Some(ref err) = resolved_binding.error {
            return Err(unrun_step(
                step_id,
                &format!("CLI implementation command is missing or unsupported: {err}"),
            ));
        }
        return Err(unrun_step(step_id, &missing_command_msg(entry_path)));
    };

    if binding.kind == "cli" {
        if step.has_key("expected_error") {
            return Err(unrun_step(step_id, "Expected-error steps are unsupported."));
        }
        if step_checks.iter().any(|c| {
            c.get("target").and_then(ExactValue::as_str) == Some("result")
                && !c
                    .get("path")
                    .and_then(ExactValue::as_str)
                    .is_some_and(|p| CLI_RESULT_PATHS.contains(&p))
        }) {
            return Err(unrun_step(step_id, "A check is unsupported."));
        }
    }

    let input_schema = entry_opt
        .as_ref()
        .and_then(|e| e.get("input_schema"))
        .cloned()
        .unwrap_or_else(|| {
            if binding.kind == "http" {
                plain_http_input_schema()
            } else {
                plain_cli_input_schema()
            }
        });

    Ok(StepPlan {
        kind: binding.kind.clone(),
        binding,
        entry: entry_opt,
        input_schema,
    })
}

fn validate_resolved_input(plan: &StepPlan, resolved: &ExactValue) -> Option<String> {
    match plan.kind.as_str() {
        "cli" => {
            if !is_valid_cli_input(resolved) {
                return Some("CLI input is unsupported.".to_string());
            }
            None
        }
        "http" => build_http_request(
            resolved,
            plan.entry.as_ref(),
            "http://127.0.0.1",
            &plan.binding.headers,
        )
        .err(),
        "mcp" => {
            if !resolved.is_object() {
                Some("MCP step input must be an object.".to_string())
            } else {
                None
            }
        }
        other => Some(format!("Unsupported target kind \"{other}\".")),
    }
}

pub(crate) fn grade_step_checks(step: &ExactValue, obs: &StepObservation<'_>) -> ExactValue {
    let step_id = step
        .get("step_id")
        .and_then(ExactValue::as_str)
        .unwrap_or("");
    let checks: Vec<CodeCheckResult> = step
        .get("checks")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[])
        .iter()
        .map(|c| evaluate_code_check(c, obs))
        .collect();

    let expected_error = step.has_key("expected_error");
    let unexpected_success = expected_error && !obs.has_error;
    let unexpected_error = !expected_error && obs.has_error;
    let has_failed =
        unexpected_success || unexpected_error || checks.iter().any(|c| c.status == "failed");

    let checks_exact =
        ExactValue::Array(checks.iter().map(CodeCheckResult::to_exact_value).collect());
    if has_failed {
        let mut entries = vec![
            (
                "step_id".to_string(),
                ExactValue::String(step_id.to_string()),
            ),
            (
                "status".to_string(),
                ExactValue::String("failed".to_string()),
            ),
        ];
        if unexpected_error {
            if let Some(err) = obs.error {
                entries.push(("error".to_string(), err.clone()));
            }
        }
        entries.push(("checks".to_string(), checks_exact));
        return ExactValue::Object(entries);
    }

    let unrun_reasons: Vec<String> = checks
        .iter()
        .filter(|c| c.status == "not run")
        .filter_map(|c| c.reason.clone())
        .collect();
    if checks.iter().any(|c| c.status == "not run") {
        let mut uniq = Vec::new();
        for r in unrun_reasons {
            if !uniq.contains(&r) {
                uniq.push(r);
            }
        }
        let reason = if uniq.is_empty() {
            "One or more checks could not run.".to_string()
        } else {
            uniq.join("; ")
        };
        return ExactValue::Object(vec![
            (
                "step_id".to_string(),
                ExactValue::String(step_id.to_string()),
            ),
            (
                "status".to_string(),
                ExactValue::String("not run".to_string()),
            ),
            ("reason".to_string(), ExactValue::String(reason)),
            ("checks".to_string(), checks_exact),
        ]);
    }

    ExactValue::Object(vec![
        (
            "step_id".to_string(),
            ExactValue::String(step_id.to_string()),
        ),
        (
            "status".to_string(),
            ExactValue::String("passed".to_string()),
        ),
        ("checks".to_string(), checks_exact),
    ])
}

fn session_key_for(plan: &StepPlan, cwd: &Path) -> String {
    serde_json::json!([
        plan.kind,
        plan.binding.command,
        plan.binding.url,
        plan.binding.ready,
        plan.binding.env,
        cwd.to_string_lossy(),
    ])
    .to_string()
}

enum ActiveSession {
    Http(Result<HttpSession, String>),
    Mcp(Result<McpSession, String>),
}

impl ActiveSession {
    fn close(&mut self) {
        match self {
            ActiveSession::Http(Ok(s)) => s.close(),
            ActiveSession::Mcp(Ok(s)) => s.close(),
            _ => {}
        }
    }
}

pub fn write_local_report(repo_root: &Path, rel_parts: &[&str], body: &str) -> bool {
    let pdd_dir = repo_root.join(".pdd");
    let gi = pdd_dir.join(".gitignore");
    let mut check_paths = vec![gi.clone(), pdd_dir.clone()];
    let mut target = pdd_dir.clone();
    for part in rel_parts {
        target = target.join(part);
        check_paths.push(target.clone());
    }
    for path in &check_paths {
        if let Ok(meta) = fs::symlink_metadata(path) {
            if meta.file_type().is_symlink() {
                write_stderr_safe("Code test result path is a symbolic link.\n");
                return false;
            }
        }
    }
    if let Ok(meta) = fs::symlink_metadata(&pdd_dir) {
        if !meta.is_dir() {
            write_stderr_safe("Refusing to write local report through unsafe .pdd path.\n");
            return false;
        }
    }
    if let Some(parent) = target.parent() {
        if fs::create_dir_all(parent).is_err() {
            write_stderr_safe("Could not create local report directory.\n");
            return false;
        }
    }
    let _ = pdd_infra::project_ignore::ensure_project_ignore(repo_root, true);
    if let Err(e) = fs::write(&target, body) {
        write_stderr_safe(&format!("Could not write local report: {e}\n"));
        return false;
    }
    true
}

fn build_story_entries_report(
    commit: Option<String>,
    dirty: Option<bool>,
    opts: &CodeTestOptions,
    groups: &BTreeMap<String, Vec<(Option<String>, ExactValue)>>,
) -> (ExactValue, bool) {
    let mut stories = Vec::with_capacity(groups.len());
    let mut all_passed = true;
    let mut total_skipped_prompt_only: usize = 0;
    for (story, entries) in groups {
        let mut steps = Vec::with_capacity(entries.len());
        let mut has_failed = false;
        let mut has_not_run = false;
        let mut passed_count = 0usize;
        let mut skipped_prompt_only_count = 0usize;
        for (scenario, step) in entries {
            let st = step
                .get("status")
                .and_then(ExactValue::as_str)
                .unwrap_or("not run");
            match st {
                "passed" => passed_count += 1,
                "failed" => has_failed = true,
                "skipped_prompt_only" => skipped_prompt_only_count += 1,
                _ => has_not_run = true,
            }
            if let Some(sc) = scenario {
                let mut obj_entries = step.as_object().unwrap_or(&[]).to_vec();
                obj_entries.push(("scenario".to_string(), ExactValue::String(sc.clone())));
                steps.push(ExactValue::Object(obj_entries));
            } else {
                steps.push(step.clone());
            }
        }
        total_skipped_prompt_only += skipped_prompt_only_count;
        let status = if has_failed {
            "failed"
        } else if has_not_run {
            "not run"
        } else if passed_count > 0 {
            "passed"
        } else if skipped_prompt_only_count > 0 {
            "skipped_prompt_only"
        } else {
            "not run"
        };
        if !matches!(status, "passed" | "skipped_prompt_only") {
            all_passed = false;
        }
        let mut story_fields = vec![
            ("story".to_string(), ExactValue::String(story.clone())),
            ("status".to_string(), ExactValue::String(status.to_string())),
        ];
        if skipped_prompt_only_count > 0 {
            story_fields.push((
                "skipped_prompt_only".to_string(),
                ExactValue::Int(BigInt::from_u64(skipped_prompt_only_count as u64)),
            ));
        }
        story_fields.push(("steps".to_string(), ExactValue::Array(steps)));
        stories.push(ExactValue::Object(story_fields));
    }
    let mut top = vec![
        ("target".to_string(), ExactValue::String("code".to_string())),
        (
            "commit".to_string(),
            commit.map(ExactValue::String).unwrap_or(ExactValue::Null),
        ),
        (
            "dirty".to_string(),
            dirty.map(ExactValue::Bool).unwrap_or(ExactValue::Null),
        ),
        ("ai_calls".to_string(), ExactValue::Int(BigInt::zero())),
    ];
    if opts.ports.as_deref() == Some("real") {
        top.push(("ports".to_string(), ExactValue::String("real".to_string())));
    }
    if let Some(mode) = opts.affected_mode {
        top.push((
            "affected_mode".to_string(),
            ExactValue::String(mode.as_str().to_string()),
        ));
        top.push(("run_prompt_space".to_string(), ExactValue::Bool(true)));
        top.push((
            "run_code_space".to_string(),
            ExactValue::Bool(mode != AffectedCiMode::PromptOnly),
        ));
        if let Some(ref selected) = opts.selected_code_scenarios {
            top.push((
                "selected_code_scenarios".to_string(),
                ExactValue::Array(
                    selected
                        .iter()
                        .map(|s| ExactValue::String(s.clone()))
                        .collect(),
                ),
            ));
        }
        if let Some(ref reason) = opts.affected_fallback_reason {
            top.push((
                "fallback_reason".to_string(),
                ExactValue::String(reason.clone()),
            ));
        }
    }
    if total_skipped_prompt_only > 0 {
        top.push((
            "skipped_prompt_only".to_string(),
            ExactValue::Int(BigInt::from_u64(total_skipped_prompt_only as u64)),
        ));
    }
    top.push(("stories".to_string(), ExactValue::Array(stories)));
    (ExactValue::Object(top), all_passed)
}

fn append_story_results(report: &mut ExactValue, plan: &StoryPlan<'_>) {
    let ExactValue::Object(fields) = report else {
        return;
    };
    let Some((_, ExactValue::Array(stories))) = fields.iter_mut().find(|(key, _)| key == "stories")
    else {
        return;
    };
    let mut results = RunResults::default();
    let mut step_indices = HashMap::new();
    for (path, file) in &plan.files {
        let Some(doc) = file.exact_document() else {
            continue;
        };
        for (index, step) in doc
            .get("steps")
            .and_then(ExactValue::as_array)
            .unwrap_or_default()
            .iter()
            .enumerate()
        {
            if let Some(id) = step.get("step_id").and_then(ExactValue::as_str) {
                step_indices.insert((path.clone(), id.to_string()), index);
            }
        }
    }
    for story in stories.iter_mut() {
        let ExactValue::Object(story_fields) = story else {
            continue;
        };
        let Some((_, ExactValue::Array(steps))) =
            story_fields.iter_mut().find(|(key, _)| key == "steps")
        else {
            continue;
        };
        for step in steps {
            let Some(path) = step
                .get("scenario")
                .and_then(ExactValue::as_str)
                .map(str::to_string)
            else {
                continue;
            };
            let verdict = code_verdict(step.get("status"));
            results
                .files
                .entry(path.clone())
                .and_modify(|existing| {
                    if verdict == Verdict::Failed
                        || (*existing == Verdict::Passed && verdict == Verdict::Partial)
                    {
                        *existing = verdict;
                    }
                })
                .or_insert(verdict);
            let Some(step_index) = step
                .get("step_id")
                .and_then(ExactValue::as_str)
                .and_then(|id| step_indices.get(&(path.clone(), id.to_string())))
            else {
                continue;
            };
            let Some(file) = plan.files.get(&path) else {
                continue;
            };
            let ExactValue::Object(step_fields) = step else {
                continue;
            };
            let Some((_, ExactValue::Array(checks))) =
                step_fields.iter_mut().find(|(key, _)| key == "checks")
            else {
                continue;
            };
            for (index, check) in checks.iter_mut().enumerate() {
                results.checks.insert(
                    (path.clone(), *step_index, index),
                    code_verdict(check.get("status")),
                );
                if let ExactValue::Object(check_fields) = check {
                    if let Some((_, ExactValue::String(id))) = check_fields
                        .iter_mut()
                        .find(|(key, _)| key == "criterion_id")
                    {
                        if let Some(name) = file.names_by_id.get(id).filter(|_| !file.legacy()) {
                            *id = name.clone();
                        }
                    }
                }
            }
        }
    }
    for result in summarize(&plan.reporting(), &results) {
        if !plan.stories[&result.path]
            .members
            .iter()
            .any(|path| !plan.files[path].legacy())
        {
            continue;
        }
        let Some(ExactValue::Object(story)) = stories
            .iter_mut()
            .find(|row| row.get("story").and_then(ExactValue::as_str) == Some(&result.path))
        else {
            continue;
        };
        if matches!(result.state, Verdict::Partial) {
            if let Some((_, ExactValue::String(status))) = story
                .iter_mut()
                .find(|(key, value)| key == "status" && value.as_str() == Some("passed"))
            {
                *status = "partial".to_string();
            }
        }
        story.push((
            "criteria".to_string(),
            ExactValue::from_serde(&serde_json::json!(result.criteria)),
        ));
    }
}

fn code_verdict(value: Option<&ExactValue>) -> Verdict {
    match value.and_then(ExactValue::as_str) {
        Some("passed") => Verdict::Passed,
        Some("failed") => Verdict::Failed,
        _ => Verdict::Partial,
    }
}

pub fn execute_code_test_report(
    cwd: &Path,
    words: &[String],
    opts: &CodeTestOptions,
    env: &BTreeMap<String, String>,
) -> CodeTestExecution {
    execute_code_test(cwd, words, opts, env, false)
}

fn execute_code_test(
    cwd: &Path,
    words: &[String],
    opts: &CodeTestOptions,
    env: &BTreeMap<String, String>,
    record_verification: bool,
) -> CodeTestExecution {
    let fail = |msg: String| CodeTestExecution {
        executed: false,
        legacy_criteria: false,
        exit: 2,
        report: None,
        runs: Vec::new(),
        error: Some(msg),
        root: None,
        found: None,
        selected: Vec::new(),
        verification: None,
    };

    let Some(root) = git_root(cwd) else {
        return fail("pdd test --target code needs a Git repository.\nFix: run it inside your project, or run `git init`.".to_string());
    };
    let real_root = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let run_in = opts
        .implementation_root
        .clone()
        .unwrap_or_else(|| real_root.clone());

    if opts.affected_mode == Some(AffectedCiMode::PromptOnly)
        || (opts.affected_mode == Some(AffectedCiMode::CodeAffected) && words.is_empty())
    {
        let commit = resolve_commit(&real_root, "HEAD");
        let dirty_out = run_direct_command(
            "git",
            &[
                "status".to_string(),
                "--porcelain".to_string(),
                "--untracked-files=normal".to_string(),
            ],
            &real_root,
            env,
            10_000,
        );
        let dirty = if dirty_out.exit_code() == Some(0) {
            Some(!dirty_out.stdout().trim().is_empty())
        } else {
            None
        };
        let groups: BTreeMap<String, Vec<(Option<String>, ExactValue)>> = BTreeMap::new();
        let (report, _) = build_story_entries_report(commit, dirty, opts, &groups);
        return CodeTestExecution {
            executed: false,
            legacy_criteria: false,
            exit: 0,
            report: Some(report),
            runs: Vec::new(),
            error: None,
            root: Some(real_root),
            found: None,
            selected: Vec::new(),
            verification: None,
        };
    }

    let exclude_fixture_projects = opts.exclude_fixture_projects.unwrap_or(words.is_empty());
    let found = match discover_project(&real_root, exclude_fixture_projects) {
        Ok(f) => f,
        Err(err) => return fail(err.message().to_string()),
    };

    let mut directories: HashSet<String> = HashSet::new();
    let mut normalized = Vec::with_capacity(words.len());
    for word in words {
        let abs = real_cwd.join(word);
        let rel_opt = normalize_candidate_rel(&real_root, &abs);
        let is_dir = rel_opt.is_some() && abs.is_dir();
        if let Some(ref rel) = rel_opt {
            if is_dir {
                directories.insert(if rel.is_empty() {
                    ".".to_string()
                } else {
                    rel.clone()
                });
            }
            if word.contains('/') || found.visible_set().contains(rel) || is_dir {
                normalized.push(if rel.is_empty() {
                    ".".to_string()
                } else {
                    rel.clone()
                });
                continue;
            }
        }
        normalized.push(word.clone());
    }

    let missing: Vec<_> = found
        .untested()
        .iter()
        .filter(|item| {
            words.is_empty()
                || directories.iter().any(|dir| {
                    dir == "."
                        || item
                            .story_path()
                            .starts_with(&format!("{}/", dir.trim_end_matches('/')))
                })
        })
        .cloned()
        .collect();

    let selection = select_tests(&found, &normalized);
    let filtered_unknown: Vec<String> = selection
        .unknown()
        .iter()
        .filter(|w| {
            !directories.contains(w.as_str())
                || !missing.iter().any(|item| {
                    w.as_str() == "."
                        || item
                            .story_path()
                            .starts_with(&format!("{}/", w.trim_end_matches('/')))
                })
        })
        .cloned()
        .collect();

    if !filtered_unknown.is_empty()
        || !selection.untested().is_empty()
        || (selection.selected().is_empty() && missing.is_empty())
    {
        let mut bad = filtered_unknown;
        bad.extend_from_slice(selection.untested());
        let missing_names = bad.join(", ");
        return fail(if missing_names.is_empty() {
            "No Story tests found in this repository.".to_string()
        } else {
            format!("No selected Story tests: {missing_names}")
        });
    }

    let verification = (record_verification && !opts.dry && opts.implementation_root.is_none())
        .then(|| {
            VerificationRun::capture(&found, selection.selected(), true, exclude_fixture_projects)
        });
    let commit = resolve_commit(&real_root, "HEAD");
    let dirty_out = run_direct_command(
        "git",
        &[
            "status".to_string(),
            "--porcelain".to_string(),
            "--untracked-files=normal".to_string(),
        ],
        &real_root,
        env,
        10_000,
    );
    let dirty = if dirty_out.exit_code() == Some(0) {
        Some(!dirty_out.stdout().trim().is_empty())
    } else {
        None
    };

    let code_config = if opts.implementation_root.is_some() {
        load_code_config(&run_in, None)
    } else {
        load_code_config(&real_root, Some(found.visible_set()))
    };

    let selected: Vec<_> = selection.selected().iter().collect();
    let story_plan = plan_story_tests(
        &found,
        &selected,
        PlanOptions {
            include_documents: true,
            explicit_file: matches!(normalized.as_slice(), [word] if word.ends_with(".json")),
        },
    );
    let mut groups: BTreeMap<String, Vec<(Option<String>, ExactValue)>> = BTreeMap::new();
    for item in &missing {
        groups
            .entry(item.story_path().to_string())
            .or_default()
            .push((None, unrun_step(item.story_path(), item.line())));
    }

    let mut runs = Vec::new();
    let mut executed = false;
    let mut selected_owned = Vec::new();

    for test in selection.selected() {
        selected_owned.push(test.clone());
        let story = test
            .story_path()
            .map(String::from)
            .unwrap_or_else(|| test.story().to_string());
        let steps_out = groups.entry(story.clone()).or_default();

        let Some(file) = story_plan.files.get(test.path()) else {
            continue;
        };
        let Some(doc) = file.exact_document() else {
            let reason = file
                .inspection
                .refusals()
                .first()
                .map_or("Scenario is invalid or unavailable.", |problem| {
                    problem.message()
                });
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), reason),
            ));
            continue;
        };

        // Native-only check precedes general admission refusal (matches src/compiled-test.mjs).
        let mut native_reasons: Vec<String> = Vec::new();
        let mut seen_entries: HashSet<String> = HashSet::new();
        for step in doc
            .get("steps")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
        {
            if let Some(ep) = step.get("entry_path").and_then(ExactValue::as_str) {
                if seen_entries.insert(ep.to_string()) {
                    if let Ok(pr) =
                        read_prompt(&real_root, found.visible_set(), ep, found.workspace())
                    {
                        if pr.native_only() {
                            let reason = pr
                                .interface_obj()
                                .and_then(|o| o.get("reason"))
                                .and_then(Value::as_str)
                                .unwrap_or("Native-only prompt.")
                                .to_string();
                            native_reasons.push(reason);
                        }
                    }
                }
            }
        }
        if !native_reasons.is_empty() {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(
                    test.path(),
                    &format!("Native-only interface: {}", native_reasons.join("; ")),
                ),
            ));
            continue;
        }

        if let Some(problem) = file.inspection.refusals().first() {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), problem.message()),
            ));
            continue;
        }
        if let Some(problem) = story_plan.coverage_problem(&story) {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), problem.message()),
            ));
            continue;
        }

        let mut sessions: HashMap<String, ActiveSession> = HashMap::new();
        let mut prior_results: HashMap<String, PriorStepOutcome> = HashMap::new();
        let authored_step_plan = file
            .authored
            .as_deref()
            .and_then(|raw| serde_json::from_str::<Value>(raw).ok())
            .and_then(|doc_val| doc_val.get("steps").and_then(Value::as_array).cloned())
            .map(|steps| plan_code_scenario_steps(&steps, opts.affected_mode));
        let prompt_only_set: HashSet<&str> = match authored_step_plan.as_ref() {
            Some(plan) => plan
                .skipped_prompt_only_ids
                .iter()
                .map(String::as_str)
                .collect(),
            None => file
                .inspection
                .prompt_only_steps()
                .iter()
                .map(String::as_str)
                .collect(),
        };

        for step in doc
            .get("steps")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
        {
            let step_id = step
                .get("step_id")
                .and_then(ExactValue::as_str)
                .unwrap_or("");
            if prompt_only_set.contains(step_id) {
                prior_results.insert(step_id.to_string(), PriorStepOutcome::NotRun);
                steps_out.push((
                    Some(test.path().to_string()),
                    skipped_prompt_only_step(step_id),
                ));
                continue;
            }
            let plan = match validate_step_plan(
                step,
                &doc,
                &found,
                &real_root,
                &code_config,
                opts.ports.as_deref(),
            ) {
                Ok(p) => p,
                Err(unrun) => {
                    steps_out.push((Some(test.path().to_string()), unrun));
                    continue;
                }
            };
            let raw_input = step.get("input").cloned().unwrap_or(ExactValue::Null);
            let resolved_input = if opts.dry {
                raw_input
            } else {
                match resolve_step_input_refs(&raw_input, &prior_results) {
                    Ok(v) => v,
                    Err(reason) => {
                        steps_out
                            .push((Some(test.path().to_string()), unrun_step(step_id, &reason)));
                        continue;
                    }
                }
            };
            if let Some(reason) = validate_resolved_input(&plan, &resolved_input) {
                steps_out.push((Some(test.path().to_string()), unrun_step(step_id, &reason)));
                continue;
            }

            if plan.kind == "cli" || plan.kind == "http" {
                runs.push(RecordedRunEntry {
                    story: story.clone(),
                    scenario: test.path().to_string(),
                    step_id: step_id.to_string(),
                    entry_path: step
                        .get("entry_path")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("")
                        .to_string(),
                    operation: step
                        .get("operation")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("")
                        .to_string(),
                    kind: plan.kind.clone(),
                    binding: plan.binding.clone(),
                    words: plan.binding.command.clone().unwrap_or_default(),
                    input: resolved_input.clone(),
                    input_schema: plan.input_schema.clone(),
                });
            }

            if opts.dry {
                steps_out.push((
                    Some(test.path().to_string()),
                    unrun_step(step_id, "Selection only."),
                ));
                continue;
            }

            let has_expected_error = step.has_key("expected_error");
            let outcome = match plan.kind.as_str() {
                "cli" => {
                    let words_cmd = plan.binding.command.as_deref().unwrap_or(&[]);
                    run_cli_step(
                        words_cmd,
                        &resolved_input,
                        &run_in,
                        &plan.binding.env,
                        env,
                        plan.binding.timeout_ms,
                    )
                }
                "http" => {
                    let skey = session_key_for(&plan, &run_in);
                    let entry = sessions.entry(skey).or_insert_with(|| {
                        ActiveSession::Http(HttpSession::start(&plan.binding, &run_in, env))
                    });
                    match entry {
                        ActiveSession::Http(Ok(sess)) => {
                            sess.invoke(&resolved_input, has_expected_error, plan.entry.as_ref())
                        }
                        ActiveSession::Http(Err(reason)) => TransportOutcome::NotRun {
                            reason: reason.clone(),
                        },
                        _ => TransportOutcome::NotRun {
                            reason: "Session type mismatch.".to_string(),
                        },
                    }
                }
                "mcp" => {
                    let skey = session_key_for(&plan, &run_in);
                    let entry = sessions.entry(skey).or_insert_with(|| {
                        ActiveSession::Mcp(McpSession::start(&plan.binding, &run_in, env))
                    });
                    let op = step
                        .get("operation")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("");
                    match entry {
                        ActiveSession::Mcp(Ok(sess)) => {
                            sess.invoke(op, &resolved_input, has_expected_error)
                        }
                        ActiveSession::Mcp(Err(reason)) => TransportOutcome::NotRun {
                            reason: reason.clone(),
                        },
                        _ => TransportOutcome::NotRun {
                            reason: "Session type mismatch.".to_string(),
                        },
                    }
                }
                other => TransportOutcome::NotRun {
                    reason: format!("Unsupported target kind \"{other}\"."),
                },
            };

            executed |= !matches!(outcome, TransportOutcome::NotRun { .. });
            match outcome {
                TransportOutcome::NotRun { reason } => {
                    prior_results.insert(step_id.to_string(), PriorStepOutcome::NotRun);
                    steps_out.push((Some(test.path().to_string()), unrun_step(step_id, &reason)));
                }
                TransportOutcome::Ok { result } => {
                    prior_results.insert(
                        step_id.to_string(),
                        PriorStepOutcome::Result(result.clone()),
                    );
                    let obs = StepObservation {
                        result: Some(&result),
                        error: None,
                        has_error: false,
                        input: &resolved_input,
                        world: None,
                        calls: None,
                        world_available: false,
                        calls_available: false,
                    };
                    steps_out.push((Some(test.path().to_string()), grade_step_checks(step, &obs)));
                }
                TransportOutcome::Error { error, .. } => {
                    prior_results
                        .insert(step_id.to_string(), PriorStepOutcome::Error(error.clone()));
                    let obs = StepObservation {
                        result: None,
                        error: Some(&error),
                        has_error: true,
                        input: &resolved_input,
                        world: None,
                        calls: None,
                        world_available: false,
                        calls_available: false,
                    };
                    steps_out.push((Some(test.path().to_string()), grade_step_checks(step, &obs)));
                }
            }
        }

        for mut sess in sessions.into_values() {
            sess.close();
        }
    }

    let (mut report, all_passed) = build_story_entries_report(commit.clone(), dirty, opts, &groups);
    append_story_results(&mut report, &story_plan);
    let story_incomplete = story_plan.stories.iter().any(|(path, story)| {
        story
            .members
            .iter()
            .all(|member| story_plan.files[member].selected)
            && story_plan.coverage_problem(path).is_some()
    });
    let stories_arr = report
        .get("stories")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[]);
    let none_ran = !stories_arr.is_empty()
        && stories_arr.iter().all(|row| {
            let steps = row
                .get("steps")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[]);
            !steps.is_empty()
                && steps.iter().all(|step| {
                    matches!(
                        step.get("status").and_then(ExactValue::as_str),
                        Some("not run" | "skipped_prompt_only")
                    ) && !step
                        .get("checks")
                        .and_then(ExactValue::as_array)
                        .unwrap_or(&[])
                        .iter()
                        .any(|c| {
                            matches!(
                                c.get("status").and_then(ExactValue::as_str),
                                Some("passed" | "failed")
                            )
                        })
                })
        });
    let exit = if none_ran {
        5
    } else if all_passed && !story_incomplete {
        0
    } else {
        1
    };
    let legacy_criteria = story_plan.named_criteria_warning();
    CodeTestExecution {
        executed,
        legacy_criteria,
        exit,
        report: Some(report),
        runs,
        error: None,
        root: Some(real_root),
        found: Some(found),
        selected: selected_owned,
        verification,
    }
}

pub(crate) fn checked_scenarios(report: &ExactValue) -> BTreeSet<String> {
    let steps = report
        .get("stories")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[])
        .iter()
        .flat_map(|story| {
            story
                .get("steps")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[])
        });
    let mut checked = BTreeSet::new();
    let mut incomplete = BTreeSet::new();
    for step in steps {
        let Some(scenario) = step.get("scenario").and_then(ExactValue::as_str) else {
            continue;
        };
        if step.get("status").and_then(ExactValue::as_str) != Some("passed") {
            incomplete.insert(scenario);
        } else if step
            .get("checks")
            .and_then(ExactValue::as_array)
            .is_some_and(|checks| !checks.is_empty())
        {
            checked.insert(scenario);
        }
    }
    checked
        .difference(&incomplete)
        .map(|path| (*path).to_string())
        .collect()
}

pub fn run_compiled_test(
    cwd: &Path,
    words: &[String],
    json: bool,
    env: &BTreeMap<String, String>,
) -> i32 {
    run_compiled_test_ext(cwd, words, json, None, env)
}

pub fn run_compiled_test_ext(
    cwd: &Path,
    words: &[String],
    json: bool,
    ports: Option<&str>,
    env: &BTreeMap<String, String>,
) -> i32 {
    run_compiled_test_with_verbose(cwd, words, json, false, ports, env)
}

pub fn run_compiled_test_with_verbose(
    cwd: &Path,
    words: &[String],
    json: bool,
    verbose: bool,
    ports: Option<&str>,
    env: &BTreeMap<String, String>,
) -> i32 {
    run_compiled_test_with_options(
        cwd,
        words,
        json,
        verbose,
        &CodeTestOptions {
            ports: ports.map(String::from),
            ..CodeTestOptions::default()
        },
        env,
    )
}

/// Run compiled `--target code` tests and return `(exit_code, Option<json_report>)`
/// without printing JSON stdout directly, allowing combined legacy+JIT `--json` output.
pub fn run_compiled_test_captured(
    cwd: &Path,
    words: &[String],
    ports: Option<&str>,
    env: &BTreeMap<String, String>,
) -> (i32, Option<String>) {
    let opts = CodeTestOptions {
        ports: ports.map(String::from),
        ..CodeTestOptions::default()
    };
    let exec = execute_code_test(cwd, words, &opts, env, true);
    if let Some(err) = exec.error {
        write_stderr_safe(&format!("{err}\n"));
        return (exec.exit, None);
    }
    if exec.executed {
        write_stderr_safe("local code\n");
    }
    if exec.legacy_criteria {
        write_stderr_safe(&format!("Warning: {NAMED_CRITERIA_WARNING}\n"));
    }
    let (Some(report), Some(repo_root)) = (exec.report, exec.root) else {
        write_stderr_safe("The code run did not produce a report.\n");
        return (1, None);
    };
    let pretty = format!("{}\n", stringify_exact_json_pretty(&report, 2));
    if !write_local_report(&repo_root, &["code-test", "latest.json"], &pretty) {
        return (1, None);
    }
    if exec.exit == 0 {
        if let Some(verification) = exec.verification {
            verification.save_passed(VerificationScope::Code, &checked_scenarios(&report));
        }
    } else if exec.exit == 1 {
        if let Some(verification) = exec.verification {
            verification.save_failed(VerificationScope::Code, &checked_scenarios(&report));
        }
    }
    (exec.exit, Some(stringify_exact_json(&report)))
}

pub fn run_compiled_test_with_options(
    cwd: &Path,
    words: &[String],
    json: bool,
    verbose: bool,
    opts: &CodeTestOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let exec = execute_code_test(cwd, words, opts, env, true);
    if let Some(err) = exec.error {
        write_stderr_safe(&format!("{err}\n"));
        return exec.exit;
    }
    if exec.executed {
        write_stderr_safe("local code\n");
    }
    if exec.legacy_criteria {
        write_stderr_safe(&format!("Warning: {NAMED_CRITERIA_WARNING}\n"));
    }
    let (Some(report), Some(repo_root)) = (exec.report, exec.root) else {
        write_stderr_safe("The code run did not produce a report.\n");
        return 1;
    };

    let pretty = format!("{}\n", stringify_exact_json_pretty(&report, 2));
    if !write_local_report(&repo_root, &["code-test", "latest.json"], &pretty) {
        return 1;
    }

    if exec.exit == 0 {
        if let Some(verification) = exec.verification {
            verification.save_passed(VerificationScope::Code, &checked_scenarios(&report));
        }
    } else if exec.exit == 1 {
        if let Some(verification) = exec.verification {
            verification.save_failed(VerificationScope::Code, &checked_scenarios(&report));
        }
    }
    if json {
        let rendered = if let Some(ref extra) = opts.stale_summary {
            merge_json_extra(&stringify_exact_json(&report), extra)
        } else {
            stringify_exact_json(&report)
        };
        let _ = write_stdout_epipe_safe(&format!("{rendered}\n"));
    } else {
        let raw_commit = report.get("commit").and_then(ExactValue::as_str);
        let commit_lbl = match raw_commit {
            Some(c) if verbose => c,
            Some(c) => &c[..c.len().min(7)],
            None => "no commits",
        };
        let dirty_lbl = match report.get("dirty").and_then(ExactValue::as_bool) {
            None => "dirty unknown",
            Some(true) => "dirty",
            Some(false) => "clean",
        };
        let stories_arr = report
            .get("stories")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[]);
        if stories_arr.is_empty() {
            match report.get("affected_mode").and_then(ExactValue::as_str) {
                Some("prompt-only") => {
                    let _ =
                        write_stdout_epipe_safe("SKIP  prompt-only diff (0 code scenarios run)\n");
                }
                Some("code-affected") => {
                    let _ = write_stdout_epipe_safe(
                        "SKIP  no affected code scenarios (0 code scenarios run)\n",
                    );
                }
                _ => {}
            }
        }
        let mut any_not_run = false;
        for story in stories_arr {
            let status = story
                .get("status")
                .and_then(ExactValue::as_str)
                .unwrap_or("not run")
                .to_ascii_uppercase();
            let story_name = story
                .get("story")
                .and_then(ExactValue::as_str)
                .unwrap_or("");
            let _ = write_stdout_epipe_safe(&format!(
                "{status}  {story_name}  {commit_lbl}  {dirty_lbl}\n"
            ));
            let mut skipped_order: Vec<String> = Vec::new();
            let mut skipped_by_reason: HashMap<String, Vec<String>> = HashMap::new();
            let mut check_details: Vec<String> = Vec::new();
            for step in story
                .get("steps")
                .and_then(ExactValue::as_array)
                .unwrap_or(&[])
            {
                let step_status = step.get("status").and_then(ExactValue::as_str);
                if step_status == Some("not run") {
                    any_not_run = true;
                }
                let step_id = step
                    .get("step_id")
                    .and_then(ExactValue::as_str)
                    .unwrap_or("");
                let checks = step
                    .get("checks")
                    .and_then(ExactValue::as_array)
                    .unwrap_or(&[]);
                if step_status == Some("skipped_prompt_only") {
                    let reason = step
                        .get("reason")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("Step marked \"target\": \"prompt\".");
                    check_details.push(format!("  {step_id}: skipped (prompt-only): {reason}\n"));
                    continue;
                }
                if let Some(reason) = step.get("reason").and_then(ExactValue::as_str) {
                    if checks.is_empty() {
                        if verbose {
                            check_details.push(format!("  {step_id}: not run: {reason}\n"));
                        } else {
                            if !skipped_by_reason.contains_key(reason) {
                                skipped_order.push(reason.to_string());
                            }
                            skipped_by_reason
                                .entry(reason.to_string())
                                .or_default()
                                .push(step_id.to_string());
                        }
                        continue;
                    }
                }
                let scen = step
                    .get("scenario")
                    .and_then(ExactValue::as_str)
                    .unwrap_or(story_name);
                for chk in checks {
                    let target_prefix = match chk.get("target").and_then(ExactValue::as_str) {
                        Some(t) if !t.is_empty() && t != "result" => format!("{t}:"),
                        _ => String::new(),
                    };
                    let cid = chk
                        .get("criterion_id")
                        .and_then(ExactValue::as_str)
                        .unwrap_or("");
                    let path = chk.get("path").and_then(ExactValue::as_str).unwrap_or("");
                    match chk.get("status").and_then(ExactValue::as_str) {
                        Some("failed") => {
                            let exp = chk
                                .get("expected")
                                .map(stringify_exact_json)
                                .unwrap_or_default();
                            let act = chk
                                .get("actual")
                                .map(stringify_exact_json)
                                .unwrap_or_default();
                            check_details.push(format!(
                                "  {scen} · step {step_id} · {cid} {target_prefix}{path}: expected {exp}, actual {act}\n"
                            ));
                        }
                        Some("not run") => {
                            any_not_run = true;
                            let reason = chk
                                .get("reason")
                                .and_then(ExactValue::as_str)
                                .unwrap_or("not run");
                            check_details.push(format!(
                                "  {scen} · step {step_id} · {cid} {target_prefix}{path}: not run: {reason}\n"
                            ));
                        }
                        _ => {}
                    }
                }
            }
            for reason in skipped_order {
                if let Some(step_ids) = skipped_by_reason.get(&reason) {
                    if step_ids.len() == 1 {
                        let _ = write_stdout_epipe_safe(&format!(
                            "  {}: not run: {reason}\n",
                            step_ids[0]
                        ));
                    } else {
                        let _ = write_stdout_epipe_safe(&format!(
                            "  {} steps not run: {reason}\n",
                            step_ids.len()
                        ));
                    }
                }
            }
            for detail in check_details {
                let _ = write_stdout_epipe_safe(&detail);
            }
        }
        if any_not_run {
            let _ = write_stdout_epipe_safe(
                "Hint: --target code is for stateless CLI prompts; use pdd prove or pdd test for UI/stateful Stories.\n",
            );
        }
        if raw_commit.is_none() && exec.exit == 0 {
            write_stderr_safe(
                "Note: this repository has no commits yet; commit hash is omitted from the report.\n",
            );
        }
    }

    exec.exit
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact_json::parse_exact_json;
    use std::process::Command;
    use tempfile::tempdir;

    #[test]
    fn checked_scenarios_exclude_skipped_steps_even_after_a_passing_check() {
        let report = parse_exact_json(
            r#"{"stories":[{"steps":[
                {"scenario":"partial.json","status":"passed","checks":[{"status":"passed"}]},
                {"scenario":"complete.json","status":"passed","checks":[]},
                {"scenario":"complete.json","status":"passed","checks":[{"status":"passed"}]},
                {"scenario":"unchecked.json","status":"passed","checks":[]},
                {"scenario":"partial.json","status":"not run"},
                {"scenario":"prompt_only_mixed.json","status":"passed","checks":[{"status":"passed"}]},
                {"scenario":"prompt_only_mixed.json","status":"skipped_prompt_only"}
            ]}]}"#,
        )
        .unwrap();
        assert_eq!(
            checked_scenarios(&report),
            BTreeSet::from(["complete.json".to_string()])
        );
    }

    #[test]
    fn plan_code_scenario_steps_partitions_prompt_only_and_affected_modes() {
        let steps = vec![
            serde_json::json!({ "id": "s1", "op": "place_order" }),
            serde_json::json!({ "id": "s2-coupon", "op": "apply_coupon", "target": "prompt" }),
            serde_json::json!({ "step_id": "s3-both", "op": "ship", "target": "both" }),
        ];
        let mixed = plan_code_scenario_steps(&steps, Some(AffectedCiMode::CodeAffected));
        assert_eq!(mixed.runnable_step_ids, vec!["s1", "s3-both"]);
        assert_eq!(mixed.skipped_prompt_only_ids, vec!["s2-coupon"]);
        assert_eq!(mixed.skipped_prompt_only, 1);
        assert!(!mixed.eligible_for_code_record);
        assert_eq!(mixed.empty_exit_code, 0);

        let prompt_only = plan_code_scenario_steps(&steps, Some(AffectedCiMode::PromptOnly));
        assert!(prompt_only.runnable_step_ids.is_empty());
        assert!(prompt_only.skipped_prompt_only_ids.is_empty());
        assert_eq!(prompt_only.skipped_prompt_only, 0);
        assert!(!prompt_only.eligible_for_code_record);
        assert_eq!(prompt_only.empty_exit_code, 0);

        let all_prompt_steps =
            vec![serde_json::json!({ "id": "p1", "op": "x", "target": "prompt" })];
        let none_runnable =
            plan_code_scenario_steps(&all_prompt_steps, Some(AffectedCiMode::CodeFull));
        assert!(none_runnable.runnable_step_ids.is_empty());
        assert_eq!(none_runnable.skipped_prompt_only, 1);
        assert!(!none_runnable.eligible_for_code_record);
        assert_eq!(none_runnable.empty_exit_code, 5);

        let all_code_steps = vec![serde_json::json!({ "id": "c1", "op": "x" })];
        let eligible = plan_code_scenario_steps(&all_code_steps, None);
        assert_eq!(eligible.runnable_step_ids, vec!["c1"]);
        assert_eq!(eligible.skipped_prompt_only, 0);
        assert!(eligible.eligible_for_code_record);
        assert_eq!(eligible.empty_exit_code, 0);
    }

    #[cfg(unix)]
    #[test]
    fn empty_simulation_overrides_array_and_object_are_accepted_while_nonempty_is_rejected() {
        let tmp = tempdir().unwrap();
        let root = tmp.path();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());

        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::create_dir_all(root.join("user_stories")).unwrap();
        fs::create_dir_all(root.join("tests")).unwrap();
        fs::create_dir_all(root.join("bin")).unwrap();

        let cli_bin = root.join("bin/echo-ok");
        crate::test_executable::write_executable(&cli_bin, "#!/bin/sh\nprintf 'ok'\n", 0o755);

        fs::write(
            root.join("pdd.json"),
            serde_json::json!({
                "code": {
                    "commands": {
                        "prompts/echo.prompt.md": cli_bin.to_string_lossy()
                    }
                }
            })
            .to_string(),
        )
        .unwrap();
        fs::write(
            root.join("prompts/echo.prompt.md"),
            "# Echo\n\nPrints ok to stdout.\n",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/echo.md"),
            "# Echo\n\n## Acceptance criteria\n\n1. Prints ok.\n",
        )
        .unwrap();

        let write_scenario = |overrides: Value| {
            let scenario = serde_json::json!({
                "schema_version": "prompt-runtime.program-scenario.v1",
                "story_path": "user_stories/echo.md",
                "criteria": [{ "id": "AC1", "text": "Prints ok." }],
                "initial_world": {},
                "steps": [{
                    "step_id": "s1",
                    "entry_path": "prompts/echo.prompt.md",
                    "operation": "main",
                    "input": { "argv": [] },
                    "simulation_overrides": overrides,
                    "checks": [{
                        "criterion_id": "AC1",
                        "target": "result",
                        "path": "/stdout",
                        "op": "equals",
                        "value": "ok"
                    }]
                }]
            });
            fs::write(
                root.join("tests/echo.json"),
                serde_json::to_string_pretty(&scenario).unwrap(),
            )
            .unwrap();
        };

        let env: BTreeMap<String, String> = std::env::vars().collect();

        // Empty array `[]` must be accepted and pass.
        write_scenario(serde_json::json!([]));
        let res_arr = execute_code_test_report(root, &[], &CodeTestOptions::default(), &env);
        assert_eq!(
            res_arr.exit, 0,
            "empty [] overrides failed: {:?}",
            res_arr.report
        );

        // Empty object `{}` remains accepted and passes.
        write_scenario(serde_json::json!({}));
        let res_obj = execute_code_test_report(root, &[], &CodeTestOptions::default(), &env);
        assert_eq!(
            res_obj.exit, 0,
            "empty {{}} overrides failed: {:?}",
            res_obj.report
        );

        // Non-empty array is still refused cleanly.
        write_scenario(serde_json::json!([{
            "operation": "clock.now",
            "criterion_id": "AC1",
            "returns": { "now": 1 }
        }]));
        let res_nonempty = execute_code_test_report(root, &[], &CodeTestOptions::default(), &env);
        assert_ne!(res_nonempty.exit, 0);
        let report_text = stringify_exact_json(res_nonempty.report.as_ref().unwrap());
        assert!(
            report_text.contains("Step simulation overrides are not supported."),
            "unexpected report: {report_text}"
        );
    }
}

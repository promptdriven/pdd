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
use ergonomics::{
    classify_targeted_scenario_criteria, preflight_authored_suites, scenario_checked_criterion_ids,
};
use exact_json::{
    parse_exact_json, stringify_exact_json, stringify_exact_json_pretty, BigInt, ExactValue,
};
use pdd_core::discovery::{
    discover_project, read_prompt, select_tests, DiscoveredProject, MatchedTest,
};
use pdd_core::ownership::normalize_candidate_rel;
use pdd_core::scenario::{compile_scenario_text, extract_story_criteria, needs_scenario_compile};
use pdd_core::verification_records::{VerificationRun, VerificationScope};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_root, resolve_commit};
use pdd_infra::subprocess::{run_direct_command, write_stderr_safe, write_stdout_epipe_safe};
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
    pub exit: i32,
    pub report: Option<ExactValue>,
    pub runs: Vec<RecordedRunEntry>,
    pub error: Option<String>,
    pub root: Option<PathBuf>,
    pub found: Option<DiscoveredProject>,
    pub selected: Vec<MatchedTest>,
    verification: Option<VerificationRun>,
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

fn grade_step_checks(step: &ExactValue, obs: &StepObservation<'_>) -> ExactValue {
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
    let _ = pdd_infra::project_metadata::ensure_local_report_ignore(repo_root);
    if let Err(e) = fs::write(&target, body) {
        write_stderr_safe(&format!("Could not write local report: {e}\n"));
        return false;
    }
    true
}

fn load_exact_scenario_doc(
    root: &Path,
    test: &MatchedTest,
    story_path: &str,
) -> Option<ExactValue> {
    let ReadStatus::Ok(raw_bytes) =
        read_regular_bytes(root, test.path(), DEFAULT_MAX_FILE_BYTES, false)
    else {
        return None;
    };
    let raw_text = String::from_utf8(raw_bytes).ok()?;
    let ReadStatus::Ok(story_bytes) =
        read_regular_bytes(root, story_path, DEFAULT_MAX_FILE_BYTES, false)
    else {
        return None;
    };
    let story_text = String::from_utf8(story_bytes).ok()?;
    if let Ok(parsed_val) = serde_json::from_str::<Value>(&raw_text) {
        if !needs_scenario_compile(&parsed_val) {
            if let Ok(exact) = parse_exact_json(&raw_text) {
                return Some(exact);
            }
        }
    }
    let compiled =
        compile_scenario_text(&raw_text, test.path(), Some(story_path), Some(&story_text)).ok()?;
    if compiled.refusal().is_some() {
        return None;
    }
    parse_exact_json(compiled.text()).ok()
}

fn build_story_entries_report(
    commit: Option<String>,
    dirty: Option<bool>,
    ports_mode: Option<&str>,
    groups: &BTreeMap<String, Vec<(Option<String>, ExactValue)>>,
) -> (ExactValue, bool) {
    let mut stories = Vec::with_capacity(groups.len());
    let mut all_passed = true;
    for (story, entries) in groups {
        let mut steps = Vec::with_capacity(entries.len());
        let mut has_failed = false;
        let mut all_steps_passed = !entries.is_empty();
        for (scenario, step) in entries {
            let st = step
                .get("status")
                .and_then(ExactValue::as_str)
                .unwrap_or("not run");
            if st == "failed" {
                has_failed = true;
            }
            if st != "passed" {
                all_steps_passed = false;
            }
            if let Some(sc) = scenario {
                let mut obj_entries = step.as_object().unwrap_or(&[]).to_vec();
                obj_entries.push(("scenario".to_string(), ExactValue::String(sc.clone())));
                steps.push(ExactValue::Object(obj_entries));
            } else {
                steps.push(step.clone());
            }
        }
        let status = if has_failed {
            "failed"
        } else if all_steps_passed {
            "passed"
        } else {
            "not run"
        };
        if status != "passed" {
            all_passed = false;
        }
        stories.push(ExactValue::Object(vec![
            ("story".to_string(), ExactValue::String(story.clone())),
            ("status".to_string(), ExactValue::String(status.to_string())),
            ("steps".to_string(), ExactValue::Array(steps)),
        ]));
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
    if ports_mode == Some("real") {
        top.push(("ports".to_string(), ExactValue::String("real".to_string())));
    }
    top.push(("stories".to_string(), ExactValue::Array(stories)));
    (ExactValue::Object(top), all_passed)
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

    let exclude_fixture_projects = words.is_empty();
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

    let explicit_scenario_paths: HashSet<String> = normalized
        .iter()
        .map(|w| w.trim_start_matches("./").to_string())
        .filter(|w| {
            w.ends_with(".json") && selection.selected().iter().any(|t| t.path() == w.as_str())
        })
        .collect();
    let mut selected_by_story: HashMap<String, Vec<String>> = HashMap::new();
    for t in selection.selected() {
        if let Some(sp) = t.story_path() {
            selected_by_story
                .entry(sp.to_string())
                .or_default()
                .push(t.path().to_string());
        }
    }

    let authored = preflight_authored_suites(
        &found,
        selection.selected(),
        |path| explicit_scenario_paths.contains(path),
        true,
        &mut pdd_core::discovery::preflight::PreflightCache::default(),
    );
    let mut groups: BTreeMap<String, Vec<(Option<String>, ExactValue)>> = BTreeMap::new();
    for item in &missing {
        groups
            .entry(item.story_path().to_string())
            .or_default()
            .push((None, unrun_step(item.story_path(), item.line())));
    }

    let mut runs = Vec::new();
    let mut selected_owned = Vec::new();

    for test in selection.selected() {
        selected_owned.push(test.clone());
        let story = test
            .story_path()
            .map(String::from)
            .unwrap_or_else(|| test.story().to_string());
        let steps_out = groups.entry(story.clone()).or_default();

        if test.error().is_some() {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), "Scenario is invalid or unavailable."),
            ));
            continue;
        }
        let Some(story_path) = test.story_path() else {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), "Scenario is invalid or unavailable."),
            ));
            continue;
        };

        let Some(doc) = load_exact_scenario_doc(&real_root, test, story_path) else {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), "Scenario is invalid or unavailable."),
            ));
            continue;
        };

        let story_criteria_list: Vec<String> =
            match read_regular_bytes(&real_root, story_path, DEFAULT_MAX_FILE_BYTES, false) {
                ReadStatus::Ok(b) => String::from_utf8(b)
                    .ok()
                    .map(|s| extract_story_criteria(Some(&s)))
                    .unwrap_or_default(),
                _ => Vec::new(),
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

        let authored_file = authored.files.get(test.path());
        if let Some(problem) = authored_file.and_then(|refusals| {
            refusals
                .first()
                .or_else(|| authored.stories.get(story_path))
        }) {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), problem.message()),
            ));
            continue;
        }

        // Apply ordinary admission and sibling reconciliation to unscoped scenarios.
        let mut preflight_refused = false;
        if let Some(raw_doc_sp) = doc.get("story_path").and_then(ExactValue::as_str) {
            if raw_doc_sp != story_path {
                preflight_refused = true;
            }
        }
        let mut doc_crit_texts: Vec<String> = doc
            .get("criteria")
            .and_then(ExactValue::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|c| c.get("text").and_then(ExactValue::as_str).map(String::from))
                    .collect()
            })
            .unwrap_or_default();
        let mut story_crit_sorted = story_criteria_list.clone();
        doc_crit_texts.sort();
        story_crit_sorted.sort();
        if story_crit_sorted.is_empty() || doc_crit_texts != story_crit_sorted {
            preflight_refused = true;
        }
        if authored_file.is_none() && !preflight_refused {
            let (refusals, _warns) = pdd_core::discovery::preflight_test_problems_with_options(
                &found, test, true, false,
            );
            if !refusals.is_empty() {
                preflight_refused = true;
            }
        }
        if authored_file.is_none() && preflight_refused {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), "Scenario is invalid or unavailable."),
            ));
            continue;
        }

        // Check criterion coverage (including targeted sibling slice support).
        let is_targeted_slice = authored_file.is_none()
            && explicit_scenario_paths.contains(test.path())
            && selected_by_story
                .get(story_path)
                .is_some_and(|list| list.len() == 1);
        let mut sibling_coverage_valid = false;
        if is_targeted_slice {
            let siblings: Vec<&MatchedTest> = found
                .tests()
                .iter()
                .filter(|t| t.story_path() == Some(story_path) && t.path() != test.path())
                .collect();
            if !siblings.is_empty() {
                let mut sibling_covered: Vec<String> = Vec::new();
                for sib in &siblings {
                    if let Some(sdoc) = sib.doc() {
                        sibling_covered.extend(scenario_checked_criterion_ids(sdoc));
                    }
                }
                let explicit_vec: Vec<String> = explicit_scenario_paths.iter().cloned().collect();
                let own_ids: Vec<String> = test
                    .doc()
                    .map(|d| scenario_checked_criterion_ids(d).into_iter().collect())
                    .unwrap_or_default();
                let story_ids: Vec<String> = doc
                    .get("criteria")
                    .and_then(ExactValue::as_array)
                    .map(|arr| {
                        arr.iter()
                            .filter_map(|c| {
                                c.get("id").and_then(ExactValue::as_str).map(String::from)
                            })
                            .collect()
                    })
                    .unwrap_or_else(|| {
                        (1..=story_criteria_list.len())
                            .map(|i| format!("AC{i}"))
                            .collect()
                    });
                let cls = classify_targeted_scenario_criteria(
                    &explicit_vec,
                    test.path(),
                    &story_ids,
                    &own_ids,
                    &sibling_covered,
                );
                sibling_coverage_valid = cls.can_pass_as_targeted_slice;
            }
        }

        let covered: HashSet<String> = doc
            .get("steps")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
            .iter()
            .flat_map(|s| {
                s.get("checks")
                    .and_then(ExactValue::as_array)
                    .unwrap_or(&[])
                    .iter()
            })
            .filter_map(|c| {
                c.get("criterion_id")
                    .and_then(ExactValue::as_str)
                    .map(String::from)
            })
            .collect();
        let has_missing_crit = doc
            .get("criteria")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
            .iter()
            .any(|c| {
                c.get("id")
                    .and_then(ExactValue::as_str)
                    .is_some_and(|id| !covered.contains(id))
            });
        if authored_file.is_none() && !sibling_coverage_valid && has_missing_crit {
            steps_out.push((
                Some(test.path().to_string()),
                unrun_step(test.path(), "A Story criterion has no check."),
            ));
        }

        let mut sessions: HashMap<String, ActiveSession> = HashMap::new();
        let mut prior_results: HashMap<String, PriorStepOutcome> = HashMap::new();

        for step in doc
            .get("steps")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
        {
            let step_id = step
                .get("step_id")
                .and_then(ExactValue::as_str)
                .unwrap_or("");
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

    let (report, all_passed) =
        build_story_entries_report(commit.clone(), dirty, opts.ports.as_deref(), &groups);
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
                    step.get("status").and_then(ExactValue::as_str) == Some("not run")
                        && !step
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
    let exit = if all_passed {
        0
    } else if none_ran {
        5
    } else {
        1
    };
    CodeTestExecution {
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

fn checked_scenarios(report: &ExactValue) -> BTreeSet<String> {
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
    let exec = execute_code_test(
        cwd,
        words,
        &CodeTestOptions {
            ports: ports.map(String::from),
            ..CodeTestOptions::default()
        },
        env,
        true,
    );
    if let Some(err) = exec.error {
        write_stderr_safe(&format!("{err}\n"));
        return exec.exit;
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
    }
    if json {
        let _ = write_stdout_epipe_safe(&format!("{}\n", stringify_exact_json(&report)));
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
        let mut any_not_run = false;
        for story in report
            .get("stories")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
        {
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
                if step.get("status").and_then(ExactValue::as_str) == Some("not run") {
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
                {"scenario":"partial.json","status":"not run"}
            ]}]}"#,
        )
        .unwrap();
        assert_eq!(
            checked_scenarios(&report),
            BTreeSet::from(["complete.json".to_string()])
        );
    }

    #[cfg(unix)]
    #[test]
    fn empty_simulation_overrides_array_and_object_are_accepted_while_nonempty_is_rejected() {
        use std::os::unix::fs::PermissionsExt;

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
        fs::write(&cli_bin, "#!/bin/sh\nprintf 'ok'\n").unwrap();
        fs::set_permissions(&cli_bin, fs::Permissions::from_mode(0o755)).unwrap();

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

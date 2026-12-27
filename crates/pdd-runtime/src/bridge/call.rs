// Prompt: prompts/cli/runtime-seam.prompt.md

//! Headless `pdd <STORY|PROMPT.md> --call` planner, plain-prose UI `--serve` classifier, and
//! runtime bridge entry point for single-operation headless calls.

use super::metadata::resolve_repo_metadata;
use super::scope::{
    load_runtime_policy_for_cwd, validate_explicit_words_against_runtime_policy,
    write_runtime_scope_error,
};
use super::{collect_scenario_overlay, prepare_bridge, spawn_runner, write_err};
use crate::client::auth::CLIENT_VERSION;
use pdd_infra::redact::redact_secrets;
use pdd_infra::subprocess::write_stdout_epipe_safe;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};

#[derive(Debug, Clone, Default)]
pub struct HeadlessCallPlanRequest<'a> {
    pub target: &'a str,
    pub operation: &'a str,
    pub input_json: Option<&'a str>,
    pub input_file: Option<&'a str>,
    pub stdin: bool,
    pub prompt: Option<&'a str>,
    pub fresh: bool,
    pub new_session: bool,
    pub max_calls: Option<i64>,
    pub json: bool,
    pub quiet: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HeadlessCallPlanResult {
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub input_source: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prompt: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fresh: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new_session: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub json: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub quiet: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_code: Option<String>,
    pub exit_code: i32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlainUiServeInput {
    pub has_app_map: bool,
    pub has_http_routes: bool,
    pub has_surfaces: bool,
    pub has_ui_render: bool,
    pub has_ui_controls: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PlainUiServeMode {
    PlainUi,
    Delegate,
}

#[derive(Debug, Clone)]
pub struct CallRequest {
    pub target: String,
    pub operation: String,
    pub input: Value,
    pub prompt: Option<String>,
    pub fresh: bool,
    pub new_session: bool,
    pub max_calls: Option<u64>,
    pub json: bool,
    pub quiet: bool,
    pub no_repo_metadata: bool,
}

fn normalize_relative_prompt_path(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed
            .chars()
            .any(|c| (c as u32) <= 0x1f || (c as u32) == 0x7f)
    {
        return None;
    }
    let slash = trimmed.replace('\\', "/");
    if slash.starts_with('/') {
        return None;
    }
    let bytes = slash.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return None;
    }
    let mut stripped = slash.as_str();
    while let Some(rest) = stripped.strip_prefix("./") {
        stripped = rest;
    }
    if stripped.is_empty() || stripped == "." {
        return None;
    }
    if stripped
        .split('/')
        .any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return None;
    }
    Some(stripped.to_string())
}

pub fn plan_headless_call(req: &HeadlessCallPlanRequest<'_>) -> HeadlessCallPlanResult {
    let fail = |code: &str| HeadlessCallPlanResult {
        ok: false,
        input_source: None,
        prompt: None,
        fresh: None,
        new_session: None,
        json: None,
        quiet: None,
        error_code: Some(code.to_string()),
        exit_code: 2,
    };
    if req.target.trim().is_empty() || req.operation.trim().is_empty() {
        return fail("missing_target_or_operation");
    }
    let source_count = usize::from(req.input_json.is_some())
        + usize::from(req.input_file.is_some())
        + usize::from(req.stdin);
    if source_count > 1 {
        return fail("conflicting_input_sources");
    }
    let normalized_prompt = match req.prompt {
        Some(raw) => match normalize_relative_prompt_path(raw) {
            Some(clean) => Some(clean),
            None => return fail("invalid_prompt_path"),
        },
        None => None,
    };
    if let Some(mc) = req.max_calls {
        if !(1..=10000).contains(&mc) {
            return fail("invalid_max_calls");
        }
    }
    let input_source = if req.input_json.is_some() {
        "inline"
    } else if req.input_file.is_some() {
        "file"
    } else if req.stdin {
        "stdin"
    } else {
        "default"
    };
    HeadlessCallPlanResult {
        ok: true,
        input_source: Some(input_source.to_string()),
        prompt: normalized_prompt,
        fresh: Some(req.fresh),
        new_session: Some(req.new_session),
        json: Some(req.json),
        quiet: Some(req.quiet),
        error_code: None,
        exit_code: 0,
    }
}

pub fn classify_plain_ui_serve(input: PlainUiServeInput) -> PlainUiServeMode {
    if input.has_app_map || input.has_http_routes || input.has_surfaces {
        return PlainUiServeMode::Delegate;
    }
    if input.has_ui_render || input.has_ui_controls {
        return PlainUiServeMode::PlainUi;
    }
    PlainUiServeMode::Delegate
}

fn emit_call_scope_error(err: &pdd_core::runtime_scope::RuntimeScopeError, as_json: bool) -> i32 {
    if as_json {
        let safe = redact_secrets(err.message(), &[]);
        let envelope = json!({
            "ok": false,
            "error": {
                "code": err.code(),
                "message": safe,
            }
        });
        let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
        err.exit_code()
    } else {
        write_runtime_scope_error(err, false)
    }
}

pub fn run_call(cwd: &Path, req: &CallRequest, env: &BTreeMap<String, String>) -> i32 {
    run_call_inner(cwd, req, None, None, env, false).0
}

/// Invoke one headless Interpreter call, capturing its JSON stdout envelope instead
/// of writing it to the parent process stdout. Sets `interpreter_only: true` so the
/// hosted runner never loops back into Client JIT.
pub fn run_call_captured(
    cwd: &Path,
    req: &CallRequest,
    env: &BTreeMap<String, String>,
) -> (i32, Option<String>) {
    run_call_inner(cwd, req, None, None, env, true)
}

/// Invoke one headless Interpreter call with shared session world state and
/// optimistic world revision continuity for mixed local/hosted Stories.
pub fn run_call_captured_with_world(
    cwd: &Path,
    req: &CallRequest,
    world: Option<&Value>,
    expected_world_revision: Option<u64>,
    env: &BTreeMap<String, String>,
) -> (i32, Option<String>) {
    run_call_inner(cwd, req, world, expected_world_revision, env, true)
}

fn run_call_inner(
    cwd: &Path,
    req: &CallRequest,
    world: Option<&Value>,
    expected_world_revision: Option<u64>,
    env: &BTreeMap<String, String>,
    capture: bool,
) -> (i32, Option<String>) {
    let json_mode = req.json || capture;
    let (policy_root, runtime_policy) = match load_runtime_policy_for_cwd(cwd) {
        Ok(loaded) => loaded,
        Err(err) => {
            if capture {
                let envelope = json!({
                    "ok": false,
                    "error": {
                        "code": err.code(),
                        "message": redact_secrets(err.message(), &[]),
                    }
                });
                return (err.exit_code(), Some(envelope.to_string()));
            }
            return (emit_call_scope_error(&err, req.json), None);
        }
    };
    let mut explicit_words = vec![req.target.clone()];
    if let Some(ref prompt) = req.prompt {
        explicit_words.push(prompt.clone());
    }
    if let Err(err) = validate_explicit_words_against_runtime_policy(
        &policy_root,
        cwd,
        &explicit_words,
        &runtime_policy,
    ) {
        if capture {
            let envelope = json!({
                "ok": false,
                "error": {
                    "code": err.code(),
                    "message": redact_secrets(err.message(), &[]),
                }
            });
            return (err.exit_code(), Some(envelope.to_string()));
        }
        return (emit_call_scope_error(&err, req.json), None);
    }

    let mut bridge = match prepare_bridge(cwd, env, true, true, req.quiet || capture) {
        Ok(b) => b,
        Err((code, msg)) => {
            let safe = redact_secrets(&msg, &[]);
            if capture {
                let envelope = json!({
                    "ok": false,
                    "error": {
                        "code": "runtime_unavailable",
                        "message": safe,
                    }
                });
                return (code, Some(envelope.to_string()));
            }
            if req.json {
                let envelope = json!({
                    "ok": false,
                    "error": {
                        "code": "runtime_unavailable",
                        "message": safe,
                    }
                });
                let _ = write_stdout_epipe_safe(&format!("{envelope}\n"));
            } else {
                write_err(&format!("{safe}\n"));
            }
            return (code, None);
        }
    };
    if json_mode {
        bridge
            .child_env
            .insert("PDD_CALL_JSON_MODE".to_string(), "1".to_string());
    }
    let slot = capture.then(|| Arc::new(Mutex::new(None)));
    if let Some(ref s) = slot {
        bridge.check_output = Some(Arc::clone(s));
    }
    let overlay = collect_scenario_overlay(cwd);
    let repo_metadata = resolve_repo_metadata(cwd, env, req.no_repo_metadata);
    let mut payload = json!({
        "cwd": cwd.to_string_lossy(),
        "target": req.target,
        "operation": req.operation,
        "input": req.input,
        "prompt": req.prompt,
        "fresh": req.fresh,
        "new_session": req.new_session,
        "max_calls": req.max_calls,
        "json": json_mode,
        "quiet": req.quiet || capture,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": overlay.compiled_scenarios,
        "authored_line_counts": overlay.authored_line_counts,
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
    });
    if capture {
        payload["interpreter_only"] = Value::Bool(true);
        if let Some(w) = world {
            payload["world"] = w.clone();
        }
        if let Some(rev) = expected_world_revision {
            payload["expected_world_revision"] = json!(rev);
        }
    }
    let code = spawn_runner(&bridge, "call", cwd, &payload, json_mode, capture, false);
    let captured = slot.and_then(|s| s.lock().ok().and_then(|mut g| g.take()));
    (code, captured)
}

pub const CHECK_MAX_CALLS: u64 = 1000;
pub const TRY_MAX_CALLS: u64 = 10000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaxCallsBudgetResult {
    pub ok: bool,
    pub ceiling: u64,
    pub max_calls: Option<i64>,
    pub forward_auto_rollover: bool,
    pub error_code: Option<&'static str>,
    pub exit_code: i32,
}

pub fn validate_max_calls_budget(
    mode: &str,
    max_calls: Option<i64>,
    auto_rollover: bool,
    serve: bool,
) -> MaxCallsBudgetResult {
    let ceiling = if mode == "try" {
        TRY_MAX_CALLS
    } else {
        CHECK_MAX_CALLS
    };
    if auto_rollover && (mode != "try" || !serve) {
        return MaxCallsBudgetResult {
            ok: false,
            ceiling,
            max_calls: None,
            forward_auto_rollover: false,
            error_code: Some("auto_rollover_requires_serve"),
            exit_code: 2,
        };
    }
    if let Some(mc) = max_calls {
        if mc < 1 || mc as u64 > ceiling {
            return MaxCallsBudgetResult {
                ok: false,
                ceiling,
                max_calls: None,
                forward_auto_rollover: false,
                error_code: Some("invalid_max_calls"),
                exit_code: 2,
            };
        }
    }
    MaxCallsBudgetResult {
        ok: true,
        ceiling,
        max_calls,
        forward_auto_rollover: auto_rollover,
        error_code: None,
        exit_code: 0,
    }
}

#[cfg(test)]
mod budget_tests {
    use super::*;

    #[test]
    fn validate_max_calls_budget_splits_try_and_check_ceilings() {
        for valid in [1, 1000, 1001, 2000, 5000, 10000] {
            let res = validate_max_calls_budget("try", Some(valid), false, false);
            assert!(res.ok, "expected try max_calls={valid} to pass");
            assert_eq!(res.ceiling, TRY_MAX_CALLS);
            assert_eq!(res.max_calls, Some(valid));
            assert_eq!(res.exit_code, 0);
        }
        for invalid in [0, -1, 10001, 999999] {
            let res = validate_max_calls_budget("try", Some(invalid), false, false);
            assert!(!res.ok, "expected try max_calls={invalid} to fail");
            assert_eq!(res.error_code, Some("invalid_max_calls"));
            assert_eq!(res.exit_code, 2);
        }
        for mode in ["check", "lint"] {
            let ok_1000 = validate_max_calls_budget(mode, Some(1000), false, false);
            assert!(ok_1000.ok);
            assert_eq!(ok_1000.ceiling, CHECK_MAX_CALLS);
            let bad_1001 = validate_max_calls_budget(mode, Some(1001), false, false);
            assert!(!bad_1001.ok);
            assert_eq!(bad_1001.ceiling, CHECK_MAX_CALLS);
            assert_eq!(bad_1001.error_code, Some("invalid_max_calls"));
            assert_eq!(bad_1001.exit_code, 2);
        }
        let ok_roll = validate_max_calls_budget("try", Some(2000), true, true);
        assert!(ok_roll.ok && ok_roll.forward_auto_rollover);
        let bad_roll = validate_max_calls_budget("try", Some(2000), true, false);
        assert!(!bad_roll.ok);
        assert_eq!(bad_roll.error_code, Some("auto_rollover_requires_serve"));
        assert_eq!(bad_roll.exit_code, 2);
    }

    #[test]
    fn plan_headless_call_honors_try_budget_up_to_10000() {
        let base = HeadlessCallPlanRequest {
            target: "place-order",
            operation: "place_order",
            input_json: None,
            input_file: None,
            stdin: false,
            prompt: None,
            fresh: false,
            new_session: false,
            max_calls: Some(2000),
            json: true,
            quiet: false,
        };
        assert!(plan_headless_call(&base).ok);
        let max_ok = HeadlessCallPlanRequest {
            max_calls: Some(10000),
            ..base
        };
        assert!(plan_headless_call(&max_ok).ok);
        let over = HeadlessCallPlanRequest {
            max_calls: Some(10001),
            ..base
        };
        let res_over = plan_headless_call(&over);
        assert!(!res_over.ok);
        assert_eq!(res_over.error_code.as_deref(), Some("invalid_max_calls"));
        assert_eq!(res_over.exit_code, 2);
        let zero = HeadlessCallPlanRequest {
            max_calls: Some(0),
            ..base
        };
        assert_eq!(
            plan_headless_call(&zero).error_code.as_deref(),
            Some("invalid_max_calls")
        );
    }
}

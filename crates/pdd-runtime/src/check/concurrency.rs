//! Adaptive AIMD multi-story check concurrency (`adaptive-concurrency.mjs`),
//! local pass-cache eligibility helpers (`declarationCacheReason` / `passSatisfiesMaxCalls`),
//! and read-only `--request <UUID>` run inspection (`runtime-client.mjs:5473-5498`).

use crate::check::reconcile::is_valid_uuid;
use crate::check::render::{outcome_exit_code, render_json, render_text};
use crate::client::state::BatchRow;
use crate::client::{valid_browser_link, BrowserLinkKind, RuntimeClient};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::Path;

pub const DEFAULT_CHECK_CONCURRENCY: usize = 4;
pub const ADAPTIVE_RECOVERY_SUCCESSES: usize = 2;

/// Bounded AIMD concurrency window (`adaptive-concurrency.mjs`).
/// Starts at `max` (default 4), halves on 429/contention down to 1,
/// and increments by +1 after 2 consecutive clean completions.
#[derive(Debug, Clone)]
pub struct AdaptiveConcurrency {
    max: usize,
    current: usize,
    clean_completions: usize,
    active: usize,
}

impl AdaptiveConcurrency {
    pub fn new(max: usize) -> Self {
        let clamped = max.max(1);
        Self {
            max: clamped,
            current: clamped,
            clean_completions: 0,
            active: 0,
        }
    }

    pub fn window(&self) -> usize {
        self.current
    }

    pub fn active(&self) -> usize {
        self.active
    }

    pub fn can_start(&self) -> bool {
        self.active < self.current
    }

    pub fn on_start(&mut self) {
        self.active = self.active.saturating_add(1);
    }

    pub fn on_contention(&mut self) {
        self.current = (self.current / 2).max(1);
        self.clean_completions = 0;
    }

    pub fn on_finish(&mut self, contended: bool) {
        self.active = self.active.saturating_sub(1);
        if contended {
            self.on_contention();
        } else if self.current < self.max {
            self.clean_completions += 1;
            if self.clean_completions >= ADAPTIVE_RECOVERY_SUCCESSES {
                self.current = (self.current + 1).min(self.max);
                self.clean_completions = 0;
            }
        }
    }
}

pub use crate::client::state::{pass_identity_is_valid, pass_satisfies_max_calls};

/// Port of `runtime-client.mjs::declarationCacheReason` (`6334-6390`).
/// Returns `Err(reason)` if a scenario declares AI-played simulation fakes or a non-fixed
/// live clock so non-deterministic passes are never served from local pass cache.
pub fn declaration_cache_eligibility(doc: Option<&Value>) -> Result<(), &'static str> {
    let Some(doc) = doc.and_then(Value::as_object) else {
        return Ok(());
    };
    let check_sim = |sim: &Value| -> Result<(), &'static str> {
        let Some(map) = sim.as_object() else {
            return Ok(());
        };
        for (key, binding) in map {
            let Some(bo) = binding.as_object() else {
                continue;
            };
            let action = bo.get("action").and_then(Value::as_str).unwrap_or("");
            let kind = bo.get("kind").and_then(Value::as_str).unwrap_or("");
            let mode = bo.get("mode").and_then(Value::as_str).unwrap_or("");
            if matches!(action, "ai" | "llm" | "model" | "ai.fake" | "model.fake")
                || matches!(kind, "ai" | "llm" | "model" | "fake")
                || matches!(mode, "ai" | "llm" | "model" | "live")
                || bo.get("ai").and_then(Value::as_bool) == Some(true)
                || bo.get("deterministic").and_then(Value::as_bool) == Some(false)
            {
                return Err("runs again: simulation uses AI-played or non-deterministic fake");
            }
            if key == "clock.now" || key.ends_with(".clock.now") {
                let has_fixed = bo.get("value").is_some()
                    || bo.get("fixed").is_some()
                    || bo.get("timestamp").is_some()
                    || bo.get("cases").is_some()
                    || action == "return";
                if !has_fixed {
                    return Err("runs again: clock.now is not fixed to a deterministic timestamp");
                }
            }
        }
        Ok(())
    };

    if let Some(sim) = doc.get("simulation") {
        check_sim(sim)?;
    }
    if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
        for step in steps {
            if let Some(overrides) = step.get("simulation_overrides") {
                check_sim(overrides)?;
            }
        }
    }
    Ok(())
}

/// Read-only `pdd test --request <UUID>` lookup (`runtime-client.mjs:5473-5498`).
/// Issues a single `GET /v1/runs/{uuid}` with 0 AI calls and never dispatches a new check.
pub fn run_request_mode(
    _cwd: &Path,
    request_id: &str,
    json: bool,
    details: bool,
    env: &BTreeMap<String, String>,
) -> i32 {
    let req_id = request_id.trim();
    if !is_valid_uuid(req_id) {
        write_stderr_safe(&format!(
            "Invalid request UUID \"{req_id}\". Pass a canonical request UUID.\n"
        ));
        return 2;
    }
    let client = match RuntimeClient::from_env(env) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    let reply = match client.get_json(&format!("/v1/runs/{req_id}"), None) {
        Ok(r) => r,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    if reply.status() == 404 {
        write_stderr_safe(&format!("No run found for request ID {req_id}.\n"));
        return 4;
    }
    if reply.status() == 410 {
        write_stderr_safe(&format!("Run {req_id} has expired on the interpreter.\n"));
        return 3;
    }
    let Some(doc) = (reply.status() == 200).then(|| reply.json()).flatten() else {
        write_stderr_safe(&format!(
            "Could not read run {req_id} (HTTP {}).\n",
            reply.status()
        ));
        return 3;
    };

    let state = doc
        .get("state")
        .and_then(Value::as_str)
        .unwrap_or("unknown")
        .to_string();
    let res = doc.get("result");
    let report = res.and_then(|r| r.get("report"));
    let test_name = doc
        .get("scenario")
        .or_else(|| res.and_then(|r| r.get("scenario")))
        .or_else(|| report.and_then(|r| r.get("scenario")))
        .and_then(Value::as_str)
        .unwrap_or(req_id)
        .to_string();
    let story_name = doc
        .get("story")
        .or_else(|| res.and_then(|r| r.get("story")))
        .and_then(Value::as_str)
        .unwrap_or(&test_name)
        .to_string();
    let calls = doc
        .get("usage")
        .and_then(|u| u.get("calls").or_else(|| u.get("ai_calls")))
        .cloned();
    let report_url = doc
        .get("report_url")
        .or_else(|| res.and_then(|r| r.get("report_url")))
        .and_then(Value::as_str)
        .and_then(|u| valid_browser_link(u, client.origin(), BrowserLinkKind::Report));
    let reason = doc
        .get("error")
        .and_then(|e| e.get("message"))
        .or_else(|| report.and_then(|r| r.get("reason")))
        .and_then(Value::as_str)
        .map(String::from);
    let reason_code = doc
        .get("error")
        .and_then(|e| e.get("code"))
        .and_then(Value::as_str)
        .map(String::from);

    let row = BatchRow {
        test: test_name,
        story: story_name,
        story_path: None,
        title: None,
        state: state.clone(),
        request_ids: vec![req_id.to_string()],
        calls,
        accounting_complete: Some(matches!(state.as_str(), "passed" | "failed" | "refused")),
        seconds: None,
        reason_code,
        reason,
        report_url: report_url.clone(),
        engine_sha: doc
            .get("engine_sha")
            .and_then(Value::as_str)
            .map(String::from),
        requested_model: doc
            .get("requested_model")
            .and_then(Value::as_str)
            .map(String::from),
        failed_checks: report
            .and_then(|r| r.get("failed_checks"))
            .and_then(Value::as_array)
            .cloned(),
        checks: report
            .and_then(|r| r.get("checks"))
            .and_then(Value::as_array)
            .cloned(),
        all_checks: None,
        refusals: res
            .and_then(|r| r.get("refusals"))
            .and_then(Value::as_array)
            .cloned(),
        cached_at: None,
        draft: None,
        restarted_once: None,
        cap: None,
        dropped_clause_citations: None,
        clause_warnings: None,
        targeted_scenario: None,
        sibling_covered_criteria: None,
        reservation_reconciled: None,
        note: None,
        recovery_state: None,
        binding_plan: None,
    };
    let rows = vec![row];
    let rendered = if json {
        render_json(&rows, None, report_url.as_deref(), &[])
    } else {
        render_text(&rows, None, report_url.as_deref(), details, &[])
    };
    let _ = write_stdout_epipe_safe(&rendered);
    outcome_exit_code(&rows)
}

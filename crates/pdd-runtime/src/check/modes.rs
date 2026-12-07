//! Offline preview, read, reconcile, and local-lint modes for `pdd test` / `pdd lint`.

use crate::check::binding_plan::{build_binding_coverage, build_binding_plan};
use crate::check::reconcile::{
    format_batch_reconciliation, format_check_reconciliation, format_stale_reconciliation,
    is_valid_batch_id, is_valid_uuid, reconcile_check_batch, reconcile_check_receipt,
    reconcile_stale_reservations,
};
use crate::check::render::{
    self, outcome_exit_code, render_json, render_json_with_meta, render_text, CheckJsonMeta,
    CheckRowMeta,
};
use crate::check::CheckOptions;
use crate::client::archive::{
    capture_source, compute_story_dependency_closure, CaptureSourceOptions, CapturedSource,
};
use crate::client::auth::resolve_runtime_state_dir;
use crate::client::state::{
    list_repo_batches, load_batch, load_batch_summary, load_repo_state, load_run_receipt,
    save_batch, save_batch_summary, save_run_receipt, BatchRecord, BatchRow,
};
use crate::client::{
    is_terminal_job_state, job_identity_conflicts, valid_browser_link, BrowserLinkKind,
    RuntimeClient,
};
use pdd_core::discovery::preflight::PreflightCache;
use pdd_core::discovery::scenario_cmds::{lint_short_scenario_files, normalize_selection_words};
use pdd_core::discovery::{
    contract_cap_refusals, discover_project, select_tests, DiscoveredProject, MatchedTest,
};
use pdd_core::prompt_meta::interface_blocks;
use pdd_infra::redact::cause_text;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

fn format_size(bytes: usize) -> String {
    if bytes < 1024 {
        format!("{bytes} bytes")
    } else if bytes < 1024 * 1024 {
        format!("{} KB", (bytes as f64 / 1024.0).round() as u64)
    } else {
        format!("{:.1} MB", bytes as f64 / (1024.0 * 1024.0))
    }
}

pub(crate) fn contract_cap_exit(
    found: &DiscoveredProject,
    test: &MatchedTest,
    preflight: &mut PreflightCache,
    opts: &CheckOptions,
) -> Option<i32> {
    if opts.lint_only {
        return None;
    }
    let cap = contract_cap_refusals(found, test, preflight);
    let first = cap.first()?;
    if opts.json {
        let payload = serde_json::json!({
            "schema_version": "pdd.check.v1",
            "exit_code": 4,
            "rows": [],
            "reason": { "code": first.code(), "message": first.message() },
            "problems": cap.iter().map(|problem| problem.message()).collect::<Vec<_>>(),
        });
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else {
        write_stderr_safe(&format!(
            "{}: {}: {}\n",
            test.path(),
            first.code(),
            first.message()
        ));
    }
    Some(4)
}

pub(crate) fn run_files_preview(
    real_root: &Path,
    found: &DiscoveredProject,
    selected: &[MatchedTest],
    app_map: Option<&str>,
    exclude_fixture_projects: bool,
    affected_meta: Option<(&[String], &[String], &[String])>,
    json: bool,
) -> i32 {
    let mut broken_count = 0usize;
    let mut preview_rows: Vec<Value> = Vec::with_capacity(selected.len());
    let mut sendable_paths: Vec<String> = Vec::new();
    let mut preflight = PreflightCache::default();
    for t in selected {
        if let Some(err) = t.error() {
            broken_count += 1;
            preview_rows.push(serde_json::json!({
                "test": t.path(),
                "story": t.story(),
                "state": "not run",
                "unsent": true,
                "refusals": [{ "code": "broken-test", "message": err }],
                "reason": { "code": "broken-test", "message": err },
            }));
        } else if let Some(refusal) = t.short_refusal() {
            broken_count += 1;
            let msg = format!("{}: {}", refusal.section(), refusal.message());
            preview_rows.push(serde_json::json!({
                "test": t.path(),
                "story": t.story(),
                "state": "not run",
                "unsent": true,
                "refusals": [{ "code": refusal.code(), "message": msg }],
                "reason": { "code": "broken-test", "message": msg },
            }));
        } else {
            let cap = contract_cap_refusals(found, t, &mut preflight);
            if let Some(first) = cap.first() {
                broken_count += 1;
                preview_rows.push(serde_json::json!({
                    "test": t.path(),
                    "story": t.story(),
                    "state": "not run",
                    "unsent": true,
                    "refusals": cap.iter().map(|problem| serde_json::json!({
                        "code": problem.code(), "message": problem.message(), "hint": problem.hint(),
                    })).collect::<Vec<_>>(),
                    "reason": { "code": first.code(), "message": first.message() },
                }));
                continue;
            }
            sendable_paths.push(t.path().to_string());
            let plan = build_binding_plan(real_root, found, t);
            let steps: Vec<Value> = t
                .doc()
                .and_then(|d| d.get("steps"))
                .and_then(Value::as_array)
                .map(|arr| arr.iter().filter(|v| v.is_object()).cloned().collect())
                .unwrap_or_default();
            let app_maps: Vec<String> = t
                .doc()
                .and_then(|d| d.get("app_maps"))
                .and_then(Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect()
                })
                .unwrap_or_default();
            let criteria_arr = t
                .doc()
                .and_then(|d| d.get("criteria"))
                .and_then(Value::as_array);
            let criteria_total = criteria_arr.map_or(0, Vec::len);
            let mut criterion_texts = Map::new();
            if let Some(arr) = criteria_arr {
                for item in arr {
                    if let (Some(id), Some(txt)) = (
                        item.get("id").and_then(Value::as_str),
                        item.get("text").and_then(Value::as_str),
                    ) {
                        criterion_texts.insert(id.to_string(), Value::String(txt.to_string()));
                    }
                }
            }
            preview_rows.push(serde_json::json!({
                "test": t.path(),
                "story": t.story(),
                "state": "ready",
                "refusals": [],
                "binding_plan": plan,
                "steps": steps,
                "app_maps": app_maps,
                "criteria_total": criteria_total,
                "criterion_texts": Value::Object(criterion_texts),
            }));
        }
    }

    let captured = if sendable_paths.is_empty() {
        None
    } else {
        match capture_source(
            real_root,
            &CaptureSourceOptions {
                tests: Some(&sendable_paths),
                extra_paths: &[],
                extra_files: &[],
                app_map,
                exclude_fixture_projects,
            },
        ) {
            Ok(c) => Some(c),
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        }
    };

    let files_arr: Vec<Value> = captured
        .as_ref()
        .map(|c| {
            c.sources()
                .iter()
                .map(|f| {
                    serde_json::json!({
                        "path": f.path(),
                        "size": f.size(),
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    let clauses_arr: Vec<Value> = captured
        .as_ref()
        .map(|c| {
            c.clauses()
                .iter()
                .filter_map(|cl| serde_json::to_value(cl).ok())
                .collect()
        })
        .unwrap_or_default();
    let total_bytes = captured
        .as_ref()
        .map(CapturedSource::total_bytes)
        .unwrap_or(0);
    let source_sha256 = captured
        .as_ref()
        .map(|c| Value::String(c.sha256().to_string()))
        .unwrap_or(Value::Null);
    let known_pdd_paths: BTreeSet<&str> = found
        .tests()
        .iter()
        .map(MatchedTest::path)
        .chain(found.stories().iter().map(|s| s.path()))
        .collect();
    let other_count = captured
        .as_ref()
        .map(|c| {
            c.sources()
                .iter()
                .filter(|f| {
                    !f.path().ends_with(".prompt.md") && !known_pdd_paths.contains(f.path())
                })
                .count()
        })
        .unwrap_or(0);

    let exit_code = if broken_count > 0 { 4 } else { 0 };
    let broken_suffix = if broken_count > 0 {
        format!(" {broken_count} tests could not run.")
    } else {
        String::new()
    };
    let summary_line = format!(
        "{} files, {} ({} bytes). {} of them are not prompt, story or test files.{broken_suffix}",
        files_arr.len(),
        format_size(total_bytes),
        total_bytes,
        other_count
    );
    let coverage = build_binding_coverage(real_root, found, selected);
    let warnings = captured
        .as_ref()
        .map(|c| c.warnings().to_vec())
        .unwrap_or_else(|| found.warnings().to_vec());

    if json {
        let mut payload = Map::new();
        payload.insert(
            "repo".to_string(),
            Value::String(real_root.to_string_lossy().into_owned()),
        );
        payload.insert("exit_code".to_string(), Value::Number(exit_code.into()));
        payload.insert("summary_line".to_string(), Value::String(summary_line));
        payload.insert("source_sha256".to_string(), source_sha256);
        payload.insert("rows".to_string(), Value::Array(preview_rows));
        payload.insert("files".to_string(), Value::Array(files_arr));
        payload.insert("clauses".to_string(), Value::Array(clauses_arr));
        payload.insert("coverage".to_string(), coverage);
        if let Some((affected_tests, affected_stories, omitted_stories)) = affected_meta {
            let baseline_tests: Vec<Value> = found
                .tests()
                .iter()
                .filter(|t| !affected_tests.iter().any(|at| at == t.path()))
                .map(|t| Value::String(t.path().to_string()))
                .collect();
            payload.insert("affected".to_string(), Value::Bool(true));
            payload.insert("ai_calls".to_string(), Value::Number(0.into()));
            payload.insert(
                "affected_stories".to_string(),
                Value::Array(
                    affected_stories
                        .iter()
                        .cloned()
                        .map(Value::String)
                        .collect(),
                ),
            );
            payload.insert(
                "omitted_stories".to_string(),
                Value::Array(omitted_stories.iter().cloned().map(Value::String).collect()),
            );
            payload.insert(
                "check_selection".to_string(),
                serde_json::json!({
                    "mode": "affected",
                    "tests": affected_tests,
                    "baseline_tests": baseline_tests,
                }),
            );
            let changed_paths: Vec<String> = captured
                .as_ref()
                .map(|c| c.dirty_files().to_vec())
                .unwrap_or_default();
            let is_full = omitted_stories.is_empty();
            let reason = if changed_paths.is_empty() {
                "no changed paths; conservative selection"
            } else {
                "changed paths intersect story dependency closure"
            };
            let plan_stories: Vec<Value> = affected_stories
                .iter()
                .map(|sp| {
                    let story_tests: Vec<String> = selected
                        .iter()
                        .filter(|t| t.story_path() == Some(sp.as_str()))
                        .map(|t| t.path().to_string())
                        .collect();
                    let story_closure = compute_story_dependency_closure(
                        real_root,
                        &story_tests,
                        app_map,
                        exclude_fixture_projects,
                    );
                    let closure_set: BTreeSet<&str> =
                        story_closure.iter().map(String::as_str).collect();
                    let story_affected_paths: Vec<String> = changed_paths
                        .iter()
                        .filter(|p| closure_set.contains(p.as_str()))
                        .cloned()
                        .collect();
                    serde_json::json!({
                        "story_path": sp,
                        "tests": story_tests,
                        "role": "target",
                        "reason": reason,
                        "affected_paths": story_affected_paths,
                        "dependency_closure": story_closure,
                    })
                })
                .collect();
            payload.insert(
                "check_plan".to_string(),
                serde_json::json!({
                    "schema_version": "pdd.check-plan.v1",
                    "full": is_full,
                    "base": "HEAD",
                    "changed_paths": changed_paths,
                    "stories": plan_stories,
                    "calls": {
                        "estimated": 0,
                        "maximum": 0,
                        "check_requests": 0,
                        "lint_model_calls": 0,
                    },
                    "call_policy": {
                        "max_calls_override": Value::Null,
                        "per_request_max_calls": [],
                        "max_total_calls": Value::Null,
                        "restart_replacement": "at-most-one",
                        "unbounded_maximum": 0,
                        "planned_maximum": 0,
                        "unresolved_reservations": {
                            "count": 0,
                            "reserved_calls": 0,
                            "batches": [],
                        },
                        "accounting_scope": "logical-interpreter-calls",
                    },
                    "prerequisites": [],
                }),
            );
        }
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string(&Value::Object(payload)).unwrap_or_default()
        ));
        return exit_code;
    }

    if let Some((affected_tests, affected_stories, _omitted_stories)) = affected_meta {
        let total = found.tests().len();
        let baseline = total.saturating_sub(affected_tests.len());
        let _ = write_stdout_epipe_safe(&format!(
            "Affected selection: {} of {} test{} ({} {}) selected; {} omitted baseline test{}. 0 AI calls.\n",
            affected_tests.len(),
            total,
            if total == 1 { "" } else { "s" },
            affected_stories.len(),
            if affected_stories.len() == 1 { "Story" } else { "Stories" },
            baseline,
            if baseline == 1 { "" } else { "s" },
        ));
        let changed_paths: Vec<String> = captured
            .as_ref()
            .map(|c| c.dirty_files().to_vec())
            .unwrap_or_default();
        let reason = if changed_paths.is_empty() {
            "no changed paths; conservative selection"
        } else {
            "changed paths intersect story dependency closure"
        };
        for sp in affected_stories {
            let story_tests: Vec<&str> = selected
                .iter()
                .filter(|t| t.story_path() == Some(sp.as_str()))
                .map(MatchedTest::path)
                .collect();
            let _ = write_stdout_epipe_safe(&format!(
                "  target: {sp} ({}) — {reason}\n",
                story_tests.join(", ")
            ));
        }
    }
    let mut lines = Vec::new();
    for f in &files_arr {
        if let (Some(p), Some(sz)) = (
            f.get("path").and_then(Value::as_str),
            f.get("size").and_then(Value::as_u64),
        ) {
            lines.push(format!("  {p}  {sz} bytes"));
        }
    }
    lines.push(summary_line);
    if let Some(ref c) = captured {
        lines.push(format!("Source SHA-256: {}", c.sha256()));
    }
    for w in &warnings {
        write_stderr_safe(&format!("{w}\n"));
    }
    let _ = write_stdout_epipe_safe(&format!("{}\n", lines.join("\n")));
    exit_code
}

fn render_run_receipt(
    id: &str,
    doc: &Value,
    saved_row: Option<&BatchRow>,
    origin: Option<&str>,
    opts: &CheckOptions,
) -> i32 {
    let state = doc["state"].as_str().unwrap_or("unknown");
    let string_at = |path| doc.pointer(path).and_then(Value::as_str).map(str::to_owned);
    let array_at = |path| doc.pointer(path).and_then(Value::as_array).cloned();
    let report_checks = super::parse::collect_report_checks(doc);
    let checks = (!report_checks.is_empty())
        .then_some(report_checks)
        .or_else(|| array_at("/result/checks"))
        .or_else(|| array_at("/result/report/checks"));
    let (reason_code, reason) = super::parse::job_reason(doc);
    let mut row = BatchRow {
        test: string_at("/scenario")
            .or_else(|| string_at("/test"))
            .or_else(|| saved_row.map(|row| row.test.clone()))
            .unwrap_or_else(|| id.to_owned()),
        story: saved_row.map_or_else(|| id.to_owned(), |row| row.story.clone()),
        story_path: saved_row.and_then(|row| row.story_path.clone()),
        title: saved_row.and_then(|row| row.title.clone()),
        state: state.to_owned(),
        reason_code: reason_code.map(str::to_owned),
        reason: reason.map(str::to_owned),
        request_ids: vec![id.to_owned()],
        calls: doc
            .pointer("/usage/calls")
            .or_else(|| doc.pointer("/usage/ai_calls"))
            .or_else(|| doc.pointer("/result/calls"))
            .cloned(),
        accounting_complete: doc
            .pointer("/usage/accounting_complete")
            .and_then(Value::as_bool)
            .or_else(|| Some(is_terminal_job_state(state))),
        report_url: safe_report_url(
            doc["report_url"]
                .as_str()
                .or_else(|| doc.pointer("/result/report_url").and_then(Value::as_str)),
            origin,
        ),
        engine_sha: string_at("/engine_sha"),
        requested_model: string_at("/requested_model"),
        failed_checks: array_at("/result/failed_checks"),
        checks,
        refusals: array_at("/result/refusals").or_else(|| array_at("/result/problems")),
        ..Default::default()
    };
    if opts.details {
        row.all_checks = row.checks.clone().or_else(|| row.failed_checks.clone());
    }
    let report = row.report_url.as_deref();
    let rows = std::slice::from_ref(&row);
    let out = if opts.json {
        let mut result = render::check_result_json(rows, None, report, &[]);
        if let (Some(result), Some(raw)) = (result.as_object_mut(), doc.as_object()) {
            for (key, value) in raw {
                result.entry(key.clone()).or_insert_with(|| value.clone());
            }
        }
        format!("{result}\n")
    } else {
        render_text(rows, None, report, opts.details, &[])
    };
    let _ = write_stdout_epipe_safe(&out);
    render::exit_for(&row.state)
}

fn read_run(
    root: &Path,
    state_dir: &Path,
    id: &str,
    opts: &CheckOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let client = match RuntimeClient::from_env(env) {
        Ok(client) => client,
        Err(err) => {
            write_stderr_safe(&format!("{}\n", err.message()));
            return err.exit_code();
        }
    };
    for batch in list_repo_batches(state_dir, root).into_iter().rev() {
        if client.login() == "unknown"
            || batch.login.as_deref() != Some(client.login())
            || !is_valid_batch_id(&batch.batch)
            || !std::fs::symlink_metadata(state_dir.join("batches").join(&batch.batch))
                .is_ok_and(|meta| meta.file_type().is_dir())
        {
            continue;
        }
        let Some(doc) = load_run_receipt(state_dir, &batch.batch, id) else {
            continue;
        };
        let settled = doc["state"].as_str().is_some_and(|state| {
            !state.is_empty() && state != "unknown" && is_terminal_job_state(state)
        });
        if settled && !job_identity_conflicts(&doc, id, None) {
            let row = batch
                .rows
                .iter()
                .find(|row| row.request_ids.last().is_some_and(|last| last == id));
            return render_run_receipt(id, &doc, row, batch.origin.as_deref(), opts);
        }
    }

    match client.poll_run(id, None, false, |_| {}) {
        Ok(reply) => {
            if let Some(doc) = reply.json() {
                if job_identity_conflicts(doc, id, None) {
                    write_stderr_safe("The interpreter answered with another request ID.\n");
                    return 3;
                }
                return render_run_receipt(id, doc, None, Some(client.origin()), opts);
            }
            write_stderr_safe(&format!("Run {id} returned HTTP {}.\n", reply.status()));
            3
        }
        Err(err) => {
            write_stderr_safe(&format!("{}\n", err.message()));
            err.exit_code()
        }
    }
}

pub(crate) fn run_read_mode(
    real_root: &Path,
    target: Option<&str>,
    opts: &CheckOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let state_dir = match resolve_runtime_state_dir(env, Some(real_root), false, true) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    if let Some(id) = target.filter(|id| is_valid_uuid(id)) {
        return read_run(real_root, &state_dir, id, opts, env);
    }

    let batch_id = match target.filter(|s| !s.is_empty()) {
        Some(b) => b.to_string(),
        None => {
            let repo_state = load_repo_state(&state_dir, real_root);
            match repo_state.last_batch {
                Some(b) => b,
                None => {
                    write_stderr_safe("No saved test batch found for this repository.\n");
                    return 2;
                }
            }
        }
    };

    let mut record = match load_batch(&state_dir, &batch_id) {
        Ok(r) => r,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return 2;
        }
    };
    if !record.root.is_empty() {
        let rec_root = std::fs::canonicalize(Path::new(&record.root))
            .unwrap_or_else(|_| Path::new(&record.root).to_path_buf());
        let cur_root = std::fs::canonicalize(real_root).unwrap_or_else(|_| real_root.to_path_buf());
        if rec_root != cur_root {
            write_stderr_safe(&format!(
                "Batch {batch_id} belongs to a different repository ({}).\n",
                record.root
            ));
            return 2;
        }
    }
    if let Some(code) = verify_batch_owner(record.login.as_deref(), env) {
        return code;
    }

    sanitize_batch_report_links(&mut record);

    let batch_deadline = opts.batch_deadline(Instant::now());
    let mut updated = false;
    let mut access_exit = None;
    if record.rows.iter().any(|row| open_request_id(row).is_some()) {
        let client = match RuntimeClient::from_env(env) {
            Ok(client) => client,
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message()));
                return err.exit_code();
            }
        };
        let origin = record
            .origin
            .get_or_insert_with(|| client.origin().to_owned());
        for row in &mut record.rows {
            let Some(req_id) = open_request_id(row).map(str::to_owned) else {
                continue;
            };
            let mut doc = match client.wait_for_run_checked(
                &req_id,
                Some(if record.intent == "lint" {
                    "lint"
                } else {
                    "check"
                }),
                None,
                opts.run_deadline(Instant::now(), batch_deadline),
                opts.poll_ms,
                false,
                false,
                |_, _| {},
            ) {
                Ok(doc) => doc,
                Err(err) => {
                    let has_saved_diagnosis = [&row.reason, &row.reason_code]
                        .into_iter()
                        .flatten()
                        .any(|value| !value.trim().is_empty());
                    if err.code() != "run-not-found"
                        || row.state != "unknown"
                        || !has_saved_diagnosis
                    {
                        row.reason_code = Some(err.code().to_owned());
                        row.reason = Some(err.message().to_owned());
                    }
                    updated = true;
                    if err.exit_code() == 5 {
                        // Access errors apply to the whole runtime connection.
                        access_exit = Some(err.exit_code());
                        break;
                    }
                    continue;
                }
            };
            if let Some(job) = doc.as_object_mut() {
                job.entry("requestId")
                    .or_insert_with(|| Value::String(req_id.clone()));
            }
            if let Err(err) = save_run_receipt(&state_dir, &record.batch, &req_id, &doc) {
                write_stderr_safe(&format!("{err}\n"));
                continue;
            }
            row.state = doc["state"].as_str().unwrap_or("unknown").to_owned();
            row.reason_code = doc
                .pointer("/reason/code")
                .and_then(Value::as_str)
                .map(String::from);
            row.reason = doc["reason"]
                .as_str()
                .or_else(|| doc.pointer("/reason/message").and_then(Value::as_str))
                .map(String::from);
            row.report_url = doc["report_url"]
                .as_str()
                .or_else(|| doc.pointer("/result/report_url").and_then(Value::as_str))
                .and_then(|url| valid_browser_link(url, client.origin(), BrowserLinkKind::Report))
                .and_then(|url| safe_report_url(Some(&url), Some(origin)));
            row.calls = doc.pointer("/usage/calls").cloned();
            row.accounting_complete = doc
                .pointer("/usage/accounting_complete")
                .and_then(Value::as_bool)
                .or_else(|| Some(row.calls.as_ref().and_then(Value::as_u64).is_some()));
            row.failed_checks = doc
                .pointer("/result/failed_checks")
                .and_then(Value::as_array)
                .cloned();
            row.checks = doc
                .pointer("/result/checks")
                .and_then(Value::as_array)
                .cloned();
            row.refusals = doc
                .pointer("/result/refusals")
                .and_then(Value::as_array)
                .cloned();
            updated = true;
        }
    }
    if updated {
        record.report_url = super::batch_report_url(&record.rows).map(str::to_owned);
        if let Err(err) = save_batch(&state_dir, &record) {
            write_stderr_safe(&format!("{err}\n"));
        }
    }

    let saved = load_batch_summary(&state_dir, &record.batch);
    // A standalone lint can refuse even when it has no selected scenario rows.
    let lint_exit = saved
        .as_ref()
        .filter(|_| record.intent == "lint" && !updated)
        .and_then(|summary| summary["exit_code"].as_i64())
        .and_then(|code| i32::try_from(code).ok());
    let exit_code = access_exit
        .or(lint_exit)
        .unwrap_or_else(|| outcome_exit_code(&record.rows));
    let read_json = (updated || opts.json).then(|| {
        let current = saved
            .as_ref()
            .and_then(|summary| summary["rows"].as_array())
            .is_some_and(|rows| {
                rows.len() == record.rows.len()
                    && rows.iter().zip(&record.rows).all(|(summary, row)| {
                        summary["test"].as_str() == Some(&row.test)
                            && summary["state"].as_str() == Some(&row.state)
                    })
            });
        let refresh = updated || (saved.is_some() && !current);
        let raw_json = match saved {
            Some(mut summary) if !refresh => {
                sanitize_saved_report_links(&mut summary, record.origin.as_deref());
                summary.to_string()
            }
            saved => render_saved_batch(&record, saved.as_ref(), &state_dir, real_root),
        };
        let output = crate::check::uncited::attach_uncited_to_json(
            &raw_json, exit_code, &state_dir, real_root,
        );
        let Ok(mut summary) = serde_json::from_str::<Value>(&output) else {
            return output;
        };
        summary["exit_code"] = Value::from(exit_code);
        if refresh {
            if let Err(err) = save_batch_summary(&state_dir, &record.batch, &summary) {
                write_stderr_safe(&format!("{err}\n"));
            }
        }
        summary.to_string()
    });
    let out = if opts.json {
        format!("{}\n", read_json.unwrap_or_default().trim_end())
    } else {
        let base_text = render_text(
            &record.rows,
            Some(&record.batch),
            record.report_url.as_deref(),
            opts.details,
            &[],
        );
        crate::check::uncited::append_uncited_to_text(
            &base_text,
            exit_code,
            &state_dir,
            &record.batch,
            real_root,
            opts.details,
        )
    };
    let _ = write_stdout_epipe_safe(&out);
    exit_code
}

pub(super) fn sanitize_batch_report_links(record: &mut BatchRecord) {
    let origin = record.origin.as_deref();
    record.report_url = safe_report_url(record.report_url.as_deref(), origin);
    for row in &mut record.rows {
        row.report_url = safe_report_url(row.report_url.as_deref(), origin);
    }
}

fn safe_report_url(url: Option<&str>, origin: Option<&str>) -> Option<String> {
    valid_browser_link(url?, origin?, BrowserLinkKind::Report)
}

pub(super) fn sanitize_saved_report_links(summary: &mut Value, origin: Option<&str>) {
    if let Some(summary) = summary.as_object_mut() {
        let url = safe_report_url(summary.get("report_url").and_then(Value::as_str), origin);
        if let Some(url) = url {
            summary.insert("report_url".to_owned(), Value::String(url));
        } else {
            summary.remove("report_url");
        }
        if let Some(rows) = summary.get_mut("rows").and_then(Value::as_array_mut) {
            for row in rows {
                if let Some(url) = row.get_mut("report_url") {
                    *url = Value::from(safe_report_url(url.as_str(), origin));
                }
            }
        }
    }
}

fn open_request_id(row: &BatchRow) -> Option<&str> {
    if row.state != "unknown" && is_terminal_job_state(&row.state) {
        return None;
    }
    row.request_ids
        .last()
        .map(String::as_str)
        .filter(|id| is_valid_uuid(id))
}

fn render_saved_batch(
    record: &BatchRecord,
    saved: Option<&Value>,
    state_dir: &Path,
    root: &Path,
) -> String {
    let mut warnings: Vec<String> = saved
        .and_then(|summary| summary["warnings"].as_array())
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect();
    for row in &record.rows {
        for warning in row.clause_warnings.iter().flatten() {
            let warning = format!("{}: {warning}", row.test);
            if !warnings.contains(&warning) {
                warnings.push(warning);
            }
        }
    }
    let Some(saved) = saved.filter(|summary| summary["check_plan"].is_object()) else {
        return render_json(
            &record.rows,
            Some(&record.batch),
            record.report_url.as_deref(),
            &warnings,
        );
    };

    let row_meta = record
        .rows
        .iter()
        .map(|row| {
            let old_row = saved["rows"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|item| item["test"].as_str() == Some(&row.test));
            let field = |key| old_row.and_then(|item| item.get(key)).cloned();
            (
                row.test.clone(),
                CheckRowMeta {
                    binding_plan: field("binding_plan"),
                    compatibility: field("compatibility"),
                    client_advice: field("client_advice"),
                    job_doc: row
                        .request_ids
                        .last()
                        .filter(|id| is_valid_uuid(id))
                        .and_then(|id| load_run_receipt(state_dir, &record.batch, id)),
                    dependency_closure: Vec::new(),
                },
            )
        })
        .collect();
    let full = saved["check_plan"]["full"].as_bool().unwrap_or(false);
    let rendered = render_json_with_meta(
        &record.rows,
        Some(&record.batch),
        &warnings,
        &CheckJsonMeta {
            repo: root,
            source_sha256: record.source_sha256.as_deref(),
            coverage: saved["coverage"].clone(),
            max_calls_override: record.max_calls,
            max_total_calls: record.max_total_calls,
            full,
            explicit_selection: !full,
            row_meta: &row_meta,
        },
    );
    let Ok(mut summary) = serde_json::from_str::<Value>(&rendered) else {
        return rendered;
    };
    summary["check_plan"] = saved["check_plan"].clone();
    if let Some(selection) = saved.get("check_selection") {
        summary["check_selection"] = selection.clone();
    }
    if let Some(url) = &record.report_url {
        summary["report_url"] = Value::String(url.clone());
    }
    summary.to_string()
}

pub(crate) fn run_reconcile_mode(
    _real_root: &Path,
    target: &str,
    json: bool,
    env: &BTreeMap<String, String>,
) -> i32 {
    let trimmed = target.trim();
    let is_uuid = is_valid_uuid(trimmed);
    let is_batch = is_valid_batch_id(trimmed);
    if !is_uuid && !is_batch {
        write_stderr_safe(&format!(
            "Invalid --reconcile target \"{}\". Pass a CHECK request UUID or a local batch ID (e.g. 20261107-182617-8r61).\n",
            cause_text(trimmed, &[])
        ));
        return 2;
    }
    if is_batch {
        let state_dir = match resolve_runtime_state_dir(env, Some(_real_root), false, true) {
            Ok(d) => d,
            Err((code, msg)) => {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
        };
        let record = match load_batch(&state_dir, trimmed) {
            Ok(r) => r,
            Err(msg) => {
                write_stderr_safe(&format!("{msg}\n"));
                return 2;
            }
        };
        let has_unresolved = record
            .rows
            .iter()
            .any(|r| crate::check::reconcile::is_unresolved_state(&r.state, r.accounting_complete));
        if !has_unresolved {
            let result = serde_json::json!({
                "schema_version": "pdd-runtime.batch-reconciliation.v1",
                "batch": trimmed,
                "repo": record.root,
                "status": "already-resolved",
                "reconciled_at": crate::check::reconcile::now_iso_utc(),
                "ttl_hours": crate::check::reconcile::default_reconcile_ttl_hours(),
                "settled_count": 0,
                "terminated_count": 0,
                "expired_count": 0,
                "active_count": 0,
                "unavailable_count": 0,
                "cleared_count": 0,
                "remaining_unresolved_count": 0,
                "rows": []
            });
            if json {
                let _ = write_stdout_epipe_safe(&format!(
                    "{}\n",
                    serde_json::to_string(&result).unwrap_or_default()
                ));
            } else {
                let _ =
                    write_stdout_epipe_safe(&format!("{}\n", format_batch_reconciliation(&result)));
            }
            return 0;
        }
        let client = match RuntimeClient::from_env(env) {
            Ok(c) => c,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        };
        match reconcile_check_batch(&client, &state_dir, trimmed) {
            Ok(result) => {
                if json {
                    let _ = write_stdout_epipe_safe(&format!(
                        "{}\n",
                        serde_json::to_string(&result).unwrap_or_default()
                    ));
                } else {
                    let _ = write_stdout_epipe_safe(&format!(
                        "{}\n",
                        format_batch_reconciliation(&result)
                    ));
                }
                let rem = result
                    .get("remaining_unresolved_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(1);
                if rem == 0 {
                    0
                } else {
                    3
                }
            }
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                e.exit_code()
            }
        }
    } else {
        let client = match RuntimeClient::from_env(env) {
            Ok(c) => c,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        };
        match reconcile_check_receipt(&client, trimmed) {
            Ok(result) => {
                if json {
                    let _ = write_stdout_epipe_safe(&format!(
                        "{}\n",
                        serde_json::to_string(&result).unwrap_or_default()
                    ));
                } else {
                    let _ = write_stdout_epipe_safe(&format!(
                        "{}\n",
                        format_check_reconciliation(&result)
                    ));
                }
                if result.get("available").and_then(Value::as_bool) == Some(true) {
                    0
                } else {
                    3
                }
            }
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                e.exit_code()
            }
        }
    }
}

pub(crate) fn run_reconcile_stale_mode(
    real_root: &Path,
    json: bool,
    env: &BTreeMap<String, String>,
) -> i32 {
    let state_dir = match resolve_runtime_state_dir(env, Some(real_root), false, true) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    let batches = crate::client::state::list_repo_batches(&state_dir, real_root);
    let any_unresolved = batches.iter().any(|b| {
        b.rows
            .iter()
            .any(|r| crate::check::reconcile::is_unresolved_state(&r.state, r.accounting_complete))
    });
    if !any_unresolved {
        let result = serde_json::json!({
            "schema_version": "pdd-runtime.stale-reconciliation.v1",
            "repo": real_root.to_string_lossy(),
            "reconciled_at": crate::check::reconcile::now_iso_utc(),
            "ttl_hours": crate::check::reconcile::default_reconcile_ttl_hours(),
            "batches_inspected": 0,
            "batches_cleared": 0,
            "cleared_count": 0,
            "remaining_unresolved_count": 0,
            "batches": []
        });
        if json {
            let _ = write_stdout_epipe_safe(&format!(
                "{}\n",
                serde_json::to_string(&result).unwrap_or_default()
            ));
        } else {
            let _ = write_stdout_epipe_safe(&format!("{}\n", format_stale_reconciliation(&result)));
        }
        return 0;
    }
    let client = match RuntimeClient::from_env(env) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    match reconcile_stale_reservations(&client, &state_dir, real_root) {
        Ok(result) => {
            if json {
                let _ = write_stdout_epipe_safe(&format!(
                    "{}\n",
                    serde_json::to_string(&result).unwrap_or_default()
                ));
            } else {
                let _ =
                    write_stdout_epipe_safe(&format!("{}\n", format_stale_reconciliation(&result)));
            }
            let rem = result
                .get("remaining_unresolved_count")
                .and_then(Value::as_u64)
                .unwrap_or(1);
            if rem == 0 {
                0
            } else {
                3
            }
        }
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            e.exit_code()
        }
    }
}

pub(crate) fn run_local_scenario_lint(
    real_root: &Path,
    cwd: &Path,
    words: &[String],
    json: bool,
) -> i32 {
    let found = match discover_project(real_root, words.is_empty()) {
        Ok(f) => f,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    let norm_words = normalize_selection_words(words, cwd, real_root, &found);
    let sel = select_tests(&found, &norm_words);
    let mut problems: Vec<String> = Vec::new();
    let mut warnings: Vec<String> = found.warnings().to_vec();

    if !sel.unknown().is_empty() {
        write_stderr_safe(&format!(
            "No selected Story tests: {}\n",
            sel.unknown().join(", ")
        ));
        return 2;
    }
    for u in sel.untested() {
        problems.push(u.clone());
    }
    for test in sel.selected() {
        if let Some(err) = test.error() {
            problems.push(format!("{}: {err}", test.path()));
        }
        if let Some(refusal) = test.short_refusal() {
            problems.push(format!(
                "{}: {}: {}",
                test.path(),
                refusal.section(),
                refusal.message()
            ));
        }
    }
    warnings.extend(lint_short_scenario_files(
        real_root,
        Some(cwd),
        words,
        true,
        true,
    ));

    let det = lint_repo_project(ProjectLintRequest {
        root: real_root,
        files: Some(found.visible()),
        prompt_paths: None,
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: Some(found.workspace()),
        trust_base_ref: None,
        enforce_base_trust: false,
        require_full_story_criteria: false,
    });
    problems.extend(det.errors().iter().cloned());
    warnings.extend(det.warnings().iter().cloned());

    let ok = problems.is_empty();
    let exit_code = if ok { 0 } else { 1 };
    let summary_line = format!(
        "Local lint: {} error{}, {} warning{}. (0 AI calls, 0 network calls)",
        problems.len(),
        if problems.len() == 1 { "" } else { "s" },
        warnings.len(),
        if warnings.len() == 1 { "" } else { "s" },
    );

    if json {
        let payload = serde_json::json!({
            "schema_version": "pdd.local-lint.v1",
            "ok": ok,
            "exit_code": exit_code,
            "local_only": true,
            "summary_line": summary_line,
            "problems": problems,
            "warnings": warnings,
        });
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else {
        for w in &warnings {
            write_stderr_safe(&format!("{w}\n"));
        }
        for p in &problems {
            write_stderr_safe(&format!("{p}\n"));
        }
        let _ = write_stdout_epipe_safe(&format!("{summary_line}\n"));
    }
    exit_code
}

pub(crate) fn collect_captured_simulated_resources(captured: &CapturedSource) -> Vec<String> {
    let mut resources = BTreeSet::new();
    for file in captured.sources() {
        let Ok(text) = std::str::from_utf8(file.bytes()) else {
            continue;
        };
        if file.path().ends_with(".prompt.md") {
            for blk in interface_blocks(text) {
                if let Ok(val) =
                    serde_json::from_str::<Value>(&text[blk.json_start()..blk.json_end()])
                {
                    for res in val
                        .get("resources")
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                    {
                        if let Some(name) = res.get("name").and_then(Value::as_str) {
                            if !name.is_empty() {
                                resources.insert(name.to_string());
                            }
                        }
                    }
                }
            }
        } else if file.path().ends_with(".json") {
            if let Ok(doc) = serde_json::from_str::<Value>(text) {
                let mut scan_sim = |val: Option<&Value>| {
                    if let Some(arr) = val.and_then(Value::as_array) {
                        for row in arr {
                            if let Some(op) = row.get("operation").and_then(Value::as_str) {
                                if let Some((r, _)) = op.split_once('.') {
                                    resources.insert(r.to_string());
                                }
                            }
                        }
                    } else if let Some(obj) = val.and_then(Value::as_object) {
                        for key in obj.keys() {
                            if let Some((r, _)) = key.split_once('.') {
                                resources.insert(r.to_string());
                            }
                        }
                    }
                };
                scan_sim(doc.get("simulation"));
                for step in doc
                    .get("steps")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    scan_sim(step.get("simulation_overrides"));
                    scan_sim(step.get("simulation_override"));
                }
            }
        }
    }
    resources.into_iter().collect()
}

pub(crate) fn verify_batch_owner(
    saved_login: Option<&str>,
    env: &BTreeMap<String, String>,
) -> Option<i32> {
    let saved = saved_login?;
    if saved.is_empty() || saved == "unknown" {
        return None;
    }
    if let Ok(identity) = crate::client::auth::authenticate(env) {
        if !identity.login().is_empty()
            && identity.login() != "unknown"
            && identity.login() != saved
        {
            write_stderr_safe(&format!(
                "These runs belong to {saved}. Run: gh auth switch -u {saved}\n"
            ));
            return Some(5);
        }
    }
    None
}

pub(crate) fn validate_check_mode_mix(opts: &CheckOptions, words: &[String]) -> Option<i32> {
    let mut modes: Vec<&str> = Vec::new();
    if opts.read.is_some() {
        modes.push("--read");
    }
    if opts.retry.is_some() {
        modes.push("--retry");
    }
    if opts.reconcile.is_some() {
        modes.push("--reconcile");
    }
    if opts.reconcile_stale {
        modes.push("--reconcile-stale");
    }
    if opts.files {
        modes.push("--files");
    }
    if opts.explain_bindings {
        modes.push("--explain-bindings");
    }
    if opts.lint_only {
        modes.push("--lint");
    }
    if modes.len() > 1 {
        write_stderr_safe("This mix of options does not work together. Run pdd test --help.\n");
        return Some(2);
    }
    if let Some(&mode) = modes.first() {
        let disallowed_other = opts.last_failed
            || opts.fresh
            || opts.cache_clear
            || opts.no_restart_replacement
            || opts.max_total_calls.is_some()
            || (opts.affected && mode != "--files")
            || (opts.journeys.is_some() && mode != "--files")
            || (opts.max_calls.is_some() && mode != "--lint")
            || (opts.app_map.is_some() && mode != "--files")
            || (opts.details && !matches!(mode, "--read" | "--retry"))
            || ((opts.timeout_secs.is_some() || opts.batch_timeout_secs.is_some())
                && !matches!(mode, "--read" | "--retry")
                && !(opts.timeout_secs.is_some()
                    && opts.batch_timeout_secs.is_none()
                    && mode == "--lint"))
            || ((opts.maintenance_timeout_secs.is_some() || opts.fail_fast)
                && (!matches!(mode, "--read" | "--retry" | "--lint")
                    || (mode == "--lint" && opts.local_only)))
            || (matches!(mode, "--retry" | "--reconcile" | "--reconcile-stale")
                && !words.is_empty())
            || (mode == "--read" && words.len() > 1);
        if disallowed_other {
            write_stderr_safe("This mix of options does not work together. Run pdd test --help.\n");
            return Some(2);
        }
    } else if opts.local_only
        && (opts.fresh || opts.maintenance_timeout_secs.is_some() || opts.fail_fast)
    {
        write_stderr_safe("This mix of options does not work together. Run pdd test --help.\n");
        return Some(2);
    }
    None
}

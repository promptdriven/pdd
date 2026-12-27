// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{find_local_project_root, RunCliOptions};
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::{code_jit::*, discovery::discover_project};
use pdd_runtime::code_jit::{
    builder::{build_trust, promote, verify_local_with_options},
    frequency::{advisory_for_workspace, consumer, status, Options},
    language::{detect_project_languages, verification_toolchain_fingerprint},
    patch_store::{accept_pending_patch, patch_dir, pending_review_id},
    process::{interpret_only, parse_binding, run_bounded_status, targets, ProcessAdapter},
    sandbox::{safe_git_command, trusted_git_bin},
};
use serde_json::{json, Value};
use std::{
    fs, io,
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};

const GIT_CHECK_TIMEOUT: Duration = Duration::from_secs(5);
const CONSUMER_BOOKKEEPING_TOTAL_BUDGET: Duration = Duration::from_secs(5);

pub(super) fn handles(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> bool {
    match plan.command_id.as_str() {
        "jit.status" => !plan.operands.is_empty(),
        "jit.apply" => true,
        "jit.compile" => {
            (opts.env.contains_key("PDD_JIT_RUN_ID")
                || !opts.env.contains_key("PDD_JIT_BRIDGE_PATH"))
                && !["--operation", "--force", "--provider"]
                    .iter()
                    .any(|k| plan.options.contains_key(*k))
        }
        _ => false,
    }
}

/// Check whether every scoped unit file is tracked and clean against `HEAD` using trusted
/// system `git`, cleared environment, disabled hooks/fsmonitor, and bounded wall-clock
/// deadlines (P0-3, P1-10).
/// Caller MUST verify `ws.is_approved()?` before invoking any repository subprocess.
fn committed(root: &Path, pin: &Snapshot) -> bool {
    let Ok(git) = trusted_git_bin(Some(root)) else {
        return false;
    };
    let unit = pin.unit();
    let paths: Vec<&str> = unit
        .has_owner()
        .then_some(unit.owner())
        .into_iter()
        .chain(
            unit.owned()
                .iter()
                .chain(unit.contracts())
                .chain(unit.inputs())
                .map(String::as_str),
        )
        .collect();
    if paths.is_empty() {
        return false;
    }
    let Ok(scratch) = tempfile::Builder::new().prefix("pdd-git-").tempdir() else {
        return false;
    };
    let mut ls_cmd = safe_git_command(&git, root, Some(scratch.path()));
    ls_cmd
        .args(["ls-files", "--error-unmatch", "--"])
        .args(&paths);
    if !run_bounded_status(&mut ls_cmd, GIT_CHECK_TIMEOUT).is_ok_and(|s| s.success()) {
        return false;
    }
    let mut diff_cmd = safe_git_command(&git, root, Some(scratch.path()));
    diff_cmd
        .args(["diff", "--quiet", "HEAD", "--"])
        .args(&paths);
    run_bounded_status(&mut diff_cmd, GIT_CHECK_TIMEOUT).is_ok_and(|s| s.success())
}

fn open_workspace_for_root(root: &Path) -> io::Result<(serde_json::Map<String, Value>, Workspace)> {
    let target_map = targets(root)?;
    let bindings = target_map
        .iter()
        .filter(|(_, v)| !interpret_only(v))
        .map(|(name, v)| Ok((name.clone(), parse_binding(v)?)))
        .collect::<io::Result<_>>()?;
    let ws = Workspace::open(root, bindings)?;
    Ok((target_map, ws))
}

fn execute(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> io::Result<Vec<Value>> {
    let root = find_local_project_root(opts.cwd).ok_or_else(|| io::Error::other("no project"))?;
    let found =
        discover_project(&root, true).map_err(|e| io::Error::other(e.message().to_owned()))?;
    let config = if root.join("pdd.json").exists() {
        serde_json::from_slice::<Value>(&fs::read(root.join("pdd.json"))?)?
    } else {
        Value::Null
    };
    let jit = &config["jit"];
    let text = |key: &str| {
        plan.options
            .get(key)
            .and_then(OptionValue::as_str)
            .map(String::from)
    };
    let run_id = opts.env.get("PDD_JIT_RUN_ID").cloned();
    let mut options = Options {
        explicit: run_id.is_none(),
        packages_approved: run_id.is_none()
            && opts
                .env
                .get("PDD_JIT_APPROVE_PACKAGES")
                .is_some_and(|v| v == "1"),
        run_id,
        consumer: consumer(
            opts.env,
            opts.stdin_is_tty || opts.env.contains_key("PDD_JIT_INTERACTIVE"),
        ),
        disabled: jit["auto_generate"] == false,
        cap: jit["spend_cap"].as_u64(),
        model: text("--model"),
        effort: text("--effort"),
        fresh: plan.options.contains_key("--fresh"),
        ..Default::default()
    };
    let adapter = ProcessAdapter {
        builder: opts.env.get("PDD_JIT_BUILDER").map(Into::into),
        pdd: std::env::current_exe()?,
        repo_root: Some(root.clone()),
        timeout: None,
    };

    // P0-5: Capture and approve the initial workspace command/configuration fingerprint ONCE
    // before iterating selected owners. If `pdd.json` or bindings drift mid-invocation during
    // a multi-prompt compile, abort cleanly instead of silently approving new commands.
    let (_, initial_ws) = open_workspace_for_root(&root)?;
    let initial_commands = initial_ws.commands_fingerprint().to_owned();
    if plan.command_id != "jit.apply" && plan.options.contains_key("--trust-workspace") {
        initial_ws.approve()?;
    }

    let mut results = vec![];
    let mut deferred_reason: Option<String> = None;
    let is_consumer_bookkeeping = opts.env.contains_key("PDD_JIT_CONSUMER_BOOKKEEPING");
    let bg_owners_filter: Option<std::collections::BTreeSet<String>> = opts
        .env
        .get("PDD_JIT_BG_OWNERS")
        .and_then(|raw| serde_json::from_str::<Vec<String>>(raw).ok())
        .map(|list| list.into_iter().collect());
    let mut selected_owners: Vec<String> = found
        .visible()
        .iter()
        .filter(|p| {
            p.ends_with(".prompt.md")
                && if let Some(ref bg) = bg_owners_filter {
                    bg.contains(*p)
                } else {
                    plan.operands.is_empty() || plan.operands.contains(p)
                }
        })
        .cloned()
        .collect();
    // P1-2: Fairly rotate background batch order by run_id so every executed prompt gets equal
    // build priority across repeated invocations while still recording qualifying run IDs for ALL.
    if bg_owners_filter.is_some() && selected_owners.len() > 1 {
        if let Some(ref rid) = options.run_id {
            let offset = rid.bytes().fold(0usize, |acc, b| {
                acc.wrapping_mul(31).wrapping_add(b as usize)
            }) % selected_owners.len();
            selected_owners.rotate_left(offset);
        }
    }
    let mut bg_generation_performed = false;
    for owner in &selected_owners {
        // P1-11: If an earlier owner in this multi-prompt compile created a pending review
        // (or wrote a brand-new `pdd.json`), defer remaining owners cleanly so the earlier
        // review stays 100% valid and immediately applicable instead of invalidating itself.
        if plan.command_id == "jit.compile" {
            if let Some(reason) = deferred_reason.as_deref() {
                results.push(json!({
                    "owner": owner,
                    "result": {
                        "action": "defer",
                        "written": [],
                        "saved": [],
                        "patch": null,
                        "reason": reason,
                    }
                }));
                continue;
            }
        }
        let (target_map, ws) = open_workspace_for_root(&root)?;
        if ws.commands_fingerprint() != initial_commands {
            return Err(io::Error::other(
                "workspace configuration changed during invocation; re-approve required",
            ));
        }
        let target = target_map.get(owner).unwrap_or(&Value::Null);
        let unbound = target.is_null();
        if plan.command_id == "jit.apply" {
            let review_id = text("--review-id")
                .filter(|s| !s.is_empty())
                .ok_or_else(|| io::Error::other("missing --review-id"))?;
            results.push(serde_json::to_value(accept_pending_patch(
                &ws, owner, &review_id,
            )?)?);
            continue;
        }
        let mut inputs: Vec<String> = target["inputs"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|p| p.as_str().map(String::from))
            .collect();
        inputs.extend(ws.recorded_inputs(owner)?);
        // P1-9: Bind real compiler/interpreter & verification engine identity into Unit.toolchain.
        let langs = detect_project_languages(&root, Some(owner), &[])?;
        let toolchain_fp =
            verification_toolchain_fingerprint(&root, &langs, None, Some(&adapter.pdd));
        let unit = Unit::discover(&found, owner, inputs, toolchain_fp);
        let pin = unit
            .capture(&root)
            .map_err(|d| io::Error::other(d.reason))?;
        let trust = build_trust(&ws, owner, &pin)?;
        let valid_receipt = (trust.route == Route::Local)
            .then_some(trust.receipt.as_ref())
            .flatten();
        let decision = classify_code_unit_freshness(
            trust.receipt.as_ref().map(Receipt::baseline),
            Ok(&pin),
            valid_receipt,
            Policy {
                new_prompt: unbound,
                ..Default::default()
            },
        );
        options.excluded = interpret_only(target)
            || target["unowned"] == true
            || fs::read_to_string(root.join(owner))?.lines().any(|line| {
                matches!(
                    line.trim(),
                    "interpret-only" | "jit: interpret-only" | "<!-- interpret-only -->"
                )
            });
        if plan.command_id == "jit.status" {
            let dir = patch_dir(&ws, owner)?;
            let rev_id = pending_review_id(&ws, owner)?;
            results.push(json!({"owner":owner,"decision":decision,"frequency":status(&ws,&pin)?,"patch":dir.join("candidate.json").exists().then(||dir.join("verified.diff")),"review_id":rev_id}));
            continue;
        }
        options.compile_hints = advisory_for_workspace(&ws, opts.env, &pin);
        let mut iter_options = options.clone();
        // P1-2: In batched background mode (`PDD_JIT_BG_OWNERS`), record qualifying runs for EVERY
        // executed prompt (zero starvation) while capping AI generation to 1 per wakeup.
        if !iter_options.explicit && bg_generation_performed {
            iter_options.disabled = true;
        }
        // P1-12: Validated workspace-scoped warm hit returns immediately without redundant
        // language discovery, workspace re-hashing, or flight lock contention.
        let info = if !iter_options.excluded
            && !iter_options.fresh
            && decision.state == State::Ready
            && valid_receipt.is_some()
        {
            pdd_runtime::code_jit::patch_store::ResultInfo::reuse()
        } else if !is_consumer_bookkeeping
            && !iter_options.excluded
            && !unbound
            && !pin.unit().owned().is_empty()
            && valid_receipt.is_none()
            && !decision.reverse
            && !matches!(decision.state, State::Conflict)
            && (trust.receipt.is_none() || trust.receipt.as_ref().is_some_and(|r| r.matches(&pin)))
            && ws.is_approved()?
            && watchable(&ws, owner)?
            && committed(&root, &pin)
        {
            // P1-1 & P1-4: Route first-time committed teammate verification and matching
            // unit-scoped/stale-context receipt migration to `verify_local_with_options`,
            // propagating explicit `packages_approved` while keeping `start` restricted.
            verify_local_with_options(
                &ws,
                &pin,
                &adapter,
                iter_options.explicit,
                iter_options.packages_approved,
            )?
        } else {
            if !unbound && pin.unit().owned().is_empty() {
                iter_options.excluded = true;
            }
            promote(&ws, &pin, &iter_options, &adapter)?
        };
        if !iter_options.explicit && matches!(info.action, "publish" | "review") {
            bg_generation_performed = true;
        }
        if plan.command_id == "jit.compile" && iter_options.explicit {
            if info.action == "review" {
                deferred_reason = Some(format!(
                    "pending review created for {owner}; apply it before compiling remaining prompts"
                ));
            } else if info.action == "publish" && info.written.iter().any(|p| p == "pdd.json") {
                deferred_reason = Some(format!(
                    "pdd.json created by {owner}; inspect generated commands and re-run with --trust-workspace for remaining prompts"
                ));
            }
        }
        results.push(json!({"owner":owner,"result":info}));
    }
    if results.is_empty() {
        return Err(io::Error::other("no matching prompt"));
    }
    Ok(results)
}

fn watchable(ws: &Workspace, owner: &str) -> io::Result<bool> {
    Ok(ws.history(owner)?.is_none() && !patch_dir(ws, owner)?.join("candidate.json").exists())
}

pub(super) fn dispatch(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    match execute(plan, opts) {
        Ok(rows) => {
            println!("{}", Value::Array(rows));
            0
        }
        Err(error) => {
            eprintln!("Code Space JIT failed: {error}");
            1
        }
    }
}

pub(super) fn capture_last_batch_id(opts: &RunCliOptions<'_>) -> Option<String> {
    let root = find_local_project_root(opts.cwd)?;
    let state =
        pdd_runtime::client::auth::resolve_runtime_state_dir(opts.env, Some(&root), false, true)
            .ok()?;
    pdd_runtime::compiled_test::target_both::read_last_batch_id(&state, &root)
}

/// Resolve the exact set of prompts that actually executed and passed, paired with the
/// qualifying run identity (P1-1):
/// - For `pdd test` (`runtime-check`): reads ONLY the newly created batch `summary.json`
///   (`cur_batch != prev_batch`) and extracts prompts strictly from `rows` whose `state == "passed"`,
///   so filtered runs (`--lf`, `--affected`, `--journeys`) NEVER credit unexecuted prompts.
/// - For direct runs (`runtime-try`): extracts ONLY the explicitly targeted prompt/Story
///   (`--prompt`, explicit operands, or configured `pdd.json` `"entry"`).
fn resolve_executed_owners_and_run_id(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    root: &Path,
    prev_batch: Option<&str>,
) -> Option<(Vec<String>, String)> {
    let found = discover_project(root, true).ok()?;
    let mut owners = std::collections::BTreeSet::new();

    if plan.local == "runtime-check" {
        let state =
            pdd_runtime::client::auth::resolve_runtime_state_dir(opts.env, Some(root), false, true)
                .ok()?;
        let cur_batch = pdd_runtime::compiled_test::target_both::read_last_batch_id(&state, root)?;
        if Some(cur_batch.as_str()) == prev_batch {
            return None;
        }
        if !cur_batch
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_'))
        {
            return None;
        }
        let summary_path = state.join("batches").join(&cur_batch).join("summary.json");
        let summary: Value = serde_json::from_slice(&fs::read(summary_path).ok()?).ok()?;
        let passed_tests: std::collections::BTreeSet<&str> = summary
            .get("rows")
            .and_then(Value::as_array)?
            .iter()
            .filter(|r| r.get("state").and_then(Value::as_str) == Some("passed"))
            .filter_map(|r| r.get("test").and_then(Value::as_str))
            .collect();
        for case in found.tests() {
            if passed_tests.contains(case.path()) {
                owners.extend(pdd_core::verification_records::scenario_prompts(case));
            }
        }
        if owners.is_empty() {
            return None;
        }
        return Some((owners.into_iter().collect(), format!("batch-{cur_batch}")));
    }

    if let Some(prompt_opt) = plan.options.get("--prompt").and_then(OptionValue::as_str) {
        if prompt_opt.ends_with(".prompt.md") {
            owners.insert(prompt_opt.to_owned());
        }
    }
    for operand in &plan.operands {
        if operand.ends_with(".prompt.md") {
            owners.insert(operand.clone());
        }
    }
    if owners.is_empty() && !plan.operands.is_empty() && plan.operands.iter().all(|o| o != ".") {
        let selection = pdd_core::discovery::select_tests(&found, &plan.operands);
        for case in selection.selected() {
            owners.extend(pdd_core::verification_records::scenario_prompts(case));
        }
    }
    if owners.is_empty() {
        if let Ok(raw) = fs::read(root.join("pdd.json")) {
            if let Ok(cfg) = serde_json::from_slice::<Value>(&raw) {
                if let Some(entry) = cfg.get("entry").and_then(Value::as_str) {
                    if entry.ends_with(".prompt.md") {
                        owners.insert(entry.to_owned());
                    }
                }
            }
        }
    }
    if owners.is_empty() {
        return None;
    }
    Some((
        owners.into_iter().collect(),
        pdd_runtime::code_jit::frequency::run_id(),
    ))
}

pub(super) fn background(plan: &ParsedPlan, opts: &RunCliOptions<'_>, prev_batch: Option<&str>) {
    if opts.env.contains_key("PDD_JIT_VERIFY")
        || plan.options.keys().any(|k| {
            matches!(
                k.as_str(),
                "--no-jit"
                    | "--interpreter-only"
                    | "--offline"
                    | "--target"
                    | "--read"
                    | "--retry"
                    | "--retry-unresolved"
                    | "--files"
                    | "--step"
                    | "--blind-build"
                    | "--jit"
                    | "--reconcile"
                    | "--reconcile-stale"
                    | "--explain-bindings"
                    | "--screen"
                    | "--drawing"
                    | "--look"
                    | "--full-page"
                    | "--stop"
                    | "--save-last"
                    | "--live-local"
                    | "--request"
            )
        })
    {
        return;
    }
    let Some(bin) = opts.current_bin else { return };
    let Some(root) = find_local_project_root(opts.cwd) else {
        return;
    };
    let Some((owners, run_id)) = resolve_executed_owners_and_run_id(plan, opts, &root, prev_batch)
    else {
        return;
    };
    let Ok(owners_json) = serde_json::to_string(&owners) else {
        return;
    };
    let model = plan.options.get("--model").and_then(OptionValue::as_str);
    let effort = plan.options.get("--effort").and_then(OptionValue::as_str);
    let is_consumer = consumer(opts.env, opts.stdin_is_tty);
    // P1-2 & P1-8: Launch ONE single batched background `jit compile` process carrying the exact
    // executed owners (`PDD_JIT_BG_OWNERS`) and run identity (`PDD_JIT_RUN_ID`). Zero process
    // storms, zero starvation of later prompts, and a single 5s total budget in consumer mode.
    let mut cmd = Command::new(bin);
    cmd.current_dir(&root).args(["jit", "compile"]);
    if let Some(m) = model {
        cmd.args(["--model", m]);
    }
    if let Some(e) = effort {
        cmd.args(["--effort", e]);
    }
    cmd.env("PDD_JIT_RUN_ID", run_id)
        .env("PDD_JIT_BG_OWNERS", owners_json)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if opts.stdin_is_tty {
        cmd.env("PDD_JIT_INTERACTIVE", "1");
    }
    if is_consumer {
        cmd.env("PDD_JIT_CONSUMER_BOOKKEEPING", "1");
        let _ = run_bounded_status(&mut cmd, CONSUMER_BOOKKEEPING_TOTAL_BUDGET);
    } else {
        let _ = cmd.spawn();
    }
}

// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{find_local_project_root, RunCliOptions};
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::{code_jit::*, discovery::discover_project};
use pdd_runtime::code_jit::{
    builder::{build_trust, promote, verify_local_with_mode},
    frequency::{advisory, consumer, status, Options},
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
    time::{Duration, Instant},
};

const GIT_CHECK_TIMEOUT: Duration = Duration::from_secs(5);
const CONSUMER_BOOKKEEPING_TOTAL_BUDGET: Duration = Duration::from_secs(5);
const MAX_BACKGROUND_SPAWNS: usize = 4;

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
    for owner in found.visible().iter().filter(|p| {
        p.ends_with(".prompt.md") && (plan.operands.is_empty() || plan.operands.contains(p))
    }) {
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
        options.compile_hints = advisory(&root, opts.env, &pin);
        // P1-12: Validated workspace-scoped warm hit returns immediately without redundant
        // language discovery, workspace re-hashing, or flight lock contention.
        let info = if !options.excluded
            && !options.fresh
            && decision.state == State::Ready
            && valid_receipt.is_some()
        {
            pdd_runtime::code_jit::patch_store::ResultInfo::reuse()
        } else if !is_consumer_bookkeeping
            && !options.excluded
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
            // P1-1 & P1-4: Route ONLY first-time committed teammate verification and
            // matching unit-scoped/stale-context receipt migration to `verify_local_with_mode`;
            // committed code-only edits (`decision.reverse`) and committed prompt edits
            // (`!r.matches(&pin)`) flow cleanly to `promote()`.
            verify_local_with_mode(&ws, &pin, &adapter, options.explicit)?
        } else {
            if !unbound && pin.unit().owned().is_empty() {
                options.excluded = true;
            }
            promote(&ws, &pin, &options, &adapter)?
        };
        if plan.command_id == "jit.compile" {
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

pub(super) fn background(plan: &ParsedPlan, opts: &RunCliOptions<'_>) {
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
                    | "--files"
                    | "--step"
                    | "--blind-build"
                    | "--jit"
            )
        })
    {
        return;
    }
    let Some(bin) = opts.current_bin else { return };
    let Some(root) = find_local_project_root(opts.cwd) else {
        return;
    };
    let mut owners = std::collections::BTreeSet::new();
    for operand in &plan.operands {
        if operand.ends_with(".prompt.md") {
            owners.insert(operand.clone());
        }
    }
    if owners.is_empty() {
        if let Ok(found) = discover_project(&root, true) {
            let selection = pdd_core::discovery::select_tests(&found, &plan.operands);
            for case in selection.selected() {
                owners.extend(pdd_core::verification_records::scenario_prompts(case));
            }
        }
    }
    let model = plan.options.get("--model").and_then(OptionValue::as_str);
    let effort = plan.options.get("--effort").and_then(OptionValue::as_str);
    let is_consumer = consumer(opts.env, opts.stdin_is_tty);
    // P1-8: Enforce a SINGLE shared foreground budget across ALL owners in consumer mode
    // (never `N * timeout`), keep heavy local Story verification out of synchronous bookkeeping,
    // and bound detached background spawns for interactive invocations.
    let fg_deadline = Instant::now() + CONSUMER_BOOKKEEPING_TOTAL_BUDGET;
    let mut spawned = 0usize;
    for owner in owners {
        if is_consumer {
            if Instant::now() >= fg_deadline {
                break;
            }
        } else if spawned >= MAX_BACKGROUND_SPAWNS {
            break;
        }
        let mut cmd = Command::new(bin);
        cmd.current_dir(&root).args(["jit", "compile", &owner]);
        if let Some(m) = model {
            cmd.args(["--model", m]);
        }
        if let Some(e) = effort {
            cmd.args(["--effort", e]);
        }
        cmd.env("PDD_JIT_RUN_ID", pdd_runtime::code_jit::frequency::run_id())
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        if opts.stdin_is_tty {
            cmd.env("PDD_JIT_INTERACTIVE", "1");
        }
        if is_consumer {
            cmd.env("PDD_JIT_CONSUMER_BOOKKEEPING", "1");
            let remaining = fg_deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                break;
            }
            let _ = run_bounded_status(&mut cmd, remaining);
        } else {
            let _ = cmd.spawn();
            spawned += 1;
        }
    }
}

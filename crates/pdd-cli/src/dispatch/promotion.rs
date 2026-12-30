// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{find_local_project_root, RunCliOptions};
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::{
    code_jit::*,
    discovery::{discover_project, DiscoveredProject},
    prompt_meta::extract_relative_markdown_links,
};
use pdd_runtime::{
    bridge::JitShellContext,
    code_jit::{
        builder::{
            build_trust, effective_revision, observe_shell_command, promote,
            verify_local_with_options,
        },
        frequency::{advisory_for_workspace, consumer, status, Options},
        language::{detect_project_languages, verification_toolchain_fingerprint},
        patch_store::{accept_pending_patch, patch_dir, pending_review_id},
        process::{interpret_only, parse_binding, run_bounded_status, targets, ProcessAdapter},
        sandbox::{safe_git_command, trusted_git_bin},
    },
};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

const GIT_CHECK_TIMEOUT: Duration = Duration::from_secs(5);
const CONSUMER_BOOKKEEPING_TOTAL_BUDGET: Duration = Duration::from_secs(5);
const MAX_SHELL_OBSERVE_BYTES: u64 = 1024 * 1024;
pub const JIT_SHELL_OBSERVE_ARG: &str = "__pdd-jit-shell-observe";

pub(super) fn handles(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> bool {
    match plan.command_id.as_str() {
        "jit.status" => !plan.operands.is_empty(),
        "jit.apply" => true,
        "jit.compile" => {
            (opts.env.contains_key("PDD_JIT_RUN_ID")
                || !opts.env.contains_key("PDD_JIT_BRIDGE_PATH"))
                && !["--operation", "--force", "--provider", "--strict-compiler"]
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

fn build_owner_pin(
    root: &Path,
    found: &DiscoveredProject,
    ws: &Workspace,
    target: &Value,
    owner: &str,
    pdd_bin: Option<&Path>,
) -> io::Result<Snapshot> {
    let mut inputs: Vec<String> = target["inputs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|p| p.as_str().map(String::from))
        .collect();
    inputs.extend(ws.recorded_inputs(owner)?);
    // P1-9: Bind real compiler/interpreter & verification engine identity into Unit.toolchain.
    let langs = detect_project_languages(root, Some(owner), &[])?;
    let toolchain_fp = verification_toolchain_fingerprint(root, &langs, None, pdd_bin);
    let unit = Unit::discover(found, owner, inputs, toolchain_fp);
    unit.capture(root).map_err(|d| io::Error::other(d.reason))
}

fn parse_bg_owners_env(raw: &str) -> Option<BTreeMap<String, Option<String>>> {
    if let Ok(pinned) = serde_json::from_str::<BTreeMap<String, String>>(raw) {
        return Some(pinned.into_iter().map(|(k, v)| (k, Some(v))).collect());
    }
    serde_json::from_str::<Vec<String>>(raw)
        .ok()
        .map(|list| list.into_iter().map(|k| (k, None)).collect())
}

/// Validate a warm Ready local receipt without spawning `git ls-files` or reading unrelated
/// workspace source files (P1-6). Succeeds ONLY when the stored receipt is workspace-scoped,
/// approved, passes `ContextFastManifest` validation across the entire workspace (proving zero
/// files were added, deleted, or modified), matches the active toolchain & verifier version,
/// and `base_pin.current(root)` confirms every unit file is intact on disk.
fn try_warm_ready_reuse(
    root: &Path,
    ws: &Workspace,
    target: &Value,
    owner: &str,
    pdd_bin: Option<&Path>,
) -> io::Result<bool> {
    if target.is_null() || interpret_only(target) || target["unowned"] == true {
        return Ok(false);
    }
    let Some(base_pin) = ws.recorded_baseline(owner)? else {
        return Ok(false);
    };
    if !base_pin.unit().has_owner()
        || base_pin.unit().owner() != owner
        || base_pin.unit().verifier() != env!("CARGO_PKG_VERSION")
    {
        return Ok(false);
    }
    let excluded_by_prompt = fs::read_to_string(root.join(owner))
        .map(|text| {
            text.lines().any(|line| {
                matches!(
                    line.trim(),
                    "interpret-only" | "jit: interpret-only" | "<!-- interpret-only -->"
                )
            })
        })
        .unwrap_or(true);
    if excluded_by_prompt {
        return Ok(false);
    }
    let langs = detect_project_languages(root, Some(owner), &[])?;
    let toolchain_fp = verification_toolchain_fingerprint(root, &langs, None, pdd_bin);
    if base_pin.unit().toolchain() != toolchain_fp {
        return Ok(false);
    }
    if !base_pin.current(root) {
        return Ok(false);
    }
    let trust = build_trust(ws, owner, &base_pin)?;
    let valid_receipt = (trust.route == Route::Local)
        .then_some(trust.receipt.as_ref())
        .flatten();
    if valid_receipt.is_none() {
        return Ok(false);
    }
    let decision = classify_code_unit_freshness(
        trust.receipt.as_ref().map(Receipt::baseline),
        Ok(&base_pin),
        valid_receipt,
        Policy {
            new_prompt: false,
            ..Default::default()
        },
    );
    Ok(decision.state == State::Ready)
}

fn execute(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> io::Result<Vec<Value>> {
    let root = find_local_project_root(opts.cwd).ok_or_else(|| io::Error::other("no project"))?;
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
    let options = Options {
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
    let (initial_targets, initial_ws) = open_workspace_for_root(&root)?;
    let initial_commands = initial_ws.commands_fingerprint().to_owned();
    if plan.command_id != "jit.apply" && plan.options.contains_key("--trust-workspace") {
        initial_ws.approve()?;
    }

    let bg_owners_filter: Option<BTreeMap<String, Option<String>>> = opts
        .env
        .get("PDD_JIT_BG_OWNERS")
        .and_then(|raw| parse_bg_owners_env(raw));

    // P1-6: Warm Ready fast path for explicit prompt targets — validates the stored workspace-
    // scoped receipt via `ContextFastManifest` (O(stat)) BEFORE running `discover_project`
    // (`git ls-files` + reading source headers) or `advisory_for_workspace` (full content hash),
    // meeting the < 5 ms warm CLI reuse budget even on large multi-file repositories.
    if plan.command_id == "jit.compile" && !options.fresh {
        let fast_candidates: Vec<String> = if let Some(ref bg) = bg_owners_filter {
            bg.keys()
                .filter(|p| p.ends_with(".prompt.md"))
                .cloned()
                .collect()
        } else if !plan.operands.is_empty()
            && plan.operands.iter().all(|p| p.ends_with(".prompt.md"))
        {
            plan.operands.clone()
        } else {
            vec![]
        };
        if !fast_candidates.is_empty() {
            let mut fast_results = Vec::with_capacity(fast_candidates.len());
            let mut all_ready = true;
            for owner in &fast_candidates {
                let target = initial_targets.get(owner).unwrap_or(&Value::Null);
                if try_warm_ready_reuse(&root, &initial_ws, target, owner, Some(&adapter.pdd))? {
                    fast_results.push(json!({
                        "owner": owner,
                        "result": pdd_runtime::code_jit::patch_store::ResultInfo::reuse(),
                    }));
                } else {
                    all_ready = false;
                    break;
                }
            }
            if all_ready {
                return Ok(fast_results);
            }
        }
    }

    let found =
        discover_project(&root, true).map_err(|e| io::Error::other(e.message().to_owned()))?;
    let mut results = vec![];
    let mut deferred_reason: Option<String> = None;
    let is_consumer_bookkeeping = opts.env.contains_key("PDD_JIT_CONSUMER_BOOKKEEPING");
    let mut selected_owners: Vec<String> = found
        .visible()
        .iter()
        .filter(|p| {
            p.ends_with(".prompt.md")
                && if let Some(ref bg) = bg_owners_filter {
                    bg.contains_key(*p)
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
    // P1-10: In batched background mode, record ALL qualifying observations against the
    // original untouched workspace FIRST (with generation disabled), BEFORE running at most ONE
    // generation/publication attempt in Phase 2 so publishing for owner #1 can NEVER invalidate
    // observations for owners #2..N!
    if plan.command_id == "jit.compile" && !options.explicit && bg_owners_filter.is_some() {
        for owner in &selected_owners {
            let expected_bg_rev = bg_owners_filter
                .as_ref()
                .and_then(|m| m.get(owner))
                .and_then(Option::as_deref);
            let _ = (|| -> io::Result<()> {
                let target = initial_targets.get(owner).unwrap_or(&Value::Null);
                let unbound = target.is_null();
                let pin = build_owner_pin(
                    &root,
                    &found,
                    &initial_ws,
                    target,
                    owner,
                    Some(&adapter.pdd),
                )?;
                let mut obs_opts = options.clone();
                obs_opts.disabled = true;
                obs_opts.expected_revision = expected_bg_rev.map(str::to_owned);
                obs_opts.excluded = interpret_only(target)
                    || target["unowned"] == true
                    || (!unbound && pin.unit().owned().is_empty())
                    || fs::read_to_string(root.join(owner))?.lines().any(|line| {
                        matches!(
                            line.trim(),
                            "interpret-only" | "jit: interpret-only" | "<!-- interpret-only -->"
                        )
                    });
                if !obs_opts.excluded {
                    let _ = promote(&initial_ws, &pin, &obs_opts, &adapter);
                }
                Ok(())
            })();
        }
    }
    let mut bg_generation_attempted = false;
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
            if bg_owners_filter.is_some() {
                results.push(json!({
                    "owner": owner,
                    "result": {
                        "action": "skip",
                        "written": [],
                        "saved": [],
                        "patch": null,
                        "reason": "workspace configuration updated by earlier background publication",
                    }
                }));
                continue;
            }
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
        let expected_bg_rev = bg_owners_filter
            .as_ref()
            .and_then(|m| m.get(owner))
            .and_then(Option::as_deref);
        let mut owner_attempted_gen = false;
        let step = (|| -> io::Result<(Value, Option<String>)> {
            let pin = build_owner_pin(&root, &found, &ws, target, owner, Some(&adapter.pdd))?;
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
            let mut iter_options = options.clone();
            iter_options.expected_revision = expected_bg_rev.map(str::to_owned);
            iter_options.excluded = interpret_only(target)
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
                return Ok((
                    json!({
                        "owner": owner,
                        "decision": decision,
                        "frequency": status(&ws, &pin)?,
                        "patch": dir.join("candidate.json").exists().then(|| dir.join("verified.diff")),
                        "review_id": rev_id,
                    }),
                    None,
                ));
            }
            // P1-2 & P1-9: Cap background AI generation attempts to 1 per wakeup (including
            // attempts that subsequently fail verification).
            if !iter_options.explicit && bg_generation_attempted {
                iter_options.disabled = true;
            }
            // P1-6 & P1-12: Validated workspace-scoped warm hit returns immediately BEFORE any
            // `advisory_for_workspace` / `effective_revision` workspace content scan, preserving
            // the < 5 ms warm CLI reuse budget.
            if !iter_options.excluded
                && !iter_options.fresh
                && decision.state == State::Ready
                && valid_receipt.is_some()
            {
                return Ok((
                    json!({
                        "owner": owner,
                        "result": pdd_runtime::code_jit::patch_store::ResultInfo::reuse(),
                    }),
                    None,
                ));
            }
            // P1-1: For revision-pinned background observations, verify the prompt/workspace
            // effective revision still matches the revision that actually executed before crediting.
            if let Some(expected_rev) = expected_bg_rev {
                let current_rev = effective_revision(&ws, &pin)?;
                if current_rev != expected_rev {
                    return Ok((
                        json!({
                            "owner": owner,
                            "result": {
                                "action": "skip",
                                "written": [],
                                "saved": [],
                                "patch": null,
                                "reason": "revision changed since execution",
                            }
                        }),
                        None,
                    ));
                }
            }
            let info = if !is_consumer_bookkeeping
                && !iter_options.fresh
                && !iter_options.excluded
                && !unbound
                && !pin.unit().owned().is_empty()
                && valid_receipt.is_none()
                && !decision.reverse
                && !matches!(decision.state, State::Conflict)
                && (trust.receipt.is_none()
                    || trust.receipt.as_ref().is_some_and(|r| r.matches(&pin)))
                && ws.is_approved()?
                && watchable(&ws, owner)?
                && committed(&root, &pin)
            {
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
                iter_options.compile_hints = advisory_for_workspace(&ws, opts.env, &pin);
                let res = promote(&ws, &pin, &iter_options, &adapter);
                if !iter_options.explicit && !iter_options.disabled {
                    match &res {
                        Ok(info) if matches!(info.action, "publish" | "review") => {
                            owner_attempted_gen = true;
                        }
                        Err(_) => {
                            owner_attempted_gen = true;
                        }
                        _ => {}
                    }
                }
                res?
            };
            let next_defer = if plan.command_id == "jit.compile" && iter_options.explicit {
                if info.action == "review" {
                    Some(format!(
                        "pending review created for {owner}; apply it before compiling remaining prompts"
                    ))
                } else if info.action == "publish" && info.written.iter().any(|p| p == "pdd.json") {
                    Some(format!(
                        "pdd.json created by {owner}; inspect generated commands and re-run with --trust-workspace for remaining prompts"
                    ))
                } else {
                    None
                }
            } else {
                None
            };
            Ok((json!({"owner": owner, "result": info}), next_defer))
        })();
        if owner_attempted_gen {
            bg_generation_attempted = true;
        }
        match step {
            Ok((row, next_defer)) => {
                if next_defer.is_some() {
                    deferred_reason = next_defer;
                }
                results.push(row);
            }
            Err(err) if bg_owners_filter.is_some() => {
                results.push(json!({
                    "owner": owner,
                    "result": {
                        "action": "error",
                        "written": [],
                        "saved": [],
                        "patch": null,
                        "error": err.to_string(),
                    }
                }));
            }
            Err(err) => return Err(err),
        }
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

pub(super) struct PreRunSnapshot {
    prev_batch: Option<String>,
    revisions: BTreeMap<String, String>,
}

fn background_disabled(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> bool {
    opts.env.contains_key("PDD_JIT_VERIFY")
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
                    | "--mock"
                    | "--command-manifest"
                    | "--allow-live-writes"
                    | "--unsafe-no-sandbox"
                    | "--dangerously-skip-permissions"
                    | "--real"
                    | "--sandbox"
                    | "--agent-sandbox"
                    | "--host-mode"
                    | "--surfaces"
                    | "--request"
            )
        })
}

/// Resolve the primary executed prompt for a direct run (`pdd [options] <TARGET> [args...]`)
/// without ever treating trailing program arguments (e.g. `prompts/input.prompt.md`) as executed
/// prompts (P1-8).
fn primary_direct_prompt(plan: &ParsedPlan, root: &Path) -> Option<String> {
    if let Some(prompt_opt) = plan.options.get("--prompt").and_then(OptionValue::as_str) {
        if prompt_opt.ends_with(".prompt.md") {
            return Some(prompt_opt.to_owned());
        }
    }
    if let Some(first) = plan.operands.first() {
        if first.ends_with(".prompt.md") {
            return Some(first.clone());
        }
        if first != "." {
            return None;
        }
    }
    let raw = fs::read(root.join("pdd.json")).ok()?;
    let cfg = serde_json::from_slice::<Value>(&raw).ok()?;
    let entry = cfg.get("entry").and_then(Value::as_str)?;
    entry.ends_with(".prompt.md").then(|| entry.to_owned())
}

fn expand_linked_prompt_closure(
    root: &Path,
    found: &DiscoveredProject,
    seeds: impl IntoIterator<Item = String>,
) -> Vec<String> {
    let visible: BTreeSet<&str> = found.visible().iter().map(String::as_str).collect();
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for seed in seeds {
        if seed.ends_with(".prompt.md")
            && visible.contains(seed.as_str())
            && visited.insert(seed.clone())
        {
            queue.push_back(seed);
        }
    }
    while let Some(prompt_rel) = queue.pop_front() {
        let Ok(text) = fs::read_to_string(root.join(&prompt_rel)) else {
            continue;
        };
        let parent = Path::new(&prompt_rel)
            .parent()
            .unwrap_or_else(|| Path::new(""));
        for link in extract_relative_markdown_links(&text, &prompt_rel) {
            if link.is_image() {
                continue;
            }
            let raw = link.raw_target().split('#').next().unwrap_or("").trim();
            if !raw.ends_with(".prompt.md") {
                continue;
            }
            let mut normalized = PathBuf::new();
            for comp in parent.join(raw).components() {
                match comp {
                    std::path::Component::Normal(seg) => normalized.push(seg),
                    std::path::Component::CurDir => {}
                    std::path::Component::ParentDir => {
                        if !normalized.pop() {
                            normalized.clear();
                            break;
                        }
                    }
                    std::path::Component::RootDir | std::path::Component::Prefix(_) => {
                        normalized.clear();
                        break;
                    }
                }
            }
            let rel = normalized.to_string_lossy().replace('\\', "/");
            if !rel.is_empty() && visible.contains(rel.as_str()) && visited.insert(rel.clone()) {
                queue.push_back(rel);
            }
        }
    }
    visited.into_iter().collect()
}

/// Snapshot pre-execution batch ID and non-Ready prompt effective revisions BEFORE running
/// `runtime-check` / `runtime-try` so edits during or after execution can NEVER be credited to
/// the wrong revision (P1-1), while warm already-Ready prompts skip `discover_project` and full
/// workspace hashing completely in O(stat) (P1-6, P1-14).
pub(super) fn capture_pre_run(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
) -> Option<PreRunSnapshot> {
    if background_disabled(plan, opts) {
        return None;
    }
    let root = find_local_project_root(opts.cwd)?;
    let (target_map, ws) = open_workspace_for_root(&root).ok()?;
    let pdd_bin = opts
        .current_bin
        .map(Path::to_path_buf)
        .or_else(|| std::env::current_exe().ok());

    if plan.local == "runtime-try" {
        if let Some(owner) = primary_direct_prompt(plan, &root) {
            let target = target_map.get(&owner).unwrap_or(&Value::Null);
            let is_direct_shell = plan.options.contains_key("--shell")
                || plan.options.contains_key("--cli")
                || (plan.operands.len() <= 1
                    && !plan.options.contains_key("--call")
                    && !plan.options.contains_key("--show-data"));
            if !is_direct_shell
                && try_warm_ready_reuse(&root, &ws, target, &owner, pdd_bin.as_deref())
                    .unwrap_or(false)
            {
                return Some(PreRunSnapshot {
                    prev_batch: None,
                    revisions: BTreeMap::new(),
                });
            }
            let mut revisions = BTreeMap::new();
            if let Ok(found) = discover_project(&root, true) {
                let owners = if is_direct_shell {
                    expand_linked_prompt_closure(&root, &found, [owner])
                } else {
                    vec![owner]
                };
                for cand in owners {
                    let cand_target = target_map.get(&cand).unwrap_or(&Value::Null);
                    if try_warm_ready_reuse(&root, &ws, cand_target, &cand, pdd_bin.as_deref())
                        .unwrap_or(false)
                    {
                        continue;
                    }
                    if let Ok(pin) =
                        build_owner_pin(&root, &found, &ws, cand_target, &cand, pdd_bin.as_deref())
                    {
                        if let Ok(rev) = effective_revision(&ws, &pin) {
                            revisions.insert(cand, rev);
                        }
                    }
                }
            }
            return Some(PreRunSnapshot {
                prev_batch: None,
                revisions,
            });
        }
    }

    let prev_batch = (plan.local == "runtime-check")
        .then(|| {
            let state = pdd_runtime::client::auth::resolve_runtime_state_dir(
                opts.env,
                Some(&root),
                false,
                true,
            )
            .ok()?;
            pdd_runtime::compiled_test::target_both::read_last_batch_id(&state, &root)
        })
        .flatten();
    let mut revisions = BTreeMap::new();
    if let Ok(found) = discover_project(&root, true) {
        let candidate_owners: Vec<String> = if plan.local == "runtime-try"
            && !plan.operands.is_empty()
            && plan.operands.first().is_some_and(|o| o != ".")
        {
            let first_only = vec![plan.operands[0].clone()];
            let selection = pdd_core::discovery::select_tests(&found, &first_only);
            let mut set = BTreeSet::new();
            for case in selection.selected() {
                set.extend(pdd_core::verification_records::scenario_prompts(case));
            }
            expand_linked_prompt_closure(&root, &found, set)
        } else {
            found
                .visible()
                .iter()
                .filter(|p| p.ends_with(".prompt.md"))
                .cloned()
                .collect()
        };
        for owner in candidate_owners {
            let target = target_map.get(&owner).unwrap_or(&Value::Null);
            if try_warm_ready_reuse(&root, &ws, target, &owner, pdd_bin.as_deref()).unwrap_or(false)
            {
                continue;
            }
            let Ok(pin) = build_owner_pin(&root, &found, &ws, target, &owner, pdd_bin.as_deref())
            else {
                continue;
            };
            if let Ok(rev) = effective_revision(&ws, &pin) {
                revisions.insert(owner, rev);
            }
        }
    }
    Some(PreRunSnapshot {
        prev_batch,
        revisions,
    })
}

/// Resolve the exact set of prompts that actually executed and passed, pinned to the exact
/// effective revision that ran (P1-1, P1-8, P1-14).
fn resolve_executed_owners_and_run_id(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    root: &Path,
    pre_run: Option<&PreRunSnapshot>,
) -> Option<(BTreeMap<String, String>, String)> {
    if let Some(pre) = pre_run {
        if pre.revisions.is_empty() {
            return None;
        }
    }
    let found = discover_project(root, true).ok()?;
    let mut owners = BTreeSet::new();
    let run_id = if plan.local == "runtime-check" {
        let prev_batch = pre_run.and_then(|s| s.prev_batch.as_deref());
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
        let passed_tests: BTreeSet<&str> = summary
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
        format!("batch-{cur_batch}")
    } else {
        if let Some(primary) = primary_direct_prompt(plan, root) {
            owners.insert(primary);
        } else if let Some(first) = plan.operands.first().filter(|o| o.as_str() != ".") {
            let selection = pdd_core::discovery::select_tests(&found, std::slice::from_ref(first));
            for case in selection.selected() {
                owners.extend(pdd_core::verification_records::scenario_prompts(case));
            }
        }
        pdd_runtime::code_jit::frequency::run_id()
    };
    if let Some(pre) = pre_run {
        owners.retain(|o| pre.revisions.contains_key(o));
    }
    if owners.is_empty() {
        return None;
    }
    let (target_map, ws) = open_workspace_for_root(root).ok()?;
    let pdd_bin = opts
        .current_bin
        .map(Path::to_path_buf)
        .or_else(|| std::env::current_exe().ok());
    let mut pinned = BTreeMap::new();
    for owner in owners {
        let target = target_map.get(&owner).unwrap_or(&Value::Null);
        let Ok(pin) = build_owner_pin(root, &found, &ws, target, &owner, pdd_bin.as_deref()) else {
            continue;
        };
        let Ok(post_rev) = effective_revision(&ws, &pin) else {
            continue;
        };
        if let Some(pre) = pre_run {
            if pre.revisions.get(&owner) != Some(&post_rev) {
                continue;
            }
        }
        pinned.insert(owner, post_rev);
    }
    if pinned.is_empty() {
        return None;
    }
    Some((pinned, run_id))
}

fn configure_detached_process(cmd: &mut Command) {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        const CREATE_NEW_PROCESS_GROUP: u32 = 0x0000_0200;
        const DETACHED_PROCESS: u32 = 0x0000_0008;
        cmd.creation_flags(CREATE_NEW_PROCESS_GROUP | DETACHED_PROCESS);
    }
}

fn create_private_marker_file(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    let tmp_dir = env
        .get("TMPDIR")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let path = tmp_dir.join(format!(
        "pdd-jit-shell-marker-{}.flag",
        pdd_runtime::code_jit::frequency::run_id()
    ));
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut file = opts.open(&path).ok()?;
    let _ = file.flush();
    Some(path)
}

pub(super) struct ShellSessionGuard {
    context: JitShellContext,
    marker_file: Option<PathBuf>,
    explicit_cli_door: bool,
}

impl ShellSessionGuard {
    pub(super) fn context(&self) -> &JitShellContext {
        &self.context
    }

    pub(super) fn was_cli_door_session(&self) -> bool {
        self.explicit_cli_door
            || self
                .marker_file
                .as_ref()
                .is_some_and(|p| fs::metadata(p).is_ok_and(|m| m.len() > 0))
    }
}

impl Drop for ShellSessionGuard {
    fn drop(&mut self) {
        if let Some(ref path) = self.marker_file {
            let _ = fs::remove_file(path);
        }
    }
}

pub(super) fn prepare_shell_context(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    pre_run: Option<&PreRunSnapshot>,
) -> ShellSessionGuard {
    let explicit_cli_door =
        plan.options.contains_key("--shell") || plan.options.contains_key("--cli");
    let marker_file = create_private_marker_file(opts.env);
    let door_marker_path = marker_file
        .as_ref()
        .map(|p| p.to_string_lossy().into_owned());
    let disabled = background_disabled(plan, opts);
    let root = (!disabled)
        .then(|| find_local_project_root(opts.cwd))
        .flatten()
        .map(|p| fs::canonicalize(&p).unwrap_or(p));
    let host_executable = (!disabled)
        .then(|| {
            opts.current_bin
                .map(Path::to_path_buf)
                .or_else(|| std::env::current_exe().ok())
        })
        .flatten();
    let revisions = pre_run.map(|p| p.revisions.clone()).unwrap_or_default();
    let enabled = !disabled && root.is_some() && host_executable.is_some() && !revisions.is_empty();
    let context = JitShellContext {
        enabled,
        host_executable: host_executable.map(|p| p.to_string_lossy().into_owned()),
        root: root.map(|p| p.to_string_lossy().into_owned()),
        interactive: opts.stdin_is_tty || opts.env.contains_key("PDD_JIT_INTERACTIVE"),
        model: plan
            .options
            .get("--model")
            .and_then(OptionValue::as_str)
            .map(String::from),
        effort: plan
            .options
            .get("--effort")
            .and_then(OptionValue::as_str)
            .map(String::from),
        revisions,
        door_marker_path,
    };
    ShellSessionGuard {
        context,
        marker_file,
        explicit_cli_door,
    }
}

#[derive(Deserialize)]
struct ShellObserveRequest {
    root: String,
    run_id: String,
    owners: BTreeMap<String, String>,
    #[serde(default)]
    interactive: bool,
    #[serde(default)]
    model: Option<String>,
    #[serde(default)]
    effort: Option<String>,
}

/// Internal synchronous observer called by `runtime-jit/try-doors.mjs` after each distinct,
/// successful, settled command inside an interactive `--shell` session. Updates `frequency.json`
/// atomically before returning so `pdd jit status` reflects live counts immediately, and spawns at
/// most one detached background `pdd jit compile` worker when both thresholds are met.
pub fn run_jit_shell_observe_cli(
    _cwd: &Path,
    env: &BTreeMap<String, String>,
    current_bin: Option<&Path>,
) -> io::Result<()> {
    if env.contains_key("PDD_JIT_VERIFY")
        || env.get("PDD_JIT_SHELL_DISABLED").map(String::as_str) == Some("1")
    {
        return Ok(());
    }
    let mut raw = Vec::new();
    io::stdin()
        .take(MAX_SHELL_OBSERVE_BYTES + 1)
        .read_to_end(&mut raw)?;
    if raw.is_empty() || raw.len() as u64 > MAX_SHELL_OBSERVE_BYTES {
        return Ok(());
    }
    let req: ShellObserveRequest = serde_json::from_slice(&raw)?;
    if req.run_id.is_empty()
        || req.run_id.len() > 256
        || req.run_id.chars().any(|c| c.is_control())
        || req.owners.is_empty()
        || req.owners.len() > 256
    {
        return Ok(());
    }
    let root_path = PathBuf::from(&req.root);
    let root = fs::canonicalize(&root_path).unwrap_or(root_path);
    if !root.is_dir() {
        return Ok(());
    }
    let config = if root.join("pdd.json").exists() {
        serde_json::from_slice::<Value>(&fs::read(root.join("pdd.json"))?)?
    } else {
        Value::Null
    };
    let jit = &config["jit"];
    let is_interactive = req.interactive || env.contains_key("PDD_JIT_INTERACTIVE");
    let base_options = Options {
        explicit: false,
        packages_approved: false,
        run_id: Some(req.run_id.clone()),
        consumer: consumer(env, is_interactive),
        disabled: jit["auto_generate"] == false,
        cap: jit["spend_cap"].as_u64(),
        model: req.model.clone(),
        effort: req.effort.clone(),
        fresh: false,
        ..Default::default()
    };
    let pdd_bin = current_bin
        .map(Path::to_path_buf)
        .or_else(|| std::env::current_exe().ok());
    let (target_map, ws) = open_workspace_for_root(&root)?;
    let found =
        discover_project(&root, true).map_err(|e| io::Error::other(e.message().to_owned()))?;
    let visible: BTreeSet<&str> = found.visible().iter().map(String::as_str).collect();
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(io::Error::other)?
        .as_secs();

    let mut build_candidates: Vec<(String, String)> = Vec::new();
    for (owner, expected_rev) in &req.owners {
        if !owner.ends_with(".prompt.md")
            || !visible.contains(owner.as_str())
            || expected_rev.is_empty()
        {
            continue;
        }
        let target = target_map.get(owner).unwrap_or(&Value::Null);
        let unbound = target.is_null();
        let Ok(pin) = build_owner_pin(&root, &found, &ws, target, owner, pdd_bin.as_deref()) else {
            continue;
        };
        let mut iter_opts = base_options.clone();
        iter_opts.expected_revision = Some(expected_rev.clone());
        iter_opts.excluded = interpret_only(target)
            || target["unowned"] == true
            || (!unbound && pin.unit().owned().is_empty())
            || fs::read_to_string(root.join(owner))
                .map(|text| {
                    text.lines().any(|line| {
                        matches!(
                            line.trim(),
                            "interpret-only" | "jit: interpret-only" | "<!-- interpret-only -->"
                        )
                    })
                })
                .unwrap_or(true);
        if iter_opts.excluded {
            continue;
        }
        iter_opts.compile_hints = advisory_for_workspace(&ws, env, &pin);
        match observe_shell_command(&ws, &pin, &iter_opts, now) {
            Ok(obs) if obs.action == "build" && !obs.flight_active => {
                build_candidates.push((owner.clone(), obs.revision));
            }
            Ok(_) | Err(_) => {}
        }
    }

    if !build_candidates.is_empty() {
        if let Some(bin) = pdd_bin.as_deref() {
            if build_candidates.len() > 1 {
                let offset = req.run_id.bytes().fold(0usize, |acc, b| {
                    acc.wrapping_mul(31).wrapping_add(b as usize)
                }) % build_candidates.len();
                build_candidates.rotate_left(offset);
            }
            let (owner, rev) = build_candidates.remove(0);
            let mut single = BTreeMap::new();
            single.insert(owner, rev);
            if let Ok(owners_json) = serde_json::to_string(&single) {
                let mut cmd = Command::new(bin);
                cmd.current_dir(&root).args(["jit", "compile"]);
                if let Some(ref m) = req.model {
                    cmd.args(["--model", m]);
                }
                if let Some(ref e) = req.effort {
                    cmd.args(["--effort", e]);
                }
                cmd.env("PDD_JIT_RUN_ID", &req.run_id)
                    .env("PDD_JIT_BG_OWNERS", owners_json)
                    .env_remove("PDD_JIT_SHELL_CONTEXT")
                    .env_remove("PDD_JIT_SHELL_DISABLED")
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(Stdio::null());
                if is_interactive {
                    cmd.env("PDD_JIT_INTERACTIVE", "1");
                }
                configure_detached_process(&mut cmd);
                let _ = cmd.spawn();
            }
        }
    }
    Ok(())
}

pub(super) fn background(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    pre_run: Option<&PreRunSnapshot>,
) {
    if background_disabled(plan, opts) {
        return;
    }
    if plan.local == "runtime-try"
        && (plan.options.contains_key("--shell") || plan.options.contains_key("--cli"))
    {
        return;
    }
    let Some(bin) = opts.current_bin else { return };
    let Some(root) = find_local_project_root(opts.cwd) else {
        return;
    };
    let Some((owners, run_id)) = resolve_executed_owners_and_run_id(plan, opts, &root, pre_run)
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
        .env_remove("PDD_JIT_SHELL_CONTEXT")
        .env_remove("PDD_JIT_SHELL_DISABLED")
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
        configure_detached_process(&mut cmd);
        let _ = cmd.spawn();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn cli_warm_ready_path_skips_workspace_hashing_and_meets_5ms_budget() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("repo");
        let state = tmp.path().join("state");
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(&state).unwrap();
        let owner = "prompts/add.prompt.md";
        fs::write(root.join(owner), "# Add\nAdd one.\n").unwrap();
        fs::write(
            root.join("src/add.py"),
            format!("# Prompt: {owner}\nimport sys\nprint(int(sys.argv[1])+1)\n"),
        )
        .unwrap();
        // Create 50 unrelated 256 KiB Python files (~12.8 MB total): a full workspace content
        // hash would take tens of milliseconds, whereas the O(stat) warm CLI path stays < 5 ms.
        let payload = "# ".to_owned() + &"x".repeat(256 * 1024) + "\n";
        for i in 0..50 {
            fs::write(root.join(format!("src/mod_{i:02}.py")), &payload).unwrap();
        }
        fs::write(
            root.join("pdd.json"),
            json!({"code": {"targets": {owner: {"kind": "cli", "start": ["python3", "src/add.py"]}}}})
                .to_string(),
        )
        .unwrap();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(&root)
            .status()
            .unwrap()
            .success());
        // Ensure pre-existing files have kernel mtime/ctime strictly older than `recorded_at_secs`.
        std::thread::sleep(Duration::from_millis(1100));

        struct EnvGuard(Option<std::ffi::OsString>);
        impl Drop for EnvGuard {
            fn drop(&mut self) {
                match self.0.take() {
                    Some(v) => std::env::set_var("XDG_STATE_HOME", v),
                    None => std::env::remove_var("XDG_STATE_HOME"),
                }
            }
        }
        let _guard = EnvGuard(std::env::var_os("XDG_STATE_HOME"));
        std::env::set_var("XDG_STATE_HOME", &state);
        {
            let found = discover_project(&root, true).unwrap();
            let (target_map, ws) = open_workspace_for_root(&root).unwrap();
            ws.approve().unwrap();
            let exe = std::env::current_exe().unwrap();
            let target = target_map.get(owner).unwrap();
            let pin = build_owner_pin(&root, &found, &ws, target, owner, Some(&exe)).unwrap();
            let ctx = pdd_runtime::code_jit::patch_store::context_digest(
                ws.root(),
                pin.unit(),
                ws.binding(owner).ok(),
            )
            .unwrap();
            ws.record_pass_with_context(owner, &pin, Origin::LocalPddBuild, ctx)
                .unwrap();

            // Write a hosted batch summary with compile_hints to verify `execute()` skips
            // `advisory_for_workspace` completely on the warm Ready path (P1-6).
            let batch_dir = state.join("batches/b1");
            fs::create_dir_all(&batch_dir).unwrap();
            fs::write(
                batch_dir.join("summary.json"),
                json!({"compile_hints": [{"revision": "other", "count": 9}]}).to_string(),
            )
            .unwrap();

            let mut env = BTreeMap::new();
            env.insert(
                "XDG_STATE_HOME".to_owned(),
                state.to_string_lossy().into_owned(),
            );
            env.insert(
                "PDD_STATE_DIR".to_owned(),
                state.to_string_lossy().into_owned(),
            );
            let plan = ParsedPlan {
                command_id: "jit.compile".to_owned(),
                local: "jit".to_owned(),
                topic: None,
                options: BTreeMap::new(),
                operands: vec![owner.to_owned()],
                help_prefix: vec![],
                show_all: false,
            };
            let opts = RunCliOptions {
                cwd: &root,
                env: &env,
                package_root: None,
                current_bin: Some(&exe),
                stdin_is_tty: false,
                stdout_is_tty: false,
                stderr_is_tty: false,
            };

            let mut samples_us = Vec::with_capacity(11);
            for _ in 0..11 {
                let start = Instant::now();
                let rows = execute(&plan, &opts).unwrap();
                let elapsed = start.elapsed().as_micros();
                assert_eq!(rows.len(), 1);
                assert_eq!(rows[0]["result"]["action"], "reuse");
                samples_us.push(elapsed);
            }
            samples_us.sort_unstable();
            let median_us = samples_us[samples_us.len() / 2];
            assert!(
                median_us < 5_000,
                "P1-6: warm CLI reuse median was {median_us}us (> 5000us) across 50x256KiB files"
            );
        }
    }

    #[test]
    fn background_disabled_skips_mock_local_proof_and_managed_preview_flags() {
        let cwd = Path::new(".");
        let env = BTreeMap::new();
        let opts = RunCliOptions {
            cwd,
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        for flag in [
            "--mock",
            "--sandbox",
            "--real",
            "--command-manifest",
            "--allow-live-writes",
            "--unsafe-no-sandbox",
            "--dangerously-skip-permissions",
            "--agent-sandbox",
            "--host-mode",
            "--surfaces",
        ] {
            let mut options = BTreeMap::new();
            options.insert(flag.to_string(), OptionValue::Flag);
            let plan = ParsedPlan {
                command_id: "check".into(),
                local: "runtime-check".into(),
                operands: vec![],
                options,
                help_prefix: vec![],
                topic: None,
                show_all: false,
            };
            assert!(
                background_disabled(&plan, &opts),
                "expected background_disabled=true for {flag}"
            );
        }
    }

    #[test]
    fn shell_session_guard_marks_explicit_and_implicit_cli_doors_and_honors_opt_out() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("repo");
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::write(root.join("prompts/hanoi.prompt.md"), "# hanoi\n").unwrap();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(&root)
            .status()
            .unwrap()
            .success());
        let env = BTreeMap::from([(
            "TMPDIR".to_owned(),
            tmp.path().to_string_lossy().into_owned(),
        )]);
        let exe = std::env::current_exe().unwrap();
        let opts = RunCliOptions {
            cwd: &root,
            env: &env,
            package_root: None,
            current_bin: Some(&exe),
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let pre = PreRunSnapshot {
            prev_batch: None,
            revisions: BTreeMap::from([("prompts/hanoi.prompt.md".into(), "rev-1".into())]),
        };

        // 1. Explicit `--shell` enables shell context and always reports `was_cli_door_session == true`.
        let shell_plan = ParsedPlan {
            command_id: "try".into(),
            local: "runtime-try".into(),
            operands: vec!["hanoi".into()],
            options: BTreeMap::from([("--shell".into(), OptionValue::Flag)]),
            help_prefix: vec![],
            topic: None,
            show_all: false,
        };
        let guard = prepare_shell_context(&shell_plan, &opts, Some(&pre));
        assert!(guard.context().enabled);
        assert!(guard.context().interactive);
        assert!(guard.was_cli_door_session());
        let marker_path = PathBuf::from(guard.context().door_marker_path.as_deref().unwrap());
        assert!(marker_path.is_file());
        drop(guard);
        assert!(!marker_path.exists(), "RAII drop must clean up marker file");

        // 2. Explicit `--shell --no-jit` disables shell observation while still preventing exit credit.
        let no_jit_plan = ParsedPlan {
            options: BTreeMap::from([
                ("--shell".into(), OptionValue::Flag),
                ("--no-jit".into(), OptionValue::Flag),
            ]),
            ..shell_plan.clone()
        };
        let no_jit_guard = prepare_shell_context(&no_jit_plan, &opts, Some(&pre));
        assert!(!no_jit_guard.context().enabled);
        assert!(no_jit_guard.was_cli_door_session());

        // 3. Implicit Try (no `--shell` flag) reports false until marker is written by runtime-runner.
        let plain_plan = ParsedPlan {
            options: BTreeMap::new(),
            ..shell_plan
        };
        let plain_guard = prepare_shell_context(&plain_plan, &opts, Some(&pre));
        assert!(!plain_guard.was_cli_door_session());
        fs::write(
            plain_guard.context().door_marker_path.as_deref().unwrap(),
            "cli-door\n",
        )
        .unwrap();
        assert!(plain_guard.was_cli_door_session());
    }
}

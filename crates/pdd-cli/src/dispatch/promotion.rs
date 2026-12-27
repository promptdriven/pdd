// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{find_local_project_root, RunCliOptions};
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::{code_jit::*, discovery::discover_project};
use pdd_runtime::code_jit::{
    builder::{build_trust, promote, receipt_matches_context, verify_local_with_mode},
    frequency::{advisory, consumer, status, Options},
    patch_store::{accept_pending_patch, patch_dir, pending_review_id},
    process::{interpret_only, parse_binding, targets, ProcessAdapter},
};
use serde_json::{json, Value};
use std::{
    fs, io,
    path::Path,
    process::{Command, Stdio},
};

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
fn trusted_git_bin(root: &Path) -> Option<std::path::PathBuf> {
    #[cfg(unix)]
    {
        for candidate in [
            "/usr/bin/git",
            "/bin/git",
            "/usr/local/bin/git",
            "/opt/homebrew/bin/git",
        ] {
            let p = Path::new(candidate);
            if pdd_runtime::code_jit::sandbox::is_trusted_system_executable(p, Some(root))
                || (candidate.starts_with("/opt/homebrew/") && p.is_file())
            {
                return Some(p.to_path_buf());
            }
        }
        None
    }
    #[cfg(not(unix))]
    {
        let _ = root;
        Some(std::path::PathBuf::from("git"))
    }
}

fn safe_git(git: &Path, root: &Path) -> Command {
    let mut cmd = Command::new(git);
    cmd.current_dir(root)
        .env_clear()
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_TERMINAL_PROMPT", "0")
        .args([
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "protocol.ext.allow=never",
        ])
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if let Some(sysroot) = std::env::var_os("SYSTEMROOT") {
        cmd.env("SYSTEMROOT", sysroot);
    }
    cmd
}

/// Check whether every scoped unit file is tracked and clean against `HEAD`.
/// Caller MUST verify `ws.is_approved()?` before invoking any repository subprocess (P0-2).
fn committed(root: &Path, pin: &Snapshot) -> bool {
    let Some(git) = trusted_git_bin(root) else {
        return false;
    };
    let unit = pin.unit();
    unit.has_owner()
        .then_some(unit.owner())
        .into_iter()
        .chain(
            unit.owned()
                .iter()
                .chain(unit.contracts())
                .chain(unit.inputs())
                .map(String::as_str),
        )
        .all(|path| {
            safe_git(&git, root)
                .args(["ls-files", "--error-unmatch", "--", path])
                .status()
                .is_ok_and(|s| s.success())
                && safe_git(&git, root)
                    .args(["diff", "--quiet", "HEAD", "--", path])
                    .status()
                    .is_ok_and(|s| s.success())
        })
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
    };
    let mut results = vec![];
    for owner in found.visible().iter().filter(|p| {
        p.ends_with(".prompt.md") && (plan.operands.is_empty() || plan.operands.contains(p))
    }) {
        let targets = targets(&root)?;
        let target = targets.get(owner).unwrap_or(&Value::Null);
        let unbound = target.is_null();
        let bindings = targets
            .iter()
            .filter(|(_, v)| !interpret_only(v))
            .map(|(name, v)| Ok((name.clone(), parse_binding(v)?)))
            .collect::<io::Result<_>>()?;
        let ws = Workspace::open(&root, bindings)?;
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
        let unit = Unit::discover(
            &found,
            owner,
            inputs,
            format!("pdd-{}", env!("CARGO_PKG_VERSION")),
        );
        let pin = unit
            .capture(&root)
            .map_err(|d| io::Error::other(d.reason))?;
        if plan.options.contains_key("--trust-workspace") {
            ws.approve()?;
        }
        let trust = build_trust(&ws, owner, &pin)?;
        let valid_receipt = trust
            .receipt
            .as_ref()
            .filter(|r| receipt_matches_context(&ws, owner, &pin, r).unwrap_or(false));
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
        // Enforce workspace approval BEFORE running any repository Git subprocess (P0-2),
        // and check shared failure suppression under the flight lock inside `verify_local_with_mode` (P1-9).
        let info = if !options.excluded
            && !unbound
            && !pin.unit().owned().is_empty()
            && valid_receipt.is_none()
            && ws.is_approved()?
            && watchable(&ws, owner)?
            && committed(&root, &pin)
        {
            verify_local_with_mode(&ws, &pin, &adapter, options.explicit)?
        } else {
            if !unbound && pin.unit().owned().is_empty() {
                options.excluded = true;
            }
            promote(&ws, &pin, &options, &adapter)?
        };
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
    for owner in owners {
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
        // Consumers never generate. Finish their local bookkeeping before
        // returning so a short-lived checkout or HOME can be removed safely.
        if consumer(opts.env, opts.stdin_is_tty) {
            let _ = cmd.status();
        } else {
            let _ = cmd.spawn();
        }
    }
}

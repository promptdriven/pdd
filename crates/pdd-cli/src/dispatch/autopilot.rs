// Prompt: prompts/cli/pdd-cli.prompt.md

//! Dispatch handlers for `pdd autopilot` (skill-first guide) and `pdd metrics ...`.

use crate::dispatch::autopilot_gates::{run_check_policy, run_ship_check, run_verify_receipt};
use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_metrics::metrics::universal::run_universal_metrics;
use pdd_setup::install::tool::find_herdr_binary;
use serde_json::json;

pub(crate) fn dispatch_metrics(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let mut args = Vec::new();
    if let Some(sub) = plan.command_id.strip_prefix("metrics.") {
        args.push(sub.to_string());
    }
    args.extend(plan.operands.iter().cloned());
    for (name, val) in &plan.options {
        match val {
            OptionValue::Flag => args.push(name.clone()),
            OptionValue::Text(s) => {
                args.push(name.clone());
                args.push(s.clone());
            }
            OptionValue::List(items) => {
                for item in items {
                    args.push(name.clone());
                    args.push(item.clone());
                }
            }
        }
    }
    let out = run_universal_metrics(&args, opts.cwd, None, opts.env, None);
    if !out.stdout.is_empty() {
        let _ = write_stdout_epipe_safe(&out.stdout);
    }
    if !out.stderr.is_empty() {
        write_stderr_safe(&out.stderr);
    }
    out.exit_code
}

pub(crate) fn dispatch_autopilot(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    match plan.command_id.as_str() {
        "autopilot.check-policy" => return run_check_policy(plan, opts),
        "autopilot.verify-receipt" => return run_verify_receipt(plan, opts),
        "autopilot.ship-check" => return run_ship_check(plan, opts),
        "autopilot.preflight" => return super::autopilot_worker_host::run_preflight(plan, opts),
        _ => {}
    }

    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let herdr_detected = find_herdr_binary(opts.env).is_some();

    if as_json {
        let payload = json!({
            "schema_version": "pdd.autopilot-guide.v1",
            "mode": "skill",
            "skill": "/autopilot",
            "codex_skill": "$autopilot",
            "agents": ["antigravity", "claude-code", "codex", "gemini"],
            "default_runner": "subagents",
            "mission_control_runner": "herdr",
            "herdr_detected": herdr_detected,
            "active_runner": if herdr_detected { "herdr" } else { "subagents" },
            "commands": {
                "setup": "pdd setup",
                "install_herdr": "pdd install herdr",
                "metrics": "pdd metrics --window 24h",
                "check_policy": "pdd autopilot check-policy [--base REF] [--diff-ref REF] [--json]",
                "verify_receipt": "pdd autopilot verify-receipt --receipt PATH [--head-sha SHA] [--json]",
                "ship_check": "pdd autopilot ship-check --receipt PATH [--base REF] [--diff-ref REF] [--head-sha SHA] [--ci-green] [--json]",
                "preflight": "pdd autopilot preflight --worktree-dir PATH [--reclaim RECORD]... [--dry-run] [--json]"
            },
            "docs": "docs/AUTOPILOT.md"
        });
        let text = serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string());
        let _ = write_stdout_epipe_safe(&format!("{text}\n"));
        return 0;
    }

    let herdr_status = if herdr_detected {
        "detected (selected automatically: --session pdd-autopilot-<repo>)"
    } else {
        "not installed (pdd install herdr)"
    };
    let guide = format!(
        "Autopilot runs as the /autopilot skill inside your coding agent.\n\
         \n\
         Start Autopilot in any repository:\n\
         \x20 • Antigravity, Claude Code, Gemini:  /autopilot\n\
         \x20 • Codex:                             $autopilot\n\
         \n\
         Runners:\n\
         Autopilot auto-upgrades to Herdr Mission-Control when herdr is installed on PATH.\n\
         \x20 • Native subagents: default when Herdr is unavailable\n\
         \x20 • Herdr Mission-Control: {herdr_status}\n\
         \n\
         Offline safety gates:\n\
         \x20 • Base policy & protected paths:  pdd autopilot check-policy\n\
         \x20 • Exact-SHA proof & review:       pdd autopilot verify-receipt --receipt PATH\n\
         \x20 • Fail-closed ship decision:      pdd autopilot ship-check --receipt PATH\n\
         \n\
         Worker preflight: pdd autopilot preflight --worktree-dir PATH\n\
         \n\
         Setup & live scorecard:\n\
         \x20 • Install or refresh skills:  pdd setup\n\
         \x20 • Install Herdr Mission-Control: pdd install herdr\n\
         \x20 • Live PR metrics scorecard:  pdd metrics --window 24h\n"
    );
    let _ = write_stdout_epipe_safe(&guide);
    0
}

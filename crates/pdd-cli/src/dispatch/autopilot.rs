//! Dispatch handlers for `pdd autopilot ...` and `pdd metrics ...` subcommands.

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_autopilot::{run_autopilot_command, AutopilotCommandInput, AutopilotFlag};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_metrics::metrics::universal::run_universal_metrics;
use std::collections::BTreeMap;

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
    let subcommand = match plan.local.as_str() {
        "autopilot-setup" => "setup",
        "autopilot-doctor" => "doctor",
        "autopilot-config" => "config",
        "autopilot-start" => "start",
        "autopilot-stop" => "stop",
        "autopilot-status" => "status",
        "autopilot-tick" => "tick",
        "autopilot-cluster" => "cluster",
        "autopilot-investigate" => "investigate",
        "autopilot-eject" => "eject",
        _ => {
            write_stderr_safe("Unsupported Autopilot command. Run pdd autopilot --help.\n");
            return 2;
        }
    };

    let mut flags: BTreeMap<String, AutopilotFlag> = BTreeMap::new();
    for (k, v) in &plan.options {
        let key = k.trim_start_matches('-').to_string();
        match v {
            OptionValue::Flag => {
                flags.insert(key, AutopilotFlag::Bool(true));
            }
            OptionValue::Text(s) => {
                flags.insert(key, AutopilotFlag::Text(s.clone()));
            }
            OptionValue::List(items) => {
                if let Some(last) = items.last() {
                    flags.insert(key, AutopilotFlag::Text(last.clone()));
                }
            }
        }
    }

    let reply = run_autopilot_command(&AutopilotCommandInput {
        subcommand,
        args: &plan.operands,
        flags: &flags,
        cwd: opts.cwd,
        env: opts.env,
        state_root: None,
        base_ref: None,
        now_override_ms: None,
        gh: None,
        stage_runner: None,
        pdd_bin: opts.current_bin,
        available_providers: None,
        skip_live_health: false,
    });

    if !reply.stdout.is_empty() {
        if reply.stdout.ends_with('\n') {
            let _ = write_stdout_epipe_safe(&reply.stdout);
        } else {
            let _ = write_stdout_epipe_safe(&format!("{}\n", reply.stdout));
        }
    }
    if !reply.stderr.is_empty() {
        if reply.stderr.ends_with('\n') {
            write_stderr_safe(&reply.stderr);
        } else {
            write_stderr_safe(&format!("{}\n", reply.stderr));
        }
    }
    reply.exit_code
}

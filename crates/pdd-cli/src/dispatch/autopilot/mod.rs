// Prompt: prompts/cli/pdd-cli.prompt.md

//! Dispatch handlers for `pdd autopilot` (skill-first guide) and `pdd metrics ...`.

pub(crate) mod decision;
mod gates;
mod preflight;
mod profile;
pub(crate) mod watch;
mod watch_host;
mod worker_host;

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use gates::{run_check_policy, run_ship_check, run_verify_receipt};
use pdd_infra::git::git_root;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_metrics::metrics::universal::run_universal_metrics;
use pdd_setup::install::tool::find_herdr_binary;
use profile::{Profile, INVALID_PROFILE_MESSAGE};
use serde_json::json;

#[cfg(unix)]
fn attached_herdr(opts: &RunCliOptions<'_>) -> bool {
    use std::io::{BufRead, BufReader, Read, Write};
    use std::os::unix::net::UnixStream;
    use std::path::Path;
    use std::time::Duration;

    fn probe(opts: &RunCliOptions<'_>) -> Option<bool> {
        let pane = opts.env.get("HERDR_PANE_ID").filter(|id| !id.is_empty())?;
        let socket = Path::new(opts.env.get("HERDR_SOCKET_PATH")?);
        if opts.env.get("HERDR_ENV").map(String::as_str) != Some("1") || !socket.is_absolute() {
            return None;
        }
        let mut stream = UnixStream::connect(socket).ok()?;
        let timeout = Some(Duration::from_millis(500));
        stream.set_read_timeout(timeout).ok()?;
        stream.set_write_timeout(timeout).ok()?;
        let request = json!({"id":"pdd-autopilot", "method":"pane.get", "params":{"pane_id":pane}});
        writeln!(stream, "{request}").ok()?;
        let mut line = String::new();
        BufReader::new(stream.take(64 * 1024))
            .read_line(&mut line)
            .ok()?;
        let reply: serde_json::Value = serde_json::from_str(&line).ok()?;
        Some(
            reply["id"] == "pdd-autopilot"
                && reply["result"]["type"] == "pane_info"
                && reply["result"]["pane"]["pane_id"] == pane.as_str(),
        )
    }

    probe(opts).unwrap_or(false)
}

#[cfg(not(unix))]
fn attached_herdr(_: &RunCliOptions<'_>) -> bool {
    false
}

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
        "autopilot.preflight" => return worker_host::run_preflight(plan, opts),
        "autopilot.watch" => return watch_host::run_watch(plan, opts),
        _ => {}
    }

    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let Ok(profile) = Profile::load(opts) else {
        if as_json {
            let payload = json!({"code": "invalid_profile", "message": INVALID_PROFILE_MESSAGE});
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            write_stderr_safe(&format!("{INVALID_PROFILE_MESSAGE}\n"));
        }
        return 1;
    };
    let herdr_detected = find_herdr_binary(opts.env).is_some();
    let herdr_session_active = herdr_detected && attached_herdr(opts);
    let active_runner = match profile.runner.as_str() {
        "exec" => "exec",
        "subagents" => "subagents",
        _ if herdr_session_active => "herdr",
        _ => "subagents",
    };

    let watch_status = git_root(opts.cwd)
        .and_then(|root| watch_host::read_live_watch_status(&root, &profile, opts));

    if as_json {
        let mut payload = json!({
            "schema_version": "pdd.autopilot-guide.v1",
            "mode": "skill",
            "skill": "/autopilot",
            "codex_skill": "$autopilot",
            "agents": ["antigravity", "claude-code", "codex", "gemini"],
            "default_runner": "subagents",
            "mission_control_runner": "herdr",
            "herdr_detected": herdr_detected,
            "herdr_session_active": herdr_session_active,
            "active_runner": active_runner,
            "profile_mode": profile.mode.as_str(),
            "draft_pr_only": profile.draft_pr_only,
            "state_root": profile.state_root.to_string_lossy(),
            "reviewer_cli": profile.reviewer_cli,
            "commands": {
                "setup": "pdd setup",
                "install_herdr": "pdd install herdr [--yes]",
                "metrics": "pdd metrics --window 24h",
                "check_policy": "pdd autopilot check-policy [--base REF] [--diff-ref REF] [--json]",
                "verify_receipt": "pdd autopilot verify-receipt --receipt PATH [--head-sha SHA] [--json]",
                "ship_check": "pdd autopilot ship-check --receipt PATH [--base REF] [--diff-ref REF] [--head-sha SHA] [--ci-green] [--json]",
                "preflight": "pdd autopilot preflight --worktree-dir PATH [--reclaim RECORD]... [--dry-run] [--lease-file PATH] [--exit-record PATH] [--deadline-seconds N] [--json]",
                "watch": "pdd autopilot watch [--once] [--shadow] [--install] [--uninstall] [--max-concurrent N] [--draft-only] [--json]"
            },
            "docs": "docs/AUTOPILOT.md"
        });
        if let Some(ws) = watch_status.clone() {
            payload["watch_status"] = ws;
        }
        let text = serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".to_string());
        let _ = write_stdout_epipe_safe(&format!("{text}\n"));
        return 0;
    }

    let herdr_status = match (herdr_detected, herdr_session_active) {
        (_, true) => "attached",
        (true, false) => "installed (no live attachment)",
        _ => "not installed (pdd install herdr)",
    };
    let guide = format!(
        "Autopilot runs as the /autopilot skill inside your coding agent.\n\
         \n\
         Start Autopilot in any repository:\n\
         \x20 • Antigravity, Claude Code, Gemini:  /autopilot\n\
         \x20 • Codex:                             $autopilot\n\
         \n\
         Runners:\n\
         Active runner: {active_runner}\n\
         \x20 • Native subagents: default when Herdr is unavailable\n\
         \x20 • Herdr Mission-Control: {herdr_status}\n\
         \n\
         Offline safety gates:\n\
         \x20 • Base policy & protected paths:  pdd autopilot check-policy\n\
         \x20 • Exact-SHA proof & review:       pdd autopilot verify-receipt --receipt PATH\n\
         \x20 • Fail-closed ship decision:      pdd autopilot ship-check --receipt PATH\n\
         \n\
         Worker preflight: pdd autopilot preflight --worktree-dir PATH\n\
         24/7 watch loop:  pdd autopilot watch [--once|--shadow|--install|--uninstall]\n\
         \n\
         Setup & live scorecard:\n\
         \x20 • Install or refresh skills:  pdd setup\n\
         \x20 • Install Herdr Mission-Control: pdd install herdr\n\
         \x20 • Live PR metrics scorecard:  pdd metrics --window 24h\n"
    );
    let _ = write_stdout_epipe_safe(&guide);
    if let Some(ws) = watch_status {
        let live_line = format!(
            "\nLive watch ({}): running={} parked={} stalled={} last_progress={}\n",
            ws["repo"].as_str().unwrap_or("repo"),
            ws["running_workers"].as_u64().unwrap_or(0),
            ws["parked_units"].as_u64().unwrap_or(0),
            ws["stalled"].as_bool().unwrap_or(false),
            ws["last_progress_at"].as_str().unwrap_or("none"),
        );
        let _ = write_stdout_epipe_safe(&live_line);
    }
    0
}

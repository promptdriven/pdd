// Prompt: prompts/cli/pdd-cli.prompt.md

//! CLI dispatcher for `pdd telemetry [status|on|off] [--json]`.

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_infra::subprocess::{lookup_env_ci, write_stderr_safe, write_stdout_epipe_safe};
use pdd_runtime::client::auth::read_gh_token;
use pdd_runtime::telemetry::{run_telemetry_command, TelemetryAction};
use std::path::PathBuf;

fn resolve_home(opts: &RunCliOptions<'_>) -> Option<PathBuf> {
    lookup_env_ci(opts.env, "HOME")
        .or_else(|| lookup_env_ci(opts.env, "USERPROFILE"))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
}

pub(crate) fn dispatch_telemetry(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let action = match plan.command_id.as_str() {
        "telemetry" | "telemetry.status" => TelemetryAction::Status,
        "telemetry.on" => TelemetryAction::On,
        "telemetry.off" => TelemetryAction::Off,
        _ => {
            write_stderr_safe("Unsupported telemetry subcommand. Run pdd telemetry --help.\n");
            return 2;
        }
    };
    let json_mode = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let Some(home) = resolve_home(opts) else {
        write_stderr_safe("Could not determine home directory for ~/.pdd/telemetry.json.\n");
        return 1;
    };
    let token = read_gh_token(opts.env);
    let out = run_telemetry_command(action, json_mode, opts.env, &home, token.as_deref());
    if !out.stdout.is_empty() {
        let _ = write_stdout_epipe_safe(&out.stdout);
    }
    if !out.stderr.is_empty() {
        write_stderr_safe(&out.stderr);
    }
    out.exit_code
}

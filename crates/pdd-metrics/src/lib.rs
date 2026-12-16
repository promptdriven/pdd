//! Autopilot universal metrics, local hosted usage telemetry, and DST-exact IANA timezone windows.

pub mod core;
pub mod metrics;
pub mod usage;

use std::collections::BTreeMap;
use std::path::Path;

/// Dispatch `pdd metrics`: routes `--runtime` offline to [`usage::run_usage_command`] and all
/// other invocations to [`metrics::universal::run_universal_metrics`], keeping `usage -> metrics`
/// strictly acyclic.
pub fn run_metrics_or_runtime(
    argv: &[String],
    cwd: &Path,
    state_root_override: Option<&Path>,
    env: &BTreeMap<String, String>,
    now_ms_override: Option<i64>,
) -> metrics::universal::UniversalMetricsCommandResult {
    if argv.iter().any(|a| a == "--runtime") {
        let res = usage::run_usage_command(argv, cwd, None, env, now_ms_override);
        return metrics::universal::UniversalMetricsCommandResult {
            exit_code: res.exit_code,
            stdout: res.stdout,
            stderr: res.stderr,
            report: None,
        };
    }
    metrics::universal::run_universal_metrics(argv, cwd, state_root_override, env, now_ms_override)
}

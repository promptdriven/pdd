//! Deadline policy and dispatch for recovery from incomplete check runs.

use super::{CheckOptions, CheckOptionsExt};
use crate::check::ergonomics::{
    auto_reconcile_stale_if_needed, load_repo_check_batch, select_unresolved_batch_tests,
};
use crate::check::reconcile::reconcile_check_batch;
use crate::client::auth::resolve_runtime_state_dir;
use crate::client::state::load_batch;
use crate::client::RuntimeClient;
use crate::live_local::LiveLocalOptions;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde_json::Value;
use std::collections::BTreeMap;
use std::ops::ControlFlow;
use std::path::Path;
use std::time::{Duration, Instant};

const DEFAULT_RETRY_RUN_TIMEOUT_SECS: u64 = 180;
const DEFAULT_RETRY_BATCH_TIMEOUT_SECS: u64 = 900;
const DEFAULT_AGENT_LINT_TIMEOUT_SECS: u64 = 90;

impl CheckOptions {
    pub(super) fn lint_deadline(&self, started: Instant, interactive: bool) -> Option<Instant> {
        if self.lint_only && self.timeout_secs.is_none() && !interactive {
            return Some(started + Duration::from_secs(DEFAULT_AGENT_LINT_TIMEOUT_SECS));
        }
        self.run_deadline(started, None)
    }

    pub(super) fn batch_deadline(&self, started: Instant) -> Option<Instant> {
        self.batch_timeout_secs
            .or_else(|| {
                self.retry
                    .is_some()
                    .then_some(DEFAULT_RETRY_BATCH_TIMEOUT_SECS)
            })
            .map(|secs| started + Duration::from_secs(secs))
    }

    pub(super) fn run_deadline(
        &self,
        started: Instant,
        batch_deadline: Option<Instant>,
    ) -> Option<Instant> {
        self.timeout_secs
            .or_else(|| {
                self.retry
                    .is_some()
                    .then_some(DEFAULT_RETRY_RUN_TIMEOUT_SECS)
            })
            .map(|secs| started + Duration::from_secs(secs))
            .into_iter()
            .chain(batch_deadline)
            .min()
    }
}

pub(super) fn prepare_retry_unresolved(
    real_root: &Path,
    batch_id: &str,
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> ControlFlow<i32, (Vec<String>, CheckOptionsExt)> {
    let state_dir = match resolve_runtime_state_dir(env, Some(real_root), true, false) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return ControlFlow::Break(code);
        }
    };
    let mut saved = match load_repo_check_batch(&state_dir, real_root, batch_id) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return ControlFlow::Break(code);
        }
    };

    // Reconcile the target batch first (fail-open).
    let reconciled_batch: Value = match RuntimeClient::from_env(env) {
        Ok(client) => match reconcile_check_batch(&client, &state_dir, batch_id) {
            Ok(rep) => {
                let cleared = rep
                    .get("cleared_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                let rem = rep
                    .get("remaining_unresolved_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                if cleared > 0 {
                    write_stderr_safe(&format!(
                        "Reconciled batch {batch_id}: {cleared} reservation{} cleared ({rem} remaining).\n",
                        if cleared == 1 { "" } else { "s" }
                    ));
                }
                if let Ok(refreshed) = load_batch(&state_dir, batch_id) {
                    saved = refreshed;
                }
                rep
            }
            Err(e) => {
                write_stderr_safe(&format!(
                    "Warning: reconciliation for batch {batch_id} skipped ({}); continuing retry.\n",
                    e.message()
                ));
                serde_json::json!({ "batch": batch_id, "skipped": true, "error": e.message() })
            }
        },
        Err(e) => {
            write_stderr_safe(&format!(
                "Warning: reconciliation for batch {batch_id} skipped ({}); continuing retry.\n",
                e.message()
            ));
            serde_json::json!({ "batch": batch_id, "skipped": true, "error": e.message() })
        }
    };

    let selection = select_unresolved_batch_tests(&state_dir, &saved);
    if !selection.invalid_paths.is_empty() {
        write_stderr_safe(&format!(
            "Saved batch {batch_id} contains unsafe scenario path(s): {}.\n",
            selection.invalid_paths.join(", ")
        ));
        return ControlFlow::Break(2);
    }

    if selection.all_passed {
        let msg =
            format!("Batch {batch_id} has no unresolved or failed scenarios to retry. 0 AI calls.");
        if ext.base.json {
            let payload = serde_json::json!({
                "batch": Value::Null,
                "retried_from": batch_id,
                "repo": real_root.to_string_lossy(),
                "exit_code": 0,
                "ai_calls": 0,
                "retry_tests": [],
                "passed_tests": selection.passed_tests,
                "skipped_passed_tests": selection.passed_tests,
                "reconciled_batch": reconciled_batch,
                "summary_line": msg,
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&format!("{msg}\n"));
        }
        return ControlFlow::Break(0);
    }

    // Also auto-reconcile any other stale repo batches before dispatching retry batch.
    if let Ok(client) = RuntimeClient::from_env(env) {
        let _ = auto_reconcile_stale_if_needed(&client, &state_dir, real_root, Some(batch_id), env);
    }

    write_stderr_safe(&format!(
        "Retrying {} non-passed scenario{} from batch {batch_id} (skipping {} passed): {}\n",
        selection.retry_tests.len(),
        if selection.retry_tests.len() == 1 {
            ""
        } else {
            "s"
        },
        selection.skipped_count,
        selection.retry_tests.join(", ")
    ));

    let forwarded = CheckOptionsExt {
        base: CheckOptions {
            retry: None,
            ..ext.base.clone()
        },
        retry_unresolved: None,
        live_local: LiveLocalOptions::default(),
        skip_auto_reconcile: true,
        suppress_stdout: false,
    };
    ControlFlow::Continue((selection.retry_tests, forwarded))
}

#[cfg(test)]
mod timeout_tests {
    use super::*;

    #[test]
    fn retry_keeps_finite_wait_limits() {
        let started = Instant::now();
        for (retry, timeout_secs, batch_timeout_secs, run_secs, batch_secs) in [
            (false, None, None, None, None),
            (true, None, None, Some(180), Some(900)),
            (true, Some(240), None, Some(240), Some(900)),
            (true, None, Some(120), Some(120), Some(120)),
            (true, Some(30), Some(60), Some(30), Some(60)),
        ] {
            let opts = CheckOptions {
                retry: retry.then(|| "saved-batch".into()),
                timeout_secs,
                batch_timeout_secs,
                ..CheckOptions::default()
            };
            let deadline = |secs: u64| started + Duration::from_secs(secs);
            let batch_deadline = opts.batch_deadline(started);
            assert_eq!(batch_deadline, batch_secs.map(deadline));
            assert_eq!(
                opts.run_deadline(started, batch_deadline),
                run_secs.map(deadline)
            );
        }
    }

    #[test]
    fn standalone_remote_lint_defaults_to_ninety_seconds_in_agent_shells() {
        let started = Instant::now();
        for (lint_only, interactive, timeout_secs, expected_secs) in [
            (true, false, None, Some(90)),
            (true, true, None, None),
            (false, false, None, None),
            (false, true, None, None),
            (true, false, Some(120), Some(120)),
            (true, true, Some(60), Some(60)),
        ] {
            let opts = CheckOptions {
                lint_only,
                timeout_secs,
                ..CheckOptions::default()
            };
            assert_eq!(
                opts.lint_deadline(started, interactive),
                expected_secs.map(|secs| started + Duration::from_secs(secs)),
            );
        }
    }
}

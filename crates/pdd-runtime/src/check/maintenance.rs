//! Maintenance wait, backoff, and fail-fast policy shared across `pdd test`,
//! `pdd lint --remote`, and direct Try/program execution (`#3829`).

use crate::client::{parse_iso_timestamp_utc, CapacityInfo, MaintenanceDetails, RuntimeClient};
use pdd_infra::subprocess::write_stderr_safe;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

const MIN_MAINTENANCE_POLL_SECS: u64 = 5;
const MAX_MAINTENANCE_POLL_SECS: u64 = 60;

/// Resolve effective maintenance policy from CLI flags and environment variables
/// (`--fail-fast` / `PDD_FAIL_FAST`, `--maintenance-timeout` / `PDD_MAINTENANCE_TIMEOUT`)
/// matching `@promptdriven/runtime-client@2.0.1`.
pub fn resolve_maintenance_policy(
    cli_fail_fast: bool,
    cli_timeout_secs: Option<u64>,
    env: &BTreeMap<String, String>,
) -> Result<(bool, Option<u64>), (i32, String)> {
    let env_fail_fast = !cli_fail_fast
        && env
            .get("PDD_FAIL_FAST")
            .map(|v| v.trim().to_ascii_lowercase())
            .is_some_and(|v| matches!(v.as_str(), "1" | "true" | "yes"));
    let fail_fast = cli_fail_fast || env_fail_fast;
    let timeout_secs = if let Some(sec) = cli_timeout_secs {
        Some(sec)
    } else if let Some(raw) = env
        .get("PDD_MAINTENANCE_TIMEOUT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        match raw.parse::<f64>() {
            Ok(v) if v.is_finite() && v >= 0.0 => Some(v.round() as u64),
            _ => {
                return Err((
                    2,
                    "PDD_MAINTENANCE_TIMEOUT must be a non-negative number of seconds.".to_string(),
                ));
            }
        }
    } else {
        None
    };
    if fail_fast {
        return Ok((true, Some(0)));
    }
    Ok((false, timeout_secs))
}

#[derive(Debug, Clone)]
pub struct CapacityCheckError {
    pub exit_code: i32,
    pub code: String,
    pub message: String,
    pub maintenance: Option<MaintenanceDetails>,
}

/// Compute the sleep duration before re-checking maintenance, honoring `retry_after_secs`
/// (and `until` remaining time) with a production floor of 5s and cap of 60s matching
/// `@promptdriven/runtime-client@2.0.1`, while allowing tests to inject a fast `poll_ms_override`.
pub fn compute_maintenance_poll_delay(
    retry_after_secs: Option<u64>,
    until: Option<&str>,
    poll_ms_override: Option<u64>,
) -> Duration {
    if let Some(ms) = poll_ms_override {
        return Duration::from_millis(ms.clamp(10, MAX_MAINTENANCE_POLL_SECS * 1000));
    }
    let secs = retry_after_secs
        .filter(|&s| s > 0)
        .or_else(|| {
            until.and_then(parse_iso_timestamp_utc).map(|dt| {
                let diff = (dt - chrono::Utc::now()).num_seconds();
                if diff > 0 {
                    diff as u64
                } else {
                    MIN_MAINTENANCE_POLL_SECS
                }
            })
        })
        .unwrap_or(MIN_MAINTENANCE_POLL_SECS)
        .clamp(MIN_MAINTENANCE_POLL_SECS, MAX_MAINTENANCE_POLL_SECS);
    Duration::from_secs(secs)
}

pub fn format_maintenance_timeout_message(
    fail_fast: bool,
    maintenance_timeout_secs: Option<u64>,
    kind: &str,
    retryable: bool,
) -> String {
    let prefix = if fail_fast {
        "Stopped immediately (--fail-fast) because the interpreter is in maintenance.".to_string()
    } else if let Some(sec) = maintenance_timeout_secs {
        format!(
            "Stopped waiting at --maintenance-timeout {sec} s because the interpreter is in maintenance."
        )
    } else {
        "Stopped waiting because the interpreter stayed in maintenance.".to_string()
    };
    let tail = if kind == "try" {
        "No new Try was sent."
    } else if retryable {
        "No checks ran for this attempt. Retry this batch later."
    } else {
        "No checks ran. Run the same pdd command again later."
    };
    format!("{prefix} {tail}")
}

#[derive(Debug, Clone)]
pub struct MaintenancePolicyState {
    pub fail_fast: bool,
    pub maintenance_timeout_secs: Option<u64>,
    pub deadline: Option<Instant>,
    pub poll_ms_override: Option<u64>,
    noticed_key: Option<String>,
}

impl MaintenancePolicyState {
    pub fn new(
        fail_fast: bool,
        maintenance_timeout_secs: Option<u64>,
        poll_ms_override: Option<u64>,
    ) -> Self {
        let deadline = maintenance_timeout_secs.map(|s| Instant::now() + Duration::from_secs(s));
        Self {
            fail_fast,
            maintenance_timeout_secs,
            deadline,
            poll_ms_override,
            noticed_key: None,
        }
    }

    pub fn from_env(
        cli_fail_fast: bool,
        cli_timeout_secs: Option<u64>,
        poll_ms_override: Option<u64>,
        env: &BTreeMap<String, String>,
    ) -> Result<Self, (i32, String)> {
        let (fail_fast, timeout_secs) =
            resolve_maintenance_policy(cli_fail_fast, cli_timeout_secs, env)?;
        let env_poll_override = poll_ms_override.or_else(|| {
            env.get("PDD_MAINTENANCE_POLL_MS")
                .and_then(|v| v.trim().parse::<u64>().ok())
                .filter(|&ms| ms > 0)
        });
        Ok(Self::new(fail_fast, timeout_secs, env_poll_override))
    }

    fn notice_stderr(&mut self, details: &MaintenanceDetails) {
        let reason = details
            .reason
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or("maintenance");
        let until_raw = details.until.as_deref().unwrap_or("");
        let key = format!("{until_raw}\0{reason}");
        if self.noticed_key.as_deref() == Some(key.as_str()) {
            return;
        }
        self.noticed_key = Some(key);
        let until_part = if until_raw.is_empty() {
            String::new()
        } else {
            format!(" until {until_raw}")
        };
        let action = if self.fail_fast {
            "Failing fast (--fail-fast).".to_string()
        } else if let Some(sec) = self.maintenance_timeout_secs {
            format!(
                "pdd waits up to {sec} s (--maintenance-timeout), then stops if maintenance continues."
            )
        } else {
            "pdd waits, then continues.".to_string()
        };
        write_stderr_safe(&format!(
            "The interpreter is in maintenance{until_part} ({reason}). {action}\n"
        ));
    }

    /// Decide whether to sleep before retrying or abort immediately with a structured
    /// `maintenance-timeout` error. Returns `Ok(sleep_duration)` so callers can sleep
    /// without holding any shared mutex.
    pub fn plan_wait_or_abort(
        &mut self,
        details: &MaintenanceDetails,
        kind: &str,
        retryable: bool,
        overall_deadline: Option<Instant>,
    ) -> Result<Duration, CapacityCheckError> {
        self.notice_stderr(details);
        if self.fail_fast {
            return Err(CapacityCheckError {
                exit_code: 5,
                code: "maintenance-timeout".to_string(),
                message: format_maintenance_timeout_message(true, Some(0), kind, retryable),
                maintenance: Some(details.clone()),
            });
        }
        let now = Instant::now();
        let effective_end = match (self.deadline, overall_deadline) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        if let Some(end) = effective_end {
            if now >= end {
                return Err(CapacityCheckError {
                    exit_code: 5,
                    code: "maintenance-timeout".to_string(),
                    message: format_maintenance_timeout_message(
                        false,
                        self.maintenance_timeout_secs,
                        kind,
                        retryable,
                    ),
                    maintenance: Some(details.clone()),
                });
            }
            let delay = compute_maintenance_poll_delay(
                details.retry_after_secs,
                details.until.as_deref(),
                self.poll_ms_override,
            );
            return Ok(end.saturating_duration_since(now).min(delay));
        }
        Ok(compute_maintenance_poll_delay(
            details.retry_after_secs,
            details.until.as_deref(),
            self.poll_ms_override,
        ))
    }

    pub fn wait_or_abort(
        &mut self,
        details: &MaintenanceDetails,
        kind: &str,
        retryable: bool,
        overall_deadline: Option<Instant>,
    ) -> Result<(), CapacityCheckError> {
        let sleep_dur = self.plan_wait_or_abort(details, kind, retryable, overall_deadline)?;
        if !sleep_dur.is_zero() {
            std::thread::sleep(sleep_dur);
        }
        Ok(())
    }
}

pub fn check_capacity_with_maintenance(
    client: &RuntimeClient,
    maint: &mut MaintenancePolicyState,
    kind: &str,
    overall_deadline: Option<Instant>,
) -> Result<(Option<CapacityInfo>, bool), CapacityCheckError> {
    loop {
        match client.check_capacity() {
            Ok(Some(cap)) if cap.maintenance || !cap.ok => {
                let details = cap.maintenance_details();
                maint.wait_or_abort(&details, kind, false, overall_deadline)?;
            }
            Ok(Some(cap)) => return Ok((Some(cap), true)),
            Ok(None) => return Ok((None, false)),
            Err(e) => {
                return Err(CapacityCheckError {
                    exit_code: e.exit_code(),
                    code: e.code().to_string(),
                    message: e.message().to_string(),
                    maintenance: None,
                });
            }
        }
    }
}

// Prompt: prompts/cli/autopilot-preflight.prompt.md

use serde::Serialize;

const EMERGENCY_MIN_FREE_BYTES: u64 = 2_000_000_000;

#[derive(Serialize)]
pub(super) struct PreflightReport {
    pub ok: bool,
    pub code: &'static str,
    pub reclaimed: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub free_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub concurrency_limit: Option<usize>,
}

pub(super) fn worker_preflight(
    reclaimed: Vec<String>,
    free_bytes: Option<u64>,
    load_average: Option<f64>,
    cpu_count: usize,
) -> PreflightReport {
    let code = match free_bytes {
        None => "disk_unavailable",
        Some(bytes) if bytes <= EMERGENCY_MIN_FREE_BYTES => "emergency_disk_low",
        Some(_) => "ready",
    };
    let ok = code == "ready";
    let busy = ok && load_average.is_some_and(|load| load >= cpu_count as f64);

    PreflightReport {
        ok,
        code,
        reclaimed,
        free_bytes,
        concurrency_limit: busy.then_some(1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn available_bytes_are_the_only_disk_threshold() {
        for (bytes, code) in [
            (None, "disk_unavailable"),
            (Some(0), "emergency_disk_low"),
            (Some(1_999_999_999), "emergency_disk_low"),
            (Some(2_000_000_000), "emergency_disk_low"),
            (Some(2_000_000_001), "ready"),
            (Some(5_000_000_000), "ready"),
            (Some(u64::MAX), "ready"),
        ] {
            let report = worker_preflight(vec!["retired".to_string()], bytes, None, 8);
            assert_eq!(report.code, code);
            assert_eq!(report.ok, code == "ready");
            assert_eq!(report.free_bytes, bytes);
            assert_eq!(report.reclaimed, ["retired"]);
        }
    }

    #[test]
    fn high_load_throttles_a_ready_host_and_does_not_block_it() {
        for (load, limit) in [
            (None, None),
            (Some(7.99), None),
            (Some(8.0), Some(1)),
            (Some(29.0), Some(1)),
        ] {
            let report = worker_preflight(Vec::new(), Some(5_000_000_000), load, 8);
            assert!(report.ok);
            assert_eq!(report.concurrency_limit, limit);
        }
    }
}

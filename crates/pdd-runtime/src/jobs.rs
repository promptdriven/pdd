//! `pdd jobs`: local read-only inspector of active and waiting interpreter job slots.

use crate::client::auth::{now_epoch_ms, resolve_runtime_state_dir};
use crate::client::state::{list_all_slots, pid_is_alive, SlotRecord};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use std::collections::BTreeMap;

fn display_kind(kind: &str) -> &str {
    match kind {
        "try" | "simulate" => "run",
        "check" => "test",
        "lint" => "lint",
        other => other,
    }
}

fn format_age(started_at_ms: u64, now_ms: u64) -> String {
    let secs = now_ms.saturating_sub(started_at_ms) / 1000;
    if secs < 60 {
        format!("{secs}s")
    } else if secs < 3600 {
        format!("{}m {}s", secs / 60, secs % 60)
    } else {
        format!("{}h {}m", secs / 3600, (secs % 3600) / 60)
    }
}

pub fn format_jobs_output(slots: &[(String, SlotRecord)], now_ms: u64) -> String {
    if slots.is_empty() {
        return "No local interpreter jobs.\n".to_string();
    }
    let mut lines = Vec::new();
    for (host, rec) in slots {
        let state = rec.state.as_str();
        let kind = display_kind(&rec.kind);
        let alive = if pid_is_alive(rec.pid) {
            "running"
        } else {
            "ended"
        };
        let age = format_age(rec.started_at, now_ms);
        let reqs = if rec.request_ids.is_empty() {
            "none".to_string()
        } else {
            rec.request_ids.join(", ")
        };
        lines.push(format!(
            "{state} {kind}  pid {} ({alive})  age {age}  host {host}  requests: {reqs}",
            rec.pid
        ));
    }
    format!("{}\n", lines.join("\n"))
}

pub fn run_jobs(env: &BTreeMap<String, String>) -> i32 {
    let cwd = std::env::current_dir().ok();
    let state_dir = match resolve_runtime_state_dir(env, cwd.as_deref(), false, true) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!(
                "Local interpreter jobs could not be read: {msg}\n"
            ));
            return code;
        }
    };
    let slots = list_all_slots(&state_dir);
    let out = format_jobs_output(&slots, now_epoch_ms());
    let _ = write_stdout_epipe_safe(&out);
    0
}

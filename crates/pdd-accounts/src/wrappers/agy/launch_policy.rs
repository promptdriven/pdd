// Prompt: prompts/cli/agy-launch-policy.prompt.md

//! Pure `pdd agy` launcher decisions: offline passthrough, warm shared-lease fast path,
//! orphan session sweeping, and explicit resume-ID extraction.

pub(super) const FAST_PATH_WARM_WINDOW_MS: i64 = 60_000;
pub(super) const ORPHAN_METADATA_LESS_GRACE_MS: u64 = 600_000;

pub(super) const OFFLINE_PASSTHROUGH_TOKENS: [&str; 12] = [
    "--version",
    "-v",
    "--help",
    "-h",
    "help",
    "changelog",
    "mcp",
    "plugin",
    "plugins",
    "conversations",
    "agent",
    "agents",
];

pub(super) const INFERENCE_OR_SESSION_FLAGS: [&str; 15] = [
    "-p",
    "--print",
    "--prompt",
    "-i",
    "--prompt-interactive",
    "-m",
    "--model",
    "--conversation",
    "-r",
    "--resume",
    "-c",
    "--continue",
    "--hub",
    "--remote-agent",
    "--remote-control",
];

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct OfflinePassthroughDecision<'a> {
    pub(super) offline_passthrough: bool,
    pub(super) matched_token: Option<&'a str>,
    pub(super) reason: Option<&'static str>,
}

fn token_is_inference_or_session_flag(token: &str) -> bool {
    INFERENCE_OR_SESSION_FLAGS.iter().any(|flag| {
        token == *flag
            || token
                .strip_prefix(flag)
                .is_some_and(|rest| rest.starts_with('='))
    })
}

pub(super) fn classify_agy_offline_passthrough(
    rest_args: &[String],
    has_wrapper_session_flag: bool,
) -> OfflinePassthroughDecision<'_> {
    let Some(first) = rest_args.first().map(String::as_str) else {
        return OfflinePassthroughDecision {
            offline_passthrough: false,
            matched_token: None,
            reason: Some("empty_args"),
        };
    };
    if has_wrapper_session_flag {
        return OfflinePassthroughDecision {
            offline_passthrough: false,
            matched_token: None,
            reason: Some("wrapper_session_flag"),
        };
    }
    if rest_args
        .iter()
        .take_while(|arg| arg.as_str() != "--")
        .any(|arg| token_is_inference_or_session_flag(arg.as_str()))
    {
        return OfflinePassthroughDecision {
            offline_passthrough: false,
            matched_token: None,
            reason: Some("inference_flag_present"),
        };
    }
    if OFFLINE_PASSTHROUGH_TOKENS.contains(&first) {
        return OfflinePassthroughDecision {
            offline_passthrough: true,
            matched_token: Some(first),
            reason: None,
        };
    }
    OfflinePassthroughDecision {
        offline_passthrough: false,
        matched_token: None,
        reason: Some("not_offline_command"),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SharedLeaseFastPath {
    FastReuse,
    ProbeCloud,
    InvalidLocal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct SharedLeaseFastPathDecision {
    pub(super) decision: SharedLeaseFastPath,
    pub(super) reason: &'static str,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct SharedLeaseFastPathInput<'a> {
    pub(super) invalidated: bool,
    pub(super) account_id: Option<&'a str>,
    pub(super) has_live_pids: bool,
    pub(super) remaining_ms: i64,
    pub(super) min_remaining_ms: i64,
    pub(super) heartbeat_age_ms: Option<i64>,
    pub(super) warm_window_ms: i64,
    pub(super) requested_pool: Option<&'a str>,
    pub(super) cached_pool: Option<&'a str>,
    pub(super) cached_gemini_depleted: Option<bool>,
    pub(super) cached_claude_gpt_depleted: Option<bool>,
    pub(super) cached_used_gemini_fallback: bool,
    pub(super) pinned_default_id: Option<&'a str>,
}

fn non_blank(raw: Option<&str>) -> Option<&str> {
    raw.map(str::trim).filter(|s| !s.is_empty())
}

pub(super) fn decide_shared_lease_fast_path(
    input: SharedLeaseFastPathInput<'_>,
) -> SharedLeaseFastPathDecision {
    if input.invalidated || !input.has_live_pids || input.remaining_ms <= input.min_remaining_ms {
        return SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::InvalidLocal,
            reason: "not_reusable_locally",
        };
    }
    let Some(account_id) = non_blank(input.account_id) else {
        return SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::ProbeCloud,
            reason: "missing_account_id",
        };
    };
    if let Some(pin) = non_blank(input.pinned_default_id) {
        if pin != account_id {
            return SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::ProbeCloud,
                reason: "pinned_default_mismatch",
            };
        }
    }
    match input.heartbeat_age_ms {
        Some(age) if age >= 0 && age <= input.warm_window_ms => {}
        _ => {
            return SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::ProbeCloud,
                reason: "heartbeat_stale",
            };
        }
    }
    let Some(cached_pool) = non_blank(input.cached_pool) else {
        return SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::ProbeCloud,
            reason: "missing_cached_pool",
        };
    };
    match non_blank(input.requested_pool) {
        Some("gemini") => {
            if input.cached_gemini_depleted != Some(false) {
                return SharedLeaseFastPathDecision {
                    decision: SharedLeaseFastPath::ProbeCloud,
                    reason: "pool_mismatch",
                };
            }
        }
        Some("claude_gpt") => {
            if cached_pool != "claude_gpt" || input.cached_claude_gpt_depleted != Some(false) {
                return SharedLeaseFastPathDecision {
                    decision: SharedLeaseFastPath::ProbeCloud,
                    reason: "pool_mismatch",
                };
            }
        }
        Some(_) => {
            return SharedLeaseFastPathDecision {
                decision: SharedLeaseFastPath::ProbeCloud,
                reason: "pool_mismatch",
            };
        }
        None => {
            let gemini_ok = input.cached_gemini_depleted == Some(false);
            let fallback_ok = input.cached_used_gemini_fallback
                && input.cached_claude_gpt_depleted == Some(false);
            if !gemini_ok && !fallback_ok {
                return SharedLeaseFastPathDecision {
                    decision: SharedLeaseFastPath::ProbeCloud,
                    reason: "pool_mismatch",
                };
            }
        }
    }
    SharedLeaseFastPathDecision {
        decision: SharedLeaseFastPath::FastReuse,
        reason: "warm_local_match",
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct SessionSweepDecision {
    pub(super) sweep: bool,
    pub(super) reason: &'static str,
}

pub(super) fn should_sweep_session_dir(
    valid_session_name: bool,
    is_current_session: bool,
    is_safe_dir: bool,
    recorded_pids_count: usize,
    any_pid_alive: bool,
    dir_age_ms: Option<u64>,
    grace_window_ms: u64,
) -> SessionSweepDecision {
    if !valid_session_name {
        return SessionSweepDecision {
            sweep: false,
            reason: "invalid_name",
        };
    }
    if is_current_session {
        return SessionSweepDecision {
            sweep: false,
            reason: "current_session",
        };
    }
    if !is_safe_dir {
        return SessionSweepDecision {
            sweep: false,
            reason: "unsafe_dir",
        };
    }
    if recorded_pids_count > 0 {
        if any_pid_alive {
            return SessionSweepDecision {
                sweep: false,
                reason: "pid_alive",
            };
        }
        return SessionSweepDecision {
            sweep: true,
            reason: "dead_recorded_pids",
        };
    }
    if dir_age_ms.is_some_and(|age| age >= grace_window_ms) {
        return SessionSweepDecision {
            sweep: true,
            reason: "stale_metadata_less_orphan",
        };
    }
    SessionSweepDecision {
        sweep: false,
        reason: "within_grace_window",
    }
}

pub(super) fn conversation_id(args: &[String]) -> Option<&str> {
    let mut iter = args.iter().take_while(|arg| arg.as_str() != "--");
    while let Some(arg) = iter.next() {
        if matches!(arg.as_str(), "--conversation" | "--resume" | "-r") {
            if let Some(next) = iter.next() {
                if !next.is_empty() {
                    return Some(next.as_str());
                }
            }
            continue;
        }
        if let Some((name, id)) = arg.split_once('=') {
            if matches!(name, "--conversation" | "--resume" | "-r") && !id.is_empty() {
                return Some(id);
            }
        }
    }
    None
}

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

const AGY_NON_INTERACTIVE_SUBCOMMANDS: [&str; 6] = [
    "acp",
    "models",
    "mic-serve",
    "remote-control",
    "server",
    "install",
];

fn agy_flag_key(token: &str) -> Option<&str> {
    if let Some(rest) = token.strip_prefix("--") {
        (rest.len() > 1).then_some(rest)
    } else if let Some(rest) = token.strip_prefix('-') {
        (!rest.is_empty()).then_some(rest)
    } else {
        None
    }
}

fn is_agy_value_taking_flag(token: &str) -> bool {
    matches!(
        agy_flag_key(token),
        Some(
            "model"
                | "m"
                | "effort"
                | "agent"
                | "mode"
                | "project"
                | "settings"
                | "log-file"
                | "add-dir"
                | "input-format"
                | "output-format"
                | "json-schema"
                | "hub-port"
                | "print-timeout"
                | "i"
                | "prompt-interactive"
                | "conversation"
                | "resume"
                | "r"
        )
    )
}

fn is_agy_print_value_flag(token: &str) -> bool {
    matches!(agy_flag_key(token), Some("p" | "print" | "prompt"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum AgyHerdrResumeMode {
    DisabledEphemeral,
    ExplicitId,
    ContinueWorkspace,
    WatchIndex,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AgyHerdrResumeDecision<'a> {
    pub(super) mode: AgyHerdrResumeMode,
    pub(super) conversation_id: Option<&'a str>,
    pub(super) continue_latest: bool,
}

fn token_is_ephemeral_or_non_interactive_agy(token: &str) -> bool {
    if matches!(
        agy_flag_key(token),
        Some(
            "p" | "print"
                | "prompt"
                | "input-format"
                | "output-format"
                | "print-timeout"
                | "no-session-persistence"
        )
    ) {
        return true;
    }
    if let Some((name, value)) = token.split_once('=') {
        match agy_flag_key(name) {
            Some("p" | "print" | "prompt" | "input-format" | "output-format" | "print-timeout") => {
                return true
            }
            Some("no-session-persistence") if value != "false" => return true,
            _ => {}
        }
    }
    false
}

pub(super) fn classify_agy_herdr_resume(args: &[String]) -> AgyHerdrResumeDecision<'_> {
    let mut saw_continue = false;
    let mut saw_positional = false;
    let mut i = 0usize;
    while i < args.len() {
        let token = args[i].as_str();
        if token == "--" {
            break;
        }
        if token_is_ephemeral_or_non_interactive_agy(token) {
            return AgyHerdrResumeDecision {
                mode: AgyHerdrResumeMode::DisabledEphemeral,
                conversation_id: None,
                continue_latest: false,
            };
        }
        if matches!(agy_flag_key(token), Some("continue" | "c")) {
            saw_continue = true;
            i += 1;
            continue;
        }
        if let Some((name, val)) = token.split_once('=') {
            if matches!(agy_flag_key(name), Some("continue" | "c")) {
                if val == "true" {
                    saw_continue = true;
                } else if val == "false" {
                    saw_continue = false;
                }
                i += 1;
                continue;
            }
        }
        if is_agy_value_taking_flag(token) {
            if let Some(next) = args.get(i + 1).map(String::as_str) {
                if next == "--" {
                    break;
                }
                i += 2;
                continue;
            }
        }
        if !saw_positional && !token.starts_with('-') {
            saw_positional = true;
            if AGY_NON_INTERACTIVE_SUBCOMMANDS.contains(&token) {
                return AgyHerdrResumeDecision {
                    mode: AgyHerdrResumeMode::DisabledEphemeral,
                    conversation_id: None,
                    continue_latest: false,
                };
            }
        }
        i += 1;
    }

    if let Some(id) = conversation_id(args) {
        return AgyHerdrResumeDecision {
            mode: AgyHerdrResumeMode::ExplicitId,
            conversation_id: Some(id),
            continue_latest: false,
        };
    }
    if saw_continue {
        return AgyHerdrResumeDecision {
            mode: AgyHerdrResumeMode::ContinueWorkspace,
            conversation_id: None,
            continue_latest: true,
        };
    }
    AgyHerdrResumeDecision {
        mode: AgyHerdrResumeMode::WatchIndex,
        conversation_id: None,
        continue_latest: false,
    }
}

pub(super) fn conversation_id(args: &[String]) -> Option<&str> {
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--" {
            break;
        }
        if matches!(agy_flag_key(arg), Some("conversation" | "resume" | "r")) {
            if let Some(next) = args.get(i + 1).map(String::as_str) {
                if next == "--" {
                    break;
                }
                if !next.is_empty() {
                    return Some(next);
                }
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if let Some((name, id)) = arg.split_once('=') {
            if matches!(agy_flag_key(name), Some("conversation" | "resume" | "r")) && !id.is_empty()
            {
                return Some(id);
            }
            i += 1;
            continue;
        }
        if is_agy_value_taking_flag(arg) || is_agy_print_value_flag(arg) {
            if let Some(next) = args.get(i + 1).map(String::as_str) {
                if next == "--" {
                    break;
                }
                i += 2;
                continue;
            }
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sv(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn classify_agy_herdr_resume_excludes_ephemeral_and_recognizes_continue() {
        for args in [
            sv(&["-p", "hello"]),
            sv(&["-p=hello"]),
            sv(&["--print", "hello"]),
            sv(&["--print=hello"]),
            sv(&["--prompt", "hello"]),
            sv(&["--prompt=hello"]),
            sv(&["--no-session-persistence"]),
            sv(&["--no-session-persistence=true"]),
            sv(&["--conversation", "conv-1", "-p", "hello"]),
            sv(&["--continue", "--no-session-persistence"]),
            sv(&["--input-format", "text", "--output-format", "stream-json"]),
            sv(&["--output-format=json"]),
            sv(&["--print-timeout", "30s"]),
            sv(&["--no-session-persistence=FALSE"]),
            sv(&["-print", "summarize"]),
            sv(&["-prompt=summarize"]),
            sv(&["-input-format", "text"]),
            sv(&["-output-format=json"]),
            sv(&["-print-timeout=10s"]),
            sv(&["-no-session-persistence"]),
            sv(&["acp"]),
            sv(&["models"]),
            sv(&["mic-serve"]),
            sv(&["remote-control", "status"]),
            sv(&["server", "status"]),
            sv(&["install"]),
            sv(&["--model", "gemini", "acp"]),
            sv(&["-model", "gemini", "models"]),
        ] {
            let d = classify_agy_herdr_resume(&args);
            assert_eq!(d.mode, AgyHerdrResumeMode::DisabledEphemeral, "{args:?}");
            assert_eq!(d.conversation_id, None);
            assert!(!d.continue_latest);
        }

        for args in [
            sv(&["--continue"]),
            sv(&["-continue"]),
            sv(&["-c"]),
            sv(&["--continue=true"]),
            sv(&["-continue=true"]),
            sv(&["-c=true"]),
            sv(&["--continue=false", "--continue=true"]),
            sv(&["--model", "gemini", "-c"]),
            sv(&["-model", "gemini", "-continue"]),
        ] {
            let d = classify_agy_herdr_resume(&args);
            assert_eq!(d.mode, AgyHerdrResumeMode::ContinueWorkspace, "{args:?}");
            assert_eq!(d.conversation_id, None);
            assert!(d.continue_latest);
        }

        let explicit_args = sv(&["--continue", "-r", "conv-7"]);
        let explicit = classify_agy_herdr_resume(&explicit_args);
        assert_eq!(explicit.mode, AgyHerdrResumeMode::ExplicitId);
        assert_eq!(explicit.conversation_id, Some("conv-7"));
        assert!(!explicit.continue_latest);
        let single_dash_resume_args = sv(&["-resume", "conv-8"]);
        let single_dash_resume = classify_agy_herdr_resume(&single_dash_resume_args);
        assert_eq!(single_dash_resume.mode, AgyHerdrResumeMode::ExplicitId);
        assert_eq!(single_dash_resume.conversation_id, Some("conv-8"));
        let single_dash_conv_args = sv(&["-conversation=conv-9"]);
        let single_dash_conv = classify_agy_herdr_resume(&single_dash_conv_args);
        assert_eq!(single_dash_conv.mode, AgyHerdrResumeMode::ExplicitId);
        assert_eq!(single_dash_conv.conversation_id, Some("conv-9"));

        for args in [
            sv(&[]),
            sv(&["-i", "-p"]),
            sv(&["--model", "-c"]),
            sv(&["--c"]),
            sv(&["--p", "hi"]),
            sv(&["--r", "conv-7"]),
            sv(&["--continue=false"]),
            sv(&["--continue", "--continue=false"]),
            sv(&["--no-session-persistence=false"]),
            sv(&["--", "-p", "--continue"]),
            sv(&["-i", "acp"]),
            sv(&["--", "acp"]),
        ] {
            let d = classify_agy_herdr_resume(&args);
            assert_eq!(d.mode, AgyHerdrResumeMode::WatchIndex, "{args:?}");
            assert_eq!(d.conversation_id, None);
            assert!(!d.continue_latest);
        }
    }
}

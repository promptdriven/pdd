//! Provider validation, cross-family reviewer selection, invocation builder,
//! NDJSON/JSON output parsing, and bounded subprocess execution matching
//! `src/autopilot/providers.mjs`.

use crate::redaction::{redact_json_line, redact_outbound, register_env_secrets};
use crate::workflow::{normalize_exe, unwrap_env_argv, ProviderConfig, WorkflowConfig};
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow, set_unix_mode};
use pdd_infra::subprocess::signal_process_group;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};
use uuid::Uuid;

const DEFAULT_TIMEOUT_MS: u64 = 120_000;
const DEFAULT_MAX_BYTES: usize = 8 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderError {
    pub message: String,
    pub code: String,
}

impl ProviderError {
    pub fn new(message: impl Into<String>, code: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            code: code.into(),
        }
    }
}

impl std::fmt::Display for ProviderError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for ProviderError {}

#[derive(Debug, Clone)]
pub struct ReviewerSelection {
    pub reviewer_name: String,
    pub provider: ProviderConfig,
    pub cross_family: bool,
    pub reason: String,
}

#[derive(Debug, Clone)]
pub struct ProviderInvocation {
    pub bin: String,
    pub args: Vec<String>,
    pub stdin_text: String,
    pub prompt_file_to_cleanup: Option<PathBuf>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq)]
pub struct ProviderUsage {
    pub input_tokens: Option<f64>,
    pub output_tokens: Option<f64>,
    pub thinking_tokens: Option<f64>,
    pub cache_read_tokens: Option<f64>,
    pub total_tokens: Option<f64>,
    pub cost_usd: Option<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ParsedProviderOutput {
    pub ok: bool,
    pub text: String,
    pub json: Option<Value>,
    pub status: String,
    pub conversation_id: Option<String>,
    pub num_turns: Option<i64>,
    pub usage: Option<ProviderUsage>,
    pub denied_actions: Vec<Value>,
    pub warnings: Vec<String>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ProviderRunResult {
    pub ok: bool,
    pub text: String,
    pub json: Option<Value>,
    pub status: String,
    pub conversation_id: Option<String>,
    pub num_turns: Option<i64>,
    pub usage: Option<ProviderUsage>,
    pub denied_actions: Vec<Value>,
    pub warnings: Vec<String>,
    pub error: Option<String>,
    pub provider: String,
    pub family: Option<String>,
    pub exit_code: Option<i32>,
    pub exit_signal: Option<String>,
    pub timed_out: bool,
    pub aborted: bool,
    pub output_limit_exceeded: bool,
    pub duration_ms: u64,
    pub stdout: String,
    pub stderr: String,
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

fn known_kind(name: &str) -> Option<&'static str> {
    match name {
        "codex" | "pdd-codex" => Some("codex"),
        "claude" | "pdd-claude" => Some("claude"),
        "agy" | "pdd-agy" => Some("agy"),
        "gemini" => Some("gemini"),
        _ => None,
    }
}

pub(crate) fn is_shipped_wrapper(exe: &str) -> bool {
    matches!(
        normalize_exe(exe).as_str(),
        "pdd-codex" | "pdd-claude" | "pdd-agy"
    )
}

pub(crate) fn builtin_family(name: &str) -> Option<&'static str> {
    match known_kind(name)? {
        "codex" => Some("openai"),
        "claude" => Some("anthropic"),
        "agy" | "gemini" => Some("google"),
        _ => None,
    }
}

fn provider_kind(name: &str, exe: &str) -> Option<&'static str> {
    known_kind(&name.trim().to_ascii_lowercase()).or_else(|| known_kind(exe))
}

fn is_agy(name: &str, exe: &str) -> bool {
    provider_kind(name, exe) == Some("agy")
}

fn valid_launcher(command: &str) -> bool {
    !command.is_empty()
        && !has_ctrl(command)
        && !command.contains("{prompt_file}")
        && (Path::new(command).is_absolute()
            || (!command.starts_with('-')
                && !command.contains(['/', '\\'])
                && !command.chars().any(char::is_whitespace)))
}

fn plan_no_effect_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)--mode\s+plan\s+has\s+no\s+effect").expect("re"))
}

fn splice_flags(argv: &[String], flags: &[String], cmd_start: usize) -> Vec<String> {
    let search_from = (cmd_start + 1).min(argv.len());
    let pos = argv[search_from..]
        .iter()
        .position(|a| a == "--")
        .map(|off| search_from + off)
        .unwrap_or_else(|| {
            if argv.len() > cmd_start + 1 && argv.last().map(String::as_str) == Some("-") {
                argv.len() - 1
            } else {
                argv.len()
            }
        });
    let mut out = Vec::with_capacity(argv.len() + flags.len());
    out.extend_from_slice(&argv[..pos]);
    out.extend_from_slice(flags);
    out.extend_from_slice(&argv[pos..]);
    out
}

pub fn assert_valid_provider_command(
    provider_name: &str,
    argv: &[String],
) -> Result<Vec<String>, ProviderError> {
    if argv.is_empty() {
        return Err(ProviderError::new(
            "provider command must be a non-empty string array",
            "invalid_provider_command",
        ));
    }
    for (i, a) in argv.iter().enumerate() {
        if has_ctrl(a) {
            return Err(ProviderError::new(
                format!("provider command arg[{i}] is invalid"),
                "invalid_provider_command",
            ));
        }
        if i == 0
            && (a.is_empty()
                || a.contains("{prompt_file}")
                || (!Path::new(a).is_absolute() && a.chars().any(char::is_whitespace)))
        {
            return Err(ProviderError::new(
                "provider executable argv[0] is invalid",
                "invalid_provider_command",
            ));
        }
    }
    let unwrapped = unwrap_env_argv(argv, None)
        .map_err(|e| ProviderError::new(e.message, "invalid_provider_command"))?;
    if unwrapped.exe.is_empty()
        || unwrapped
            .effective_argv
            .first()
            .is_some_and(|a| a.contains("{prompt_file}"))
    {
        return Err(ProviderError::new(
            "provider executable is missing or invalid",
            "invalid_provider_command",
        ));
    }
    if is_agy(provider_name, &unwrapped.exe) {
        let lo: Vec<String> = unwrapped
            .effective_argv
            .iter()
            .map(|a| a.to_ascii_lowercase())
            .collect();
        let has_plan = lo.iter().enumerate().any(|(i, a)| {
            a == "--mode=plan"
                || (a == "--mode" && lo.get(i + 1).map(String::as_str) == Some("plan"))
        });
        let has_disable = lo
            .iter()
            .any(|a| a == "--disable-slash-commands" || a.starts_with("--disable-slash-commands="));
        if has_plan && has_disable {
            return Err(ProviderError::new(
                "agy must never combine \"--mode plan\" with \"--disable-slash-commands\"",
                "forbidden_agy_flags",
            ));
        }
    }
    Ok(argv.to_vec())
}

pub fn select_reviewer_provider(
    config: &WorkflowConfig,
    builder_name: Option<&str>,
    mode_override: Option<&str>,
    allow_same_override: Option<bool>,
    available_providers: Option<&[String]>,
) -> Result<ReviewerSelection, ProviderError> {
    let mode = mode_override.unwrap_or(&config.mode);
    if mode != "observe" && mode != "auto" {
        return Err(ProviderError::new(
            "mode must be \"observe\" or \"auto\"",
            "invalid_mode",
        ));
    }
    let allow_same = allow_same_override.unwrap_or(config.allow_same_family_in_observe);
    let builder_key = builder_name.unwrap_or(&config.providers.default);
    let Some(builder) = config.providers.entries.get(builder_key) else {
        return Err(ProviderError::new(
            "builder provider is missing or lacks family",
            "invalid_builder",
        ));
    };
    let builder_fam = builtin_family(builder_key)
        .unwrap_or(&builder.family)
        .trim()
        .to_ascii_lowercase();
    if builder_fam.is_empty() {
        return Err(ProviderError::new(
            "builder provider is missing or lacks family",
            "invalid_builder",
        ));
    }

    let avail_list: Vec<String> = match available_providers {
        Some(list) => {
            let mut seen = BTreeSet::new();
            let mut out = Vec::new();
            for item in list {
                if config.providers.entries.contains_key(item) && seen.insert(item.clone()) {
                    out.push(item.clone());
                }
            }
            out
        }
        None => config.providers.entries.keys().cloned().collect(),
    };
    let configured = config.providers.reviewer.trim();
    let mut candidates = avail_list.iter().map(String::as_str).filter_map(|name| {
        let provider = &config.providers.entries[name];
        let family = builtin_family(name).unwrap_or(&provider.family).trim();
        (!family.is_empty()).then_some((name, provider, !family.eq_ignore_ascii_case(&builder_fam)))
    });
    let preferred = candidates.clone().find(|(name, _, _)| *name == configured);
    let alternate = preferred
        .filter(|(_, _, cross)| *cross)
        .or_else(|| candidates.clone().find(|(_, _, cross)| *cross));
    let allowed = if mode == "auto" {
        !config.require_cross_family_in_auto
    } else {
        allow_same || avail_list.len() == 1
    };
    let selected = alternate.or_else(|| {
        allowed
            .then(|| {
                preferred
                    .or_else(|| candidates.clone().find(|(name, _, _)| *name == builder_key))
                    .or_else(|| candidates.next())
            })
            .flatten()
    });
    let Some((name, provider, cross_family)) = selected else {
        return Err(if avail_list.is_empty() {
            ProviderError::new("no available reviewer provider", "reviewer_unavailable")
        } else {
            ProviderError::new(
                "cross-family reviewer is required",
                "cross_family_reviewer_required",
            )
        });
    };
    let reason = match (cross_family, name == configured, mode) {
        (true, true, _) => "configured-cross-family",
        (true, false, _) => "auto-cross-family",
        (false, _, "auto") => "auto-single-cli-override",
        (false, _, _) if allow_same => "observe-same-family-allowed",
        (false, _, _) => "observe-single-provider",
    };
    let mut provider = provider.clone();
    if let Some(family) = builtin_family(name) {
        provider.family = family.into();
    }
    Ok(ReviewerSelection {
        reviewer_name: name.to_owned(),
        provider,
        cross_family,
        reason: reason.into(),
    })
}

impl ReviewerSelection {
    pub(crate) fn description(&self, configured: &str) -> String {
        let reason = match self.reason.as_str() {
            "configured-cross-family" => "configured reviewer is from a different family".into(),
            "auto-cross-family" if !configured.is_empty() => {
                format!("a different family took priority over {configured}. The selected CLI uses its own model and effort settings")
            }
            "auto-cross-family" => "a different family was available".into(),
            "auto-single-cli-override" => {
                "auto mode allows same-family review by configuration".into()
            }
            _ => "observe mode allows a fresh same-family review".into(),
        };
        format!("Reviewer {} selected because {reason}.", self.reviewer_name)
    }
}

pub struct BuildInvocationOptions<'a> {
    pub provider_name: &'a str,
    pub provider_config: &'a ProviderConfig,
    pub read_only: bool,
    pub prompt: &'a str,
    pub prompt_file_path: Option<&'a Path>,
    pub temp_dir: Option<&'a Path>,
    pub model_override: Option<&'a str>,
    pub command_override: Option<&'a str>,
    pub log_file_path: Option<&'a str>,
    pub extra_args: &'a [String],
}

pub fn build_provider_invocation(
    opts: &BuildInvocationOptions<'_>,
) -> Result<ProviderInvocation, ProviderError> {
    build_stage_invocation(opts, None).map(|(inv, _)| inv)
}

fn has_provider_flag(args: &[String], flag: &str) -> bool {
    args.iter()
        .take_while(|arg| arg.as_str() != "--")
        .any(|arg| arg == flag || arg.strip_prefix(flag).is_some_and(|s| s.starts_with('=')))
}

pub(crate) fn build_stage_invocation(
    opts: &BuildInvocationOptions<'_>,
    effort: Option<&str>,
) -> Result<(ProviderInvocation, bool), ProviderError> {
    let base_argv = if opts.read_only {
        &opts.provider_config.read_only_cmd
    } else {
        &opts.provider_config.cmd
    };
    let mut argv = assert_valid_provider_command(opts.provider_name, base_argv)?;
    if let Some(command) = opts.command_override {
        if !valid_launcher(command) {
            return Err(ProviderError::new(
                "Invalid provider launcher",
                "invalid_provider_command",
            ));
        }
        argv = unwrap_env_argv(&argv, None)
            .map_err(|e| ProviderError::new(e.message, "invalid_provider_command"))?
            .effective_argv;
        argv[0] = command.to_owned();
    }
    let unwrapped = unwrap_env_argv(&argv, None)
        .map_err(|e| ProviderError::new(e.message, "invalid_provider_command"))?;
    let cmd_start = unwrapped.cmd_start;
    let kind = provider_kind(opts.provider_name, &unwrapped.exe);
    let rest = &unwrapped.effective_argv[1..];
    let has_flag = |flag| has_provider_flag(rest, flag);
    let (blank, resume): (Option<&str>, &[&str]) = match kind {
        Some("claude") => (
            Some("--no-session-persistence"),
            &[
                "--continue",
                "-c",
                "--resume",
                "-r",
                "--session-id",
                "--fork-session",
            ],
        ),
        Some("codex") => (Some("--ephemeral"), &["resume", "fork"]),
        Some("agy") => (
            None,
            &["--continue", "-c", "--conversation", "--resume", "-r"],
        ),
        Some("gemini") => (None, &["--resume", "-r", "--session-file"]),
        _ => (None, &[]),
    };
    let blank = blank.filter(|flag| opts.read_only && !has_flag(flag));
    let effort_flags = effort
        .filter(|s| matches!(*s, "low" | "medium" | "high" | "xhigh"))
        .and_then(|effort| match kind {
            Some("codex")
                if !rest
                    .iter()
                    .any(|arg| arg.contains("model_reasoning_effort")) =>
            {
                Some(["-c".into(), format!("model_reasoning_effort={effort}")])
            }
            Some("claude" | "agy") if !has_flag("--effort") => {
                let mapped = if kind == Some("claude") && effort == "xhigh" {
                    "high"
                } else {
                    effort
                };
                Some(["--effort".into(), mapped.into()])
            }
            _ => None,
        });
    if let Some(flag) = blank {
        argv = splice_flags(&argv, &[flag.into()], cmd_start);
    }
    let injected_effort = effort_flags.is_some();
    if let Some(flags) = effort_flags {
        argv = splice_flags(&argv, &flags, cmd_start);
    }
    if opts.prompt.trim().is_empty() {
        return Err(ProviderError::new(
            "prompt must be a non-empty string",
            "empty_prompt",
        ));
    }
    let prompt_via = opts.provider_config.prompt_via.as_str();
    if prompt_via != "stdin" && prompt_via != "file" {
        return Err(ProviderError::new(
            "prompt_via must be \"stdin\" or \"file\"",
            "invalid_provider_command",
        ));
    }
    let model = opts
        .model_override
        .filter(|s| !s.is_empty())
        .unwrap_or(&opts.provider_config.model);
    if !model.is_empty() {
        if has_ctrl(model) || model.trim().is_empty() || model.starts_with('-') {
            return Err(ProviderError::new(
                "invalid provider model",
                "invalid_provider_command",
            ));
        }
        let has_model = argv[(cmd_start + 1).min(argv.len())..]
            .iter()
            .any(|a| a == "--model" || a == "-m" || a.starts_with("--model="));
        if !has_model {
            argv = splice_flags(
                &argv,
                &["--model".to_string(), model.to_string()],
                cmd_start,
            );
        }
    }
    if let Some(log_file) = opts.log_file_path.filter(|s| !s.is_empty()) {
        if has_ctrl(log_file) || log_file.starts_with('-') {
            return Err(ProviderError::new(
                "invalid logFilePath",
                "invalid_provider_command",
            ));
        }
        if is_agy(opts.provider_name, &unwrapped.exe)
            && !argv[(cmd_start + 1).min(argv.len())..]
                .iter()
                .any(|a| a == "--log-file" || a.starts_with("--log-file="))
        {
            argv = splice_flags(
                &argv,
                &["--log-file".to_string(), log_file.to_string()],
                cmd_start,
            );
        }
    }
    if !opts.extra_args.is_empty() {
        if opts.extra_args.iter().any(|a| has_ctrl(a)) {
            return Err(ProviderError::new(
                "extraArgs must be a control-free string array",
                "invalid_provider_command",
            ));
        }
        argv = splice_flags(&argv, opts.extra_args, cmd_start);
    }
    if opts.read_only && !resume.is_empty() {
        let effective = unwrap_env_argv(&argv, None)
            .map_err(|e| ProviderError::new(e.message, "invalid_provider_command"))?;
        if resume
            .iter()
            .any(|flag| has_provider_flag(&effective.effective_argv[1..], flag))
        {
            return Err(ProviderError::new(
                "read-only provider command must start a fresh session",
                "invalid_provider_command",
            ));
        }
    }
    if prompt_via == "stdin" {
        let fin = assert_valid_provider_command(opts.provider_name, &argv)?;
        return Ok((
            ProviderInvocation {
                bin: fin[0].clone(),
                args: fin[1..].to_vec(),
                stdin_text: opts.prompt.to_string(),
                prompt_file_to_cleanup: None,
            },
            injected_effort,
        ));
    }
    if !argv[1..].iter().any(|a| a.contains("{prompt_file}")) {
        return Err(ProviderError::new(
            "prompt_via \"file\" requires \"{prompt_file}\" in argv[1..]",
            "invalid_provider_command",
        ));
    }
    let explicit = opts.prompt_file_path.is_some();
    let target = match opts.prompt_file_path {
        Some(p) => p.to_path_buf(),
        None => {
            let base_dir = opts
                .temp_dir
                .map(Path::to_path_buf)
                .unwrap_or_else(std::env::temp_dir);
            base_dir.join(format!("pdd-prompt-{}.txt", Uuid::new_v4().simple()))
        }
    };
    let target_str = target.to_string_lossy().into_owned();
    if target_str.is_empty() || has_ctrl(&target_str) {
        return Err(ProviderError::new(
            "invalid promptFilePath",
            "invalid_provider_command",
        ));
    }
    let mut oo = OpenOptions::new();
    oo.write(true);
    open_options_mode(&mut oo, 0o600);
    open_options_nofollow(&mut oo);
    if explicit {
        oo.create(true).truncate(true);
    } else {
        oo.create_new(true);
    }
    let mut file = oo
        .open(&target)
        .map_err(|e| ProviderError::new(format!("open prompt file: {e}"), "io_error"))?;
    file.write_all(opts.prompt.as_bytes())
        .map_err(|e| ProviderError::new(format!("write prompt file: {e}"), "io_error"))?;
    drop(file);
    let _ = set_unix_mode(&target, 0o600);

    let mut replaced = vec![argv[0].clone()];
    for a in &argv[1..] {
        replaced.push(a.replace("{prompt_file}", &target_str));
    }
    match assert_valid_provider_command(opts.provider_name, &replaced) {
        Ok(fin) => Ok((
            ProviderInvocation {
                bin: fin[0].clone(),
                args: fin[1..].to_vec(),
                stdin_text: String::new(),
                prompt_file_to_cleanup: Some(target),
            },
            injected_effort,
        )),
        Err(err) => {
            let _ = fs::remove_file(&target);
            Err(err)
        }
    }
}

fn try_parse_json_obj(s: &str) -> Option<Value> {
    if !s.starts_with('{') || !s.ends_with('}') {
        return None;
    }
    serde_json::from_str::<Value>(s)
        .ok()
        .filter(Value::is_object)
}

pub fn extract_last_json_object(text: &str) -> Option<Value> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(obj) = try_parse_json_obj(trimmed) {
        return Some(obj);
    }
    let bytes = text.as_bytes();
    let last_close = text.rfind('}')?;
    let mut spans: Vec<(usize, usize, Option<usize>)> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    let mut in_str = false;
    let mut esc = false;
    for (i, &b) in bytes.iter().enumerate().take(last_close + 1) {
        if in_str {
            if b == b'\n' || b == b'\r' {
                in_str = false;
                esc = false;
            } else if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
        } else if b == b'"' {
            in_str = true;
        } else if b == b'{' {
            stack.push(i);
        } else if b == b'}' {
            if let Some(a) = stack.pop() {
                spans.push((a, i, stack.last().copied()));
            }
        }
    }
    for &(a, b, parent) in spans.iter().rev().take(64) {
        if let Some(slice) = text.get(a..=b) {
            if let Some(obj) = try_parse_json_obj(slice) {
                if let Some(p) = parent {
                    let prefix = &text[p..a];
                    if prefix.contains(':')
                        && (prefix.trim_end().ends_with(':')
                            || prefix.trim_end().ends_with('[')
                            || prefix.trim_end().ends_with(','))
                    {
                        return None;
                    }
                }
                return Some(obj);
            }
        }
    }
    None
}

fn num_f64(v: Option<&Value>) -> Option<f64> {
    v.and_then(Value::as_f64).filter(|f| f.is_finite())
}

fn normalize_usage(u: Option<&Value>, cost_override: Option<f64>) -> Option<ProviderUsage> {
    let obj = u.and_then(Value::as_object);
    if obj.is_none() && cost_override.is_none() {
        return None;
    }
    let get = |keys: &[&str]| -> Option<f64> {
        let m = obj?;
        for k in keys {
            if let Some(n) = num_f64(m.get(*k)) {
                return Some(n);
            }
        }
        None
    };
    let out = ProviderUsage {
        input_tokens: get(&["input_tokens", "prompt_tokens", "input", "prompt"]),
        output_tokens: get(&["output_tokens", "completion_tokens", "output", "candidates"]),
        thinking_tokens: get(&["thinking_tokens", "reasoning_output_tokens", "thoughts"]),
        cache_read_tokens: get(&[
            "cache_read_tokens",
            "cache_read_input_tokens",
            "cached_input_tokens",
            "cached",
        ]),
        total_tokens: get(&["total_tokens", "total"]),
        cost_usd: cost_override.or_else(|| get(&["cost_usd", "total_cost_usd"])),
    };
    let any = out.input_tokens.is_some()
        || out.output_tokens.is_some()
        || out.thinking_tokens.is_some()
        || out.cache_read_tokens.is_some()
        || out.total_tokens.is_some()
        || out.cost_usd.is_some();
    any.then_some(out)
}

fn add_usage(acc: Option<ProviderUsage>, u: Option<&Value>) -> Option<ProviderUsage> {
    let n = normalize_usage(u, None)?;
    let Some(a) = acc else {
        return Some(n);
    };
    let sum = |x: Option<f64>, y: Option<f64>| match (x, y) {
        (None, None) => None,
        _ => Some(x.unwrap_or(0.0) + y.unwrap_or(0.0)),
    };
    Some(ProviderUsage {
        input_tokens: sum(a.input_tokens, n.input_tokens),
        output_tokens: sum(a.output_tokens, n.output_tokens),
        thinking_tokens: sum(a.thinking_tokens, n.thinking_tokens),
        cache_read_tokens: sum(a.cache_read_tokens, n.cache_read_tokens),
        total_tokens: sum(a.total_tokens, n.total_tokens),
        cost_usd: sum(a.cost_usd, n.cost_usd),
    })
}

fn is_ok_status_str(s: &str) -> bool {
    matches!(
        s.to_ascii_lowercase().as_str(),
        "success" | "ok" | "completed"
    )
}

pub fn parse_provider_output(
    provider_name: &str,
    provider_exe_or_argv: Option<&str>,
    stdout: &str,
    stderr: &str,
    exit_code: Option<i32>,
) -> ParsedProviderOutput {
    let prov = provider_name.trim().to_ascii_lowercase();
    let prov_exe = provider_exe_or_argv
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(normalize_exe)
        .unwrap_or_default();
    let mut warnings = Vec::new();
    let mut denied_actions: Vec<Value> = Vec::new();
    let mut msg_parts: Vec<String> = Vec::new();
    let plan_warn = plan_no_effect_re().is_match(stderr);
    let mut agy_prov = is_agy(&prov, &prov_exe);
    let mut plan_ignored = false;
    let mut conversation_id: Option<String> = None;
    let mut status = if exit_code == Some(0) {
        "ok".to_string()
    } else {
        "error".to_string()
    };
    let mut result_text: Option<String> = None;
    let mut delta_text = String::new();
    let mut num_turns: Option<i64> = None;
    let mut usage: Option<ProviderUsage> = None;
    let mut fallback_usage: Option<ProviderUsage> = None;
    let mut structured_json: Option<Value> = None;
    let mut frame_error: Option<String> = None;
    let mut recognized = false;
    let mut malformed_lines = 0usize;
    let mut saw_result = false;

    if plan_warn {
        let line = stderr
            .lines()
            .find(|l| plan_no_effect_re().is_match(l))
            .unwrap_or("--mode plan has no effect")
            .trim();
        warnings.push(redact_outbound(line, &[]));
    }

    let trimmed_out = stdout.trim();
    let single = try_parse_json_obj(trimmed_out);
    let mut frames: Vec<Map<String, Value>> = Vec::new();
    if let Some(Value::Object(ref m)) = single {
        frames.push(m.clone());
    } else {
        for line in stdout.lines() {
            let t = line.trim();
            if t.is_empty() {
                continue;
            }
            if let Some(Value::Object(m)) = try_parse_json_obj(t) {
                frames.push(m);
            } else if t.starts_with('{') || t.starts_with('[') {
                malformed_lines += 1;
            }
        }
    }

    for f in &frames {
        let event = f.get("event").and_then(Value::as_str);
        if event == Some("init") {
            recognized = true;
            agy_prov = true;
            if let Some(cid) = f
                .get("conversation_id")
                .or_else(|| f.get("init").and_then(|v| v.get("conversation_id")))
                .and_then(Value::as_str)
            {
                conversation_id = Some(cid.to_string());
            }
            continue;
        }
        if event == Some("step_update") {
            recognized = true;
            agy_prov = true;
            let su = f.get("step_update").and_then(Value::as_object).unwrap_or(f);
            if let Some(cid) = su.get("conversation_id").and_then(Value::as_str) {
                conversation_id = Some(cid.to_string());
            }
            if su.get("step_type").and_then(Value::as_str) == Some("agent_response") {
                if let Some(delta) = su.get("text_delta").and_then(Value::as_str) {
                    delta_text.push_str(delta);
                }
            }
            if let Some(u) = normalize_usage(su.get("usage"), None) {
                fallback_usage = Some(u);
            }
            continue;
        }
        if event == Some("result")
            || (agy_prov
                && (f.contains_key("denied_actions")
                    || f.contains_key("num_turns")
                    || (f.contains_key("status") && f.contains_key("response"))))
        {
            recognized = true;
            saw_result = true;
            let r = if event == Some("result") {
                f.get("result").and_then(Value::as_object).unwrap_or(f)
            } else {
                f
            };
            if let Some(cid) = r
                .get("conversation_id")
                .or_else(|| f.get("conversation_id"))
                .and_then(Value::as_str)
            {
                conversation_id = Some(cid.to_string());
            }
            if let Some(st) = r.get("status").and_then(Value::as_str) {
                status = st.to_string();
            }
            if let Some(resp) = r.get("response").and_then(Value::as_str) {
                result_text = Some(resp.to_string());
            }
            if let Some(nt) = r.get("num_turns").and_then(Value::as_i64) {
                num_turns = Some(nt);
            }
            if let Some(u) = normalize_usage(r.get("usage"), None) {
                usage = Some(u);
            }
            if let Some(arr) = r.get("denied_actions").and_then(Value::as_array) {
                denied_actions.extend(arr.iter().cloned());
            }
            if let Some(err) = r
                .get("error")
                .filter(|v| !v.is_null() && **v != Value::Bool(false))
            {
                frame_error = Some(match err {
                    Value::String(s) => s.clone(),
                    Value::Object(m) => m
                        .get("message")
                        .and_then(Value::as_str)
                        .map(str::to_string)
                        .unwrap_or_else(|| err.to_string()),
                    _ => err.to_string(),
                });
            }
            if let Some(st) = r.get("status").and_then(Value::as_str) {
                if !is_ok_status_str(st) && frame_error.is_none() {
                    frame_error = Some(format!("provider status: {st}"));
                }
            }
            continue;
        }
        let ftype = f.get("type").and_then(Value::as_str);
        if ftype == Some("thread.started") {
            recognized = true;
            if let Some(tid) = f.get("thread_id").and_then(Value::as_str) {
                conversation_id = Some(tid.to_string());
            }
            continue;
        }
        if ftype == Some("item.completed")
            && f.get("item")
                .and_then(|v| v.get("type"))
                .and_then(Value::as_str)
                == Some("agent_message")
        {
            recognized = true;
            let item = &f["item"];
            let t = if let Some(s) = item.get("text").and_then(Value::as_str) {
                s.to_string()
            } else if let Some(arr) = item.get("content").and_then(Value::as_array) {
                arr.iter()
                    .filter_map(|c| c.get("text").and_then(Value::as_str))
                    .collect::<String>()
            } else {
                String::new()
            };
            if !t.is_empty() {
                msg_parts.push(t);
            }
            continue;
        }
        if ftype == Some("turn.completed") {
            recognized = true;
            num_turns = Some(num_turns.unwrap_or(0) + 1);
            usage = add_usage(usage, f.get("usage"));
            continue;
        }
        if ftype == Some("turn.failed") || ftype == Some("error") {
            recognized = true;
            status = "error".to_string();
            frame_error = Some(
                f.get("error")
                    .and_then(|e| e.get("message"))
                    .and_then(Value::as_str)
                    .or_else(|| f.get("message").and_then(Value::as_str))
                    .unwrap_or("provider turn failed")
                    .to_string(),
            );
            continue;
        }
        if ftype == Some("system") && f.get("subtype").and_then(Value::as_str) == Some("init") {
            recognized = true;
            if let Some(sid) = f.get("session_id").and_then(Value::as_str) {
                conversation_id = Some(sid.to_string());
            }
            continue;
        }
        if ftype == Some("assistant") {
            recognized = true;
            let c = f
                .get("message")
                .and_then(|m| m.get("content"))
                .or_else(|| f.get("content"));
            let t = match c {
                Some(Value::String(s)) => s.clone(),
                Some(Value::Array(arr)) => arr
                    .iter()
                    .filter_map(|p| p.get("text").and_then(Value::as_str))
                    .collect::<String>(),
                _ => String::new(),
            };
            if !t.is_empty() {
                msg_parts.push(t);
            }
            continue;
        }
        if ftype == Some("init") {
            if let Some(sid) = f.get("session_id").and_then(Value::as_str) {
                recognized = true;
                conversation_id = Some(sid.to_string());
                continue;
            }
        }
        if f.get("role").and_then(Value::as_str) == Some("assistant") {
            if let Some(content) = f.get("content").and_then(Value::as_str) {
                recognized = true;
                if f.get("delta").and_then(Value::as_bool) == Some(true) {
                    delta_text.push_str(content);
                } else {
                    msg_parts.push(content.to_string());
                }
                continue;
            }
        }
        if ftype == Some("result")
            || (prov == "gemini" && (f.contains_key("response") || f.contains_key("stats")))
        {
            recognized = true;
            saw_result = true;
            if let Some(sid) = f.get("session_id").and_then(Value::as_str) {
                conversation_id = Some(sid.to_string());
            }
            if let Some(st) = f
                .get("subtype")
                .or_else(|| f.get("status"))
                .and_then(Value::as_str)
            {
                status = st.to_string();
            }
            if let Some(nt) = f.get("num_turns").and_then(Value::as_i64) {
                num_turns = Some(nt);
            }
            if let Some(so) = f.get("structured_output").filter(|v| v.is_object()) {
                structured_json = Some(so.clone());
            }
            if let Some(rt) = f
                .get("result")
                .or_else(|| f.get("response"))
                .and_then(Value::as_str)
            {
                result_text = Some(rt.to_string());
            }
            let is_err = f.get("is_error").and_then(Value::as_bool) == Some(true)
                || f.get("subtype")
                    .and_then(Value::as_str)
                    .is_some_and(|s| s.starts_with("error"))
                || f.get("error")
                    .is_some_and(|v| !v.is_null() && *v != Value::Bool(false));
            if is_err {
                status = "error".to_string();
                frame_error = Some(
                    f.get("error")
                        .and_then(|e| {
                            e.as_str()
                                .or_else(|| e.get("message").and_then(Value::as_str))
                        })
                        .or_else(|| {
                            f.get("result")
                                .and_then(Value::as_str)
                                .filter(|s| !s.is_empty())
                        })
                        .unwrap_or("provider error")
                        .to_string(),
                );
            }
            let cost_ov = num_f64(f.get("total_cost_usd").or_else(|| f.get("cost_usd")));
            if let Some(u) = normalize_usage(f.get("usage"), cost_ov) {
                usage = Some(u);
            }
            if let Some(stats) = f.get("stats").and_then(Value::as_object) {
                if let Some(models) = stats.get("models").and_then(Value::as_object) {
                    for m in models.values() {
                        if let Some(toks) = m.get("tokens").filter(|v| v.is_object()) {
                            usage = add_usage(usage, Some(toks));
                        }
                    }
                } else {
                    usage = add_usage(usage, f.get("stats"));
                }
            }
        }
    }

    if plan_warn && agy_prov {
        plan_ignored = true;
        if frame_error.is_none() {
            frame_error = Some("agy --mode plan had no effect".to_string());
        }
    }
    if !recognized {
        if let Some(ref s_val) = single {
            structured_json = Some(s_val.clone());
            result_text = s_val
                .get("response")
                .and_then(Value::as_str)
                .map(str::to_string)
                .or_else(|| Some(trimmed_out.to_string()));
        }
    }
    let truncated_stream = (recognized && (malformed_lines > 0 || (agy_prov && !saw_result)))
        || (!recognized
            && malformed_lines > 0
            && (agy_prov || (trimmed_out.starts_with('{') && !trimmed_out.contains('\n'))));
    if truncated_stream {
        if frame_error.is_none() {
            frame_error = Some("malformed or truncated NDJSON stream".to_string());
        }
        if is_ok_status_str(&status) {
            status = "error".to_string();
        }
    }
    let streamed = if !msg_parts.is_empty() {
        if delta_text.is_empty() {
            msg_parts.join("\n")
        } else {
            format!("{}\n{delta_text}", msg_parts.join("\n"))
        }
    } else {
        delta_text
    };
    let text = result_text.unwrap_or_else(|| {
        if recognized || !streamed.is_empty() {
            streamed
        } else {
            trimmed_out.to_string()
        }
    });
    let json = if truncated_stream {
        None
    } else {
        structured_json.or_else(|| extract_last_json_object(&text))
    };
    let recovered_denial = agy_prov
        && !denied_actions.is_empty()
        && exit_code == Some(0)
        && !plan_ignored
        && frame_error.is_none()
        && json
            .as_ref()
            .and_then(Value::as_object)
            .is_some_and(|obj| !obj.is_empty());
    if recovered_denial {
        warnings.push(format!(
            "provider soft-denied {} action(s) and recovered",
            denied_actions.len()
        ));
    } else if !denied_actions.is_empty() {
        status = "denied".to_string();
        if frame_error.is_none() {
            frame_error = Some(format!(
                "provider denied {} action(s)",
                denied_actions.len()
            ));
        }
    }
    if plan_ignored {
        status = "plan_mode_ignored".to_string();
    }
    if exit_code != Some(0)
        && denied_actions.is_empty()
        && !plan_ignored
        && (exit_code.is_none() || is_ok_status_str(&status))
    {
        status = "error".to_string();
    }
    let ok = exit_code == Some(0)
        && (denied_actions.is_empty() || recovered_denial)
        && !plan_ignored
        && frame_error.is_none();
    let raw_err = if ok {
        None
    } else {
        Some(
            frame_error
                .or_else(|| {
                    let s = stderr.trim();
                    (!s.is_empty()).then(|| s.to_string())
                })
                .unwrap_or_else(|| match exit_code {
                    Some(c) => format!("provider exited with code {c}"),
                    None => "provider terminated without exit code".to_string(),
                }),
        )
    };
    let redacted_denied: Vec<Value> = denied_actions
        .iter()
        .map(|a| serde_json::from_str(&redact_json_line(a, &[])).unwrap_or(Value::Null))
        .collect();
    ParsedProviderOutput {
        ok,
        text: redact_outbound(&text, &[]),
        json: json.and_then(|value| serde_json::from_str(&redact_json_line(&value, &[])).ok()),
        status: redact_outbound(&status, &[]),
        conversation_id: conversation_id.map(|id| redact_outbound(&id, &[])),
        num_turns,
        usage: usage.or(fallback_usage),
        denied_actions: redacted_denied,
        warnings,
        error: raw_err.map(|e| redact_outbound(&e, &[])),
    }
}

pub(crate) struct ProcessRunOutcome {
    pub exit_code: Option<i32>,
    pub exit_signal: Option<String>,
    pub stdout: String,
    pub stderr: String,
    pub timed_out: bool,
    pub stalled: bool,
    pub output_limit_exceeded: bool,
    pub cap_exceeded: Option<String>,
    pub spawn_error: Option<String>,
    pub duration_ms: u64,
}

pub(crate) fn kill_process_group(pid: u32, force_kill: bool) {
    signal_process_group(pid, force_kill);
}

#[cfg(unix)]
fn child_exited(pid: u32) -> std::io::Result<bool> {
    loop {
        // WNOWAIT keeps the leader's PID reserved until group cleanup completes.
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        let result = unsafe {
            libc::waitid(
                libc::P_PID,
                pid as libc::id_t,
                &mut info,
                libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
            )
        };
        if result == 0 {
            return Ok(unsafe { info.si_pid() } != 0);
        }
        let error = std::io::Error::last_os_error();
        if error.kind() != std::io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

#[cfg(unix)]
fn start_process_watchdog(group: u32) -> std::io::Result<std::process::Child> {
    // EOF means that the Rust parent died before completing its normal cleanup.
    // The watchdog survives a terminal hangup and never inherits provider secrets.
    let mut command = Command::new("/bin/sh");
    command.args([
        "-c",
        r#"trap '' HUP; if ! IFS= read -r done; then kill -TERM -"$1" 2>/dev/null; /bin/sleep 0.2; kill -KILL -"$1" 2>/dev/null; fi"#,
        "autopilot-watchdog",
        &group.to_string(),
    ])
    .env_clear()
    .stdin(Stdio::piped())
    .stdout(Stdio::null())
    .stderr(Stdio::null());
    use std::os::unix::process::CommandExt;
    command.process_group(0);
    command.spawn()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_bounded_subprocess(
    bin: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_text: &str,
    timeout_ms: u64,
    stall_timeout_ms: Option<u64>,
    grace_ms: u64,
    max_bytes: usize,
    max_turns: Option<i64>,
    max_cost_usd: Option<f64>,
) -> ProcessRunOutcome {
    use std::sync::{Arc, Mutex};

    let start = Instant::now();
    let mut cmd = Command::new(bin);
    cmd.args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    unsafe {
        let low_priority = env
            .get("PDD_AUTOPILOT_LOW_PRIORITY")
            .is_some_and(|value| value == "1");
        cmd.pre_exec(move || {
            if libc::setsid() == -1 {
                return Err(std::io::Error::last_os_error());
            }
            if low_priority {
                libc::nice(5);
            }
            Ok(())
        });
    }
    let started = cmd.spawn().and_then(|mut child| {
        #[cfg(unix)]
        let watchdog = match start_process_watchdog(child.id()) {
            Ok(watchdog) => Some(watchdog),
            Err(e) => {
                kill_process_group(child.id(), true);
                let _ = child.kill();
                let _ = child.wait();
                return Err(e);
            }
        };
        #[cfg(not(unix))]
        let watchdog: Option<std::process::Child> = None;
        Ok((child, watchdog))
    });
    let (mut child, watchdog) = match started {
        Ok(started) => started,
        Err(e) => {
            return ProcessRunOutcome {
                exit_code: None,
                exit_signal: None,
                stdout: String::new(),
                stderr: String::new(),
                timed_out: false,
                stalled: false,
                output_limit_exceeded: false,
                cap_exceeded: None,
                spawn_error: Some(e.to_string()),
                duration_ms: start.elapsed().as_millis() as u64,
            };
        }
    };
    let child_pid = child.id();
    if let Some(mut stdin) = child.stdin.take() {
        let data = stdin_text.as_bytes().to_vec();
        thread::spawn(move || {
            let _ = stdin.write_all(&data);
        });
    }

    let last_activity = Arc::new(Mutex::new(Instant::now()));
    let cap_hit: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let out_exceeded = Arc::new(std::sync::atomic::AtomicBool::new(false));

    let output_bytes = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();

    let la_out = Arc::clone(&last_activity);
    let cap_out = Arc::clone(&cap_hit);
    let exc_out = Arc::clone(&out_exceeded);
    let bytes_out = Arc::clone(&output_bytes);
    let out_handle = thread::spawn(move || {
        let mut collected = Vec::new();
        let mut line_buf = String::new();
        let mut stream_turns = 0i64;
        if let Some(mut pipe) = stdout_pipe {
            let mut buf = [0u8; 4096];
            while let Ok(n) = pipe.read(&mut buf) {
                if n == 0 {
                    break;
                }
                if let Ok(mut g) = la_out.lock() {
                    *g = Instant::now();
                }
                use std::sync::atomic::Ordering;
                if bytes_out.fetch_add(n, Ordering::Relaxed).saturating_add(n) > max_bytes {
                    exc_out.store(true, std::sync::atomic::Ordering::SeqCst);
                    if let Ok(mut c) = cap_out.lock() {
                        if c.is_none() {
                            *c = Some("output_limit_exceeded".to_string());
                        }
                    }
                    break;
                }
                collected.extend_from_slice(&buf[..n]);
                if max_turns.is_some() || max_cost_usd.is_some() {
                    line_buf.push_str(&String::from_utf8_lossy(&buf[..n]));
                    while let Some(nl) = line_buf.find('\n') {
                        let line = line_buf[..nl].trim().to_string();
                        line_buf.drain(..=nl);
                        if line.starts_with('{') {
                            if let Ok(obj) = serde_json::from_str::<Value>(&line) {
                                if obj.get("type").and_then(Value::as_str) == Some("turn.completed")
                                {
                                    stream_turns += 1;
                                }
                                let turns = obj
                                    .pointer("/result/num_turns")
                                    .or_else(|| obj.get("num_turns"))
                                    .and_then(Value::as_i64)
                                    .unwrap_or(stream_turns);
                                if let Some(mt) = max_turns {
                                    if turns > mt {
                                        if let Ok(mut c) = cap_out.lock() {
                                            if c.is_none() {
                                                *c = Some("max_turns".to_string());
                                            }
                                        }
                                        break;
                                    }
                                }
                                let cost = obj
                                    .get("total_cost_usd")
                                    .or_else(|| obj.get("cost_usd"))
                                    .or_else(|| obj.pointer("/result/usage/cost_usd"))
                                    .or_else(|| obj.pointer("/usage/cost_usd"))
                                    .and_then(Value::as_f64);
                                if let (Some(c_val), Some(mc)) = (cost, max_cost_usd) {
                                    if c_val > mc {
                                        if let Ok(mut c) = cap_out.lock() {
                                            if c.is_none() {
                                                *c = Some("max_cost_usd".to_string());
                                            }
                                        }
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        String::from_utf8_lossy(&collected).into_owned()
    });

    let la_err = Arc::clone(&last_activity);
    let cap_err = Arc::clone(&cap_hit);
    let exc_err = Arc::clone(&out_exceeded);
    let err_handle = thread::spawn(move || {
        let mut collected = Vec::new();
        if let Some(mut pipe) = stderr_pipe {
            let mut buf = [0u8; 4096];
            while let Ok(n) = pipe.read(&mut buf) {
                if n == 0 {
                    break;
                }
                if let Ok(mut g) = la_err.lock() {
                    *g = Instant::now();
                }
                use std::sync::atomic::Ordering;
                if output_bytes
                    .fetch_add(n, Ordering::Relaxed)
                    .saturating_add(n)
                    > max_bytes
                {
                    exc_err.store(true, Ordering::SeqCst);
                    if let Ok(mut cap) = cap_err.lock() {
                        cap.get_or_insert_with(|| "output_limit_exceeded".into());
                    }
                    break;
                }
                collected.extend_from_slice(&buf[..n]);
            }
        }
        String::from_utf8_lossy(&collected).into_owned()
    });

    let mut timed_out = false;
    let mut stalled = false;
    let mut sent_term = false;
    let mut term_at: Option<Instant> = None;
    let signal_before_reap = loop {
        #[cfg(unix)]
        match child_exited(child_pid) {
            Ok(true) => break true,
            Ok(false) => {}
            Err(_) => break false,
        }
        #[cfg(not(unix))]
        if let Ok(Some(_)) = child.try_wait() {
            break false;
        }
        let elapsed = start.elapsed().as_millis() as u64;
        if !sent_term && elapsed >= timeout_ms {
            timed_out = true;
            sent_term = true;
            term_at = Some(Instant::now());
            kill_process_group(child_pid, false);
        }
        if !sent_term {
            if let Some(st_ms) = stall_timeout_ms {
                let idle = last_activity
                    .lock()
                    .map(|t| t.elapsed().as_millis() as u64)
                    .unwrap_or(0);
                if idle >= st_ms {
                    stalled = true;
                    sent_term = true;
                    term_at = Some(Instant::now());
                    kill_process_group(child_pid, false);
                }
            }
        }
        if !sent_term && cap_hit.lock().ok().and_then(|c| c.clone()).is_some() {
            sent_term = true;
            term_at = Some(Instant::now());
            kill_process_group(child_pid, false);
        }
        if let Some(t_at) = term_at {
            if t_at.elapsed().as_millis() as u64 >= grace_ms {
                break true;
            }
        }
        thread::sleep(Duration::from_millis(10));
    };

    // Descendants can hold output pipes after the leader exits.
    if signal_before_reap {
        kill_process_group(child_pid, true);
        let _ = child.kill();
    }
    if let Some(mut watchdog) = watchdog {
        if let Some(mut input) = watchdog.stdin.take() {
            let _ = input.write_all(b"done\n");
        }
        let _ = watchdog.wait();
    }
    let status = child.wait().ok();
    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    let exit_code = status.and_then(|s| s.code());
    let exit_signal = status.as_ref().and_then(exit_status_signal_name);
    let cap_exceeded = cap_hit.lock().ok().and_then(|c| c.clone());
    let output_limit_exceeded = out_exceeded.load(std::sync::atomic::Ordering::SeqCst);

    ProcessRunOutcome {
        exit_code,
        exit_signal,
        stdout,
        stderr,
        timed_out,
        stalled,
        output_limit_exceeded,
        cap_exceeded,
        spawn_error: None,
        duration_ms: start.elapsed().as_millis() as u64,
    }
}

pub struct RunProviderOptions<'a> {
    pub provider_name: &'a str,
    pub provider_config: &'a ProviderConfig,
    pub read_only: bool,
    pub prompt: &'a str,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub model_override: Option<&'a str>,
    pub log_file_path: Option<&'a str>,
    pub extra_args: &'a [String],
    pub timeout_ms: Option<u64>,
    pub max_bytes: Option<usize>,
    pub grace_ms: Option<u64>,
}

pub fn run_provider(opts: &RunProviderOptions<'_>) -> Result<ProviderRunResult, ProviderError> {
    let inv = build_provider_invocation(&BuildInvocationOptions {
        provider_name: opts.provider_name,
        provider_config: opts.provider_config,
        read_only: opts.read_only,
        prompt: opts.prompt,
        prompt_file_path: None,
        temp_dir: None,
        model_override: opts.model_override,
        command_override: None,
        log_file_path: opts.log_file_path,
        extra_args: opts.extra_args,
    })?;
    let timeout_ms = opts
        .timeout_ms
        .filter(|&v| v > 0)
        .unwrap_or(DEFAULT_TIMEOUT_MS);
    let max_bytes = opts
        .max_bytes
        .filter(|&v| v > 0)
        .unwrap_or(DEFAULT_MAX_BYTES);
    let grace_ms = opts.grace_ms.map(|v| v.clamp(10, 10_000)).unwrap_or(500);
    register_env_secrets(opts.env, &[]);

    let proc = run_bounded_subprocess(
        &inv.bin,
        &inv.args,
        opts.cwd,
        opts.env,
        &inv.stdin_text,
        timeout_ms,
        None,
        grace_ms,
        max_bytes,
        None,
        None,
    );
    if let Some(ref pf) = inv.prompt_file_to_cleanup {
        let _ = fs::remove_file(pf);
    }

    let mut full_argv = vec![inv.bin.clone()];
    full_argv.extend_from_slice(&inv.args);
    let exe = unwrap_env_argv(&full_argv, None)
        .map(|u| u.exe)
        .unwrap_or_default();
    let parsed = parse_provider_output(
        opts.provider_name,
        Some(&exe),
        &proc.stdout,
        &proc.stderr,
        proc.exit_code,
    );
    let ok = parsed.ok
        && proc.exit_code == Some(0)
        && proc.exit_signal.is_none()
        && !proc.timed_out
        && !proc.output_limit_exceeded
        && proc.spawn_error.is_none();
    let status = if ok || !parsed.denied_actions.is_empty() || parsed.status == "plan_mode_ignored"
    {
        parsed.status.clone()
    } else if proc.timed_out {
        "timeout".to_string()
    } else if proc.output_limit_exceeded {
        "output_limit_exceeded".to_string()
    } else {
        "error".to_string()
    };
    let err_text = if ok {
        None
    } else {
        let raw = proc
            .spawn_error
            .clone()
            .or_else(|| {
                proc.timed_out
                    .then(|| format!("provider timed out after {timeout_ms}ms"))
            })
            .or_else(|| {
                proc.output_limit_exceeded
                    .then(|| format!("provider output exceeded {max_bytes} bytes"))
            })
            .or_else(|| {
                proc.exit_signal
                    .as_ref()
                    .map(|s| format!("provider terminated by signal {s}"))
            })
            .or_else(|| parsed.error.clone())
            .unwrap_or_else(|| "provider failed".to_string());
        Some(redact_outbound(&raw, &[]))
    };

    Ok(ProviderRunResult {
        ok,
        text: parsed.text,
        json: parsed.json,
        status,
        conversation_id: parsed.conversation_id,
        num_turns: parsed.num_turns,
        usage: parsed.usage,
        denied_actions: parsed.denied_actions,
        warnings: parsed.warnings,
        error: err_text,
        provider: opts.provider_name.to_string(),
        family: Some(
            builtin_family(opts.provider_name)
                .unwrap_or(&opts.provider_config.family)
                .into(),
        ),
        exit_code: proc.exit_code,
        exit_signal: proc.exit_signal,
        timed_out: proc.timed_out,
        aborted: false,
        output_limit_exceeded: proc.output_limit_exceeded,
        duration_ms: proc.duration_ms,
        stdout: proc.stdout,
        stderr: redact_outbound(&proc.stderr, &[]),
    })
}

fn exit_status_signal_name(status: &std::process::ExitStatus) -> Option<String> {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status.signal().map(|sig| match sig {
            1 => "SIGHUP".to_string(),
            2 => "SIGINT".to_string(),
            3 => "SIGQUIT".to_string(),
            9 => "SIGKILL".to_string(),
            15 => "SIGTERM".to_string(),
            other => format!("SIG{other}"),
        })
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

#[cfg(all(test, unix))]
mod process_tests {
    use super::*;

    #[test]
    fn timeout_kills_descendants_even_if_leader_exits_on_term() {
        let tmp = tempfile::tempdir().unwrap();
        let result = run_bounded_subprocess(
            "/bin/sh",
            &[
                "-c".into(),
                "trap 'exit 0' TERM; (trap '' TERM; /bin/sleep 0.7; touch escaped) & wait".into(),
            ],
            tmp.path(),
            &BTreeMap::new(),
            "",
            100,
            None,
            100,
            4096,
            None,
            None,
        );
        assert!(result.timed_out);
        std::thread::sleep(Duration::from_millis(800));
        assert!(!tmp.path().join("escaped").exists());
    }

    #[test]
    fn normal_exit_retains_status_and_cleans_background_group_members() {
        let tmp = tempfile::tempdir().unwrap();
        let result = run_bounded_subprocess(
            "/bin/sh",
            &[
                "-c".into(),
                "(trap '' TERM; /bin/sleep 0.7; touch escaped) & exit 7".into(),
            ],
            tmp.path(),
            &BTreeMap::new(),
            "",
            5000,
            None,
            100,
            4096,
            None,
            None,
        );
        assert_eq!(result.exit_code, Some(7));
        std::thread::sleep(Duration::from_millis(800));
        assert!(!tmp.path().join("escaped").exists());
    }

    #[test]
    fn crash_watchdog_reaps_the_group() {
        let key = "PDD_TEST_AUTOPILOT_CRASH_DIR";
        if let Some(root) = std::env::var_os(key) {
            let _ = run_bounded_subprocess(
                "/bin/sh",
                &["-c".into(), "trap '' TERM; (trap '' TERM; /bin/sleep 2; touch escaped) & touch started; wait".into()],
                Path::new(&root), &BTreeMap::new(), "", 5000, None, 100, 4096, None, None,
            );
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let mut worker = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "providers::process_tests::crash_watchdog_reaps_the_group",
            ])
            .env(key, tmp.path())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(5);
        while !tmp.path().join("started").exists() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
        worker.kill().unwrap();
        worker.wait().unwrap();
        assert!(tmp.path().join("started").is_file());
        thread::sleep(Duration::from_millis(2200));
        assert!(!tmp.path().join("escaped").exists());
    }
}

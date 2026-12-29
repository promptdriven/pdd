// Prompt: prompts/cli/ai-lint.prompt.md

//! Adaptive AI lint dispatch, provider selection, and host plumbing.

use super::readonly_agent::{
    build_readonly_agent_args, extract_json_object, scrub_readonly_env, READONLY_PROVIDERS,
};
use super::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_accounts::cloud::state::{is_cloud_accounts_active, local_claude_paths, local_codex_home};
use pdd_core::discovery::discover_project;
use pdd_core::workspace::load_workspace_policy;
use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::redact::{cause_text, known_secret_values, redact_secrets};
use pdd_infra::subprocess::{run_command_with_stdin, write_stderr_safe, write_stdout_epipe_safe};
use pdd_lint::ai_lint::{
    apply_verifier_decisions, build_adaptive_lint_prompt_with_context, build_ai_lint_target,
    build_verifier_prompt_with_context, collect_linked_manifest, collect_pass1_linked_excerpts,
    collect_prompt_security_delta, collect_verifier_linked_excerpts,
    compute_ai_lint_cache_key_with_delta, find_architecture_docs, is_ai_lint_primary_path,
    load_checklist_docs, pass1_json_schema, rank_and_cap_findings, read_ai_lint_cache,
    resolve_ai_lint_cache_dir, run_adaptive_ai_lint, select_diff_targets,
    select_review_checklists_with_delta, should_run_second_eyes_verifier, verifier_json_schema,
    verify_candidate_findings, write_ai_lint_cache, AdaptiveAiLintRequest, AdaptiveAiLintResult,
    AiLintModelRunner, AiLintTarget, VerifierDecision, AI_LINT_CACHE_SCHEMA, AI_LINT_MODES,
    MAX_AI_LINT_FINDINGS, REVIEW_CHECKLISTS,
};
use pdd_lint::rules::diff_spotlight::run_diff_spotlight_with_options;
use pdd_lint::runner::{run_local_lint_buffered_with_warning_limit, LocalLintRequest};
use pdd_setup::mcp::{load_agent_definitions, AgentDefinition};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

const MAX_PLUMBING_BYTES: usize = 4 * 1024 * 1024;
const AI_LINT_AUTO_DIFF_THRESHOLD: usize = 12;
const AI_LINT_BATCH_SIZE: usize = 6;
const DEFAULT_AI_LINT_TIMEOUT_MIN: u64 = 5;
const PASS1_BUDGET_PERCENT: u64 = 60;
const MAX_PROVIDER_ERROR_LINE_CHARS: usize = 240;

fn ansi_escape_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\x1b\[[0-9;?]*[ -/]*[@-~]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)").expect("re")
    })
}

/// Extract a single bounded, secret-redacted, control-char-free error line from provider output.
/// Prefers the last substantive line of `stderr`, falling back to `stdout`, so echoed prompts
/// or multi-line traces never flood `ai_warning` or `summary_line`.
fn sanitize_provider_error_line(stderr: &str, stdout: &str, secrets: &[String]) -> String {
    let raw = if stderr.trim().is_empty() {
        stdout
    } else {
        stderr
    };
    let redacted = redact_secrets(raw, secrets);
    let no_ansi = ansi_escape_re().replace_all(&redacted, "");

    let clean_line = |line: &str| -> String {
        let mut out = String::with_capacity(line.len());
        let mut prev_space = true;
        for ch in line.chars() {
            let cp = ch as u32;
            if cp <= 0x1f || cp == 0x7f || ch.is_whitespace() {
                if !prev_space {
                    out.push(' ');
                    prev_space = true;
                }
            } else {
                out.push(ch);
                prev_space = false;
            }
        }
        out.trim().to_string()
    };

    let mut fallback: Option<String> = None;
    let mut chosen: Option<String> = None;
    for raw_line in no_ansi.lines().rev() {
        let cleaned = clean_line(raw_line);
        if cleaned.is_empty() {
            continue;
        }
        if fallback.is_none() {
            fallback = Some(cleaned.clone());
        }
        // Skip bare delimiter lines like `---` or `===` when an informative line sits above.
        if cleaned.chars().any(char::is_alphanumeric) {
            chosen = Some(cleaned);
            break;
        }
    }
    let line = chosen
        .or(fallback)
        .unwrap_or_else(|| "no output".to_string());
    if line.chars().count() <= MAX_PROVIDER_ERROR_LINE_CHARS {
        return line;
    }
    let mut bounded: String = line
        .chars()
        .take(MAX_PROVIDER_ERROR_LINE_CHARS.saturating_sub(3))
        .collect();
    bounded.push_str("...");
    bounded
}

/// Allocate timeout milliseconds for Pass 1 or Pass 2 within the total wall-clock budget.
/// When `reserve_pass2` is true, Pass 1 is capped at 60% of `batch_budget_ms` so at least
/// 40% remains reserved for Pass 2; Pass 2 may use up to all remaining budget before `deadline`.
fn compute_pass_timeout_ms(
    remaining_ms: u64,
    batch_budget_ms: u64,
    reserve_pass2: bool,
    is_pass1: bool,
) -> u64 {
    if remaining_ms == 0 || batch_budget_ms == 0 {
        return 0;
    }
    let target = if is_pass1 {
        if reserve_pass2 {
            (batch_budget_ms.saturating_mul(PASS1_BUDGET_PERCENT)) / 100
        } else {
            batch_budget_ms
        }
    } else {
        batch_budget_ms
    };
    let clamped = target.min(remaining_ms);
    if remaining_ms >= 1_000 {
        clamped.max(1_000).min(remaining_ms)
    } else {
        clamped
    }
}

struct CliAiLintRunner<'a> {
    /// The reviewer runs with cwd at the real repository root.
    repo_root: &'a Path,
    label: &'a str,
    kind: &'static str,
    command: &'a str,
    prefix_args: &'a [String],
    provider_mode: Option<&'static str>,
    model: Option<&'a str>,
    deadline: Instant,
    batch_budget_ms: u64,
    reserve_pass2: bool,
    env: &'a BTreeMap<String, String>,
    extra_env: &'a BTreeMap<String, String>,
    secrets: &'a [String],
}

impl CliAiLintRunner<'_> {
    /// `key` is the field the answer must hold; provider envelopes such as Claude's
    /// `{"result": "..."}` are unwrapped until it appears.
    fn invoke_json(&self, prompt: &str, key: &str, is_pass1: bool) -> Result<Value, String> {
        let remaining_ms = self
            .deadline
            .saturating_duration_since(Instant::now())
            .as_millis() as u64;
        if remaining_ms < 500 {
            return Err(format!(
                "AI lint provider {} timed out (total timeout budget exhausted)",
                self.label
            ));
        }
        let pass_timeout_ms = compute_pass_timeout_ms(
            remaining_ms,
            self.batch_budget_ms,
            self.reserve_pass2,
            is_pass1,
        );

        // The temporary folder holds only the provider's output file.
        let scratch =
            tempfile::tempdir().map_err(|e| format!("Failed to create AI lint temp dir: {e}"))?;
        let output_file = (self.kind == "codex").then(|| scratch.path().join("last-message.json"));
        let (default_bin, args) =
            build_readonly_agent_args(self.kind, self.model, false, output_file.as_deref())?;
        let bin = if self.command.trim().is_empty() {
            default_bin.as_str()
        } else {
            self.command
        };
        let mut full_args = Vec::with_capacity(self.prefix_args.len() + args.len());
        full_args.extend(self.prefix_args.iter().cloned());
        full_args.extend(args);

        let mut clean_env = scrub_readonly_env(self.env, self.kind);
        if self.provider_mode == Some("cloud") {
            clean_env.remove("PDD_CLOUD_STEP_ISOLATED");
            // Trusted PDD Cloud wrappers (`pdd codex|claude|agy`) strip every `PDD_*` variable
            // via `strip_pdd_env` before spawning the underlying agent binary, so passing
            // `PDD_TOKEN` / `PDD_ACCOUNTS_TOKEN` to the wrapper never exposes them to the agent.
            for tok_key in ["PDD_TOKEN", "PDD_ACCOUNTS_TOKEN"] {
                if let Some(val) = env_nonempty(self.env, tok_key) {
                    clean_env.insert(tok_key.to_string(), val.to_string());
                }
            }
        }
        for (k, v) in self.extra_env {
            clean_env.insert(k.clone(), v.clone());
        }
        let event;
        let input = if self.kind == "agy" {
            event = format!(
                "{}\n",
                serde_json::json!({"event":"user","message":{"content":prompt}})
            );
            event.as_str()
        } else {
            prompt
        };
        let res = run_command_with_stdin(
            bin,
            &full_args,
            self.repo_root,
            &clean_env,
            Some(input.as_bytes()),
            pass_timeout_ms,
        );
        if res.timed_out() {
            return Err(format!(
                "AI lint provider {} timed out after {}s",
                self.label,
                pass_timeout_ms.div_ceil(1_000)
            ));
        }
        if !res.ok() {
            let detail = sanitize_provider_error_line(res.stderr(), res.stdout(), self.secrets);
            let exit_desc = res
                .exit_code()
                .map(|c| c.to_string())
                .unwrap_or_else(|| "unknown".to_string());
            return Err(format!(
                "AI lint provider {} failed (exit {exit_desc}): {detail}",
                self.label
            ));
        }
        let raw_text = output_file
            .as_deref()
            .and_then(|p| fs::read_to_string(p).ok())
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| res.stdout().to_string());
        let raw_text = if self.kind == "agy" {
            // Custom launchers may already have extracted the final review.
            if let Ok(Value::Object(review)) = serde_json::from_str(&raw_text) {
                if !review.contains_key("event") && review.contains_key(key) {
                    return Ok(Value::Object(review));
                }
            }
            raw_text
                .lines()
                .rev()
                .filter_map(|line| serde_json::from_str::<Value>(line).ok())
                .find(|event| event["event"] == "result")
                .filter(|event| event["result"]["status"] == "SUCCESS")
                .and_then(|event| event["result"]["response"].as_str().map(str::to_owned))
                .ok_or_else(|| "Antigravity returned no successful result.".to_owned())?
        } else {
            raw_text
        };
        let map = extract_json_object(&raw_text, |obj| obj.contains_key(key))
            .ok_or_else(|| "AI lint provider returned non-JSON output.".to_string())?;
        Ok(Value::Object(map))
    }
}

impl AiLintModelRunner for CliAiLintRunner<'_> {
    fn run_pass1(&mut self, prompt: &str, _schema: &Value) -> Result<Value, String> {
        self.invoke_json(prompt, "findings", true)
    }

    fn run_verifier(&mut self, prompt: &str, _schema: &Value) -> Result<Value, String> {
        self.invoke_json(prompt, "decisions", false)
    }
}

fn is_exec_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn command_on_path(bin: &str, env: &BTreeMap<String, String>) -> bool {
    let trimmed = bin.trim();
    if trimmed.is_empty() {
        return false;
    }
    if trimmed.contains('/') || trimmed.contains('\\') {
        return is_exec_file(Path::new(trimmed));
    }
    let Some(path_val) = env.get("PATH").filter(|s| !s.is_empty()) else {
        return false;
    };
    for dir in std::env::split_paths(path_val) {
        if is_exec_file(&dir.join(trimmed)) {
            return true;
        }
        #[cfg(windows)]
        {
            for ext in [".exe", ".cmd", ".bat"] {
                if is_exec_file(&dir.join(format!("{trimmed}{ext}"))) {
                    return true;
                }
            }
        }
    }
    false
}

fn env_nonempty<'a>(env: &'a BTreeMap<String, String>, key: &str) -> Option<&'a str> {
    env.get(key)
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
}

fn has_underlying_cli_bin(kind: &str, env: &BTreeMap<String, String>) -> bool {
    let override_key = match kind {
        "codex" => Some("PDD_CODEX_BIN"),
        "claude" => Some("PDD_CLAUDE_BIN"),
        "agy" => Some("PDD_AGY_BIN"),
        _ => None,
    };
    if let Some(ov) = override_key.and_then(|k| env_nonempty(env, k)) {
        return command_on_path(ov, env);
    }
    command_on_path(kind, env)
}

fn cloud_wrapper_invocation(
    kind: &str,
    current_bin: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> (String, Vec<String>) {
    if let Some(exe) = current_bin {
        return (exe.to_string_lossy().into_owned(), vec![kind.to_string()]);
    }
    let wrapper_name = format!("pdd-{kind}");
    if command_on_path(&wrapper_name, env) {
        return (wrapper_name, Vec::new());
    }
    ("pdd".to_string(), vec![kind.to_string()])
}

/// Detect whether local personal CLI credentials exist for `codex` or `claude` so `auto`
/// mode preserves personal billing when signed in and falls back seamlessly to enrolled
/// PDD Cloud pools (`pdd-codex` / `pdd-claude`) on headless or pool-only machines.
fn has_personal_cli_auth(kind: &str, env: &BTreeMap<String, String>) -> bool {
    match kind {
        "codex" => {
            let auth = local_codex_home(env).join("auth.json");
            fs::metadata(&auth).is_ok_and(|m| m.is_file() && m.len() > 2)
        }
        "claude" => {
            let paths = local_claude_paths(env);
            let creds = paths
                .settings_path()
                .parent()
                .map(|d| d.join(".credentials.json"))
                .is_some_and(|p| fs::metadata(p).is_ok_and(|m| m.is_file() && m.len() > 2));
            if creds {
                return true;
            }
            fs::read_to_string(paths.onboarding_path())
                .ok()
                .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
                .and_then(|v| v.get("oauthAccount").cloned())
                .is_some_and(|oa| oa.as_object().is_some_and(|m| !m.is_empty()))
        }
        _ => false,
    }
}

fn detect_host_session_provider(env: &BTreeMap<String, String>) -> Option<&'static str> {
    let in_claude = env.get("CLAUDECODE").is_some_and(|v| !v.trim().is_empty())
        || env.iter().any(|(k, v)| {
            k.to_ascii_uppercase().starts_with("CLAUDE_CODE_") && !v.trim().is_empty()
        });
    if in_claude {
        return Some("claude");
    }
    let in_codex = env
        .get("CODEX_THREAD_ID")
        .is_some_and(|v| !v.trim().is_empty())
        || env.iter().any(|(k, v)| {
            k.to_ascii_uppercase().starts_with("CODEX_SANDBOX") && !v.trim().is_empty()
        });
    if in_codex {
        return Some("codex");
    }
    None
}

fn detect_cloud_wrapper_session(env: &BTreeMap<String, String>) -> Option<&'static str> {
    let raw = env
        .iter()
        .find(|(k, _)| k.eq_ignore_ascii_case("HERDR_PDD_WRAPPER"))
        .map(|(_, v)| v.trim().to_ascii_lowercase())?;
    match raw.as_str() {
        "codex" => Some("codex"),
        "claude" => Some("claude"),
        _ => None,
    }
}

fn lookup_custom_ai_agent(
    raw_name: &str,
    env: &BTreeMap<String, String>,
) -> Option<AgentDefinition> {
    let defs = load_agent_definitions(env).ok()?;
    let custom_defs: Vec<AgentDefinition> = defs
        .into_iter()
        .filter(|d| d.id.starts_with("custom-"))
        .collect();
    if let Some(exact) = custom_defs.iter().find(|d| d.name == raw_name) {
        return Some(exact.clone());
    }
    let ci_matches: Vec<&AgentDefinition> = custom_defs
        .iter()
        .filter(|d| d.name.eq_ignore_ascii_case(raw_name))
        .collect();
    if ci_matches.len() == 1 {
        return Some(ci_matches[0].clone());
    }
    None
}

#[derive(Debug, Clone)]
struct ResolvedAiProvider {
    available: bool,
    label: String,
    kind: Option<&'static str>,
    command: Option<String>,
    prefix_args: Vec<String>,
    provider_mode: Option<&'static str>,
    extra_env: BTreeMap<String, String>,
    unavailable_reason: Option<String>,
}

fn build_personal_provider(kind: &'static str) -> ResolvedAiProvider {
    let mut extra_env = BTreeMap::new();
    extra_env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
    ResolvedAiProvider {
        available: true,
        label: kind.to_string(),
        kind: Some(kind),
        command: Some(kind.to_string()),
        prefix_args: Vec::new(),
        provider_mode: Some("personal"),
        extra_env,
        unavailable_reason: None,
    }
}

fn build_cloud_provider(
    kind: &'static str,
    current_bin: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> ResolvedAiProvider {
    let (cmd, prefix_args) = cloud_wrapper_invocation(kind, current_bin, env);
    ResolvedAiProvider {
        available: true,
        label: format!("pdd-{kind}"),
        kind: Some(kind),
        command: Some(cmd),
        prefix_args,
        provider_mode: Some("cloud"),
        extra_env: BTreeMap::new(),
        unavailable_reason: None,
    }
}

fn resolve_ai_provider(
    provider_raw: &str,
    env: &BTreeMap<String, String>,
    current_bin: Option<&Path>,
    skip_binary_check: bool,
) -> Result<ResolvedAiProvider, String> {
    let has_bin = |cmd: &str| skip_binary_check || command_on_path(cmd, env);
    let chosen_raw = provider_raw.trim();
    let chosen_lower = chosen_raw.to_ascii_lowercase();

    // 1. Personal built-in CLIs
    if let Some(kind) = READONLY_PROVIDERS
        .iter()
        .copied()
        .find(|kind| *kind == chosen_lower)
    {
        if !has_bin(kind) {
            let mut extra_env = BTreeMap::new();
            extra_env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
            return Ok(ResolvedAiProvider {
                available: false,
                label: kind.to_string(),
                kind: Some(kind),
                command: Some(kind.to_string()),
                prefix_args: Vec::new(),
                provider_mode: Some("personal"),
                extra_env,
                unavailable_reason: Some(format!(
                    "AI CLI \"{kind}\" was not found on PATH. Install \"{kind}\" or choose another tool with --provider."
                )),
            });
        }
        return Ok(build_personal_provider(kind));
    }

    // 2. Cloud pool providers: pdd-codex | pdd-claude | pdd-agy
    if let Some(kind) = match chosen_lower.as_str() {
        "pdd-codex" => Some("codex"),
        "pdd-claude" => Some("claude"),
        "pdd-agy" => Some("agy"),
        _ => None,
    } {
        if !skip_binary_check && !is_cloud_accounts_active(env, None, Some(kind)) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: chosen_lower,
                kind: Some(kind),
                command: None,
                prefix_args: Vec::new(),
                provider_mode: Some("cloud"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "PDD Cloud Accounts is not enrolled for \"{kind}\". Run `pdd accounts add --provider {kind}` or choose another tool with --provider."
                )),
            });
        }
        if !skip_binary_check && !has_underlying_cli_bin(kind, env) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: chosen_lower.clone(),
                kind: Some(kind),
                command: None,
                prefix_args: Vec::new(),
                provider_mode: Some("cloud"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "{chosen_lower} requires \"{kind}\" on PATH. Install \"{kind}\" or choose another tool with --provider."
                )),
            });
        }
        return Ok(build_cloud_provider(kind, current_bin, env));
    }

    // 3. Auto-detection (never auto-selects `agy` or `pdd-agy`)
    if chosen_lower == "auto" {
        // 3a. Active PDD Cloud wrapper session (`HERDR_PDD_WRAPPER=codex|claude`)
        if let Some(wrapper_kind) = detect_cloud_wrapper_session(env) {
            if is_cloud_accounts_active(env, None, Some(wrapper_kind))
                && has_underlying_cli_bin(wrapper_kind, env)
            {
                return Ok(build_cloud_provider(wrapper_kind, current_bin, env));
            }
        }
        // 3b. Active host session affinity (`CLAUDECODE` / `CODEX_THREAD_ID`)
        if let Some(host_kind) = detect_host_session_provider(env) {
            if !has_personal_cli_auth(host_kind, env)
                && is_cloud_accounts_active(env, None, Some(host_kind))
                && has_underlying_cli_bin(host_kind, env)
            {
                return Ok(build_cloud_provider(host_kind, current_bin, env));
            }
            if command_on_path(host_kind, env) {
                return Ok(build_personal_provider(host_kind));
            }
        }
        // 4a. Installed personal CLI with personal credentials
        for cand in ["codex", "claude"] {
            if command_on_path(cand, env) && has_personal_cli_auth(cand, env) {
                return Ok(build_personal_provider(cand));
            }
        }
        // 4b. Enrolled PDD Cloud pool (`pdd-codex`, `pdd-claude`) when personal auth is absent
        for cand in ["codex", "claude"] {
            if is_cloud_accounts_active(env, None, Some(cand)) && has_underlying_cli_bin(cand, env)
            {
                return Ok(build_cloud_provider(cand, current_bin, env));
            }
        }
        // 4c. Installed personal CLI on PATH (e.g. Keychain auth or unenrolled workstation)
        for cand in ["codex", "claude"] {
            if command_on_path(cand, env) {
                return Ok(build_personal_provider(cand));
            }
        }
        return Ok(ResolvedAiProvider {
            available: false,
            label: "auto".to_string(),
            kind: None,
            command: None,
            prefix_args: Vec::new(),
            provider_mode: None,
            extra_env: BTreeMap::new(),
            unavailable_reason: Some(
                "No supported AI CLI provider (codex, claude, pdd-codex, pdd-claude) found on PATH; offline checks passed (advisory exit 0).".to_string()
            ),
        });
    }

    // 4. Custom entry from ~/.config/pdd/agents.json
    if let Some(custom) = lookup_custom_ai_agent(chosen_raw, env) {
        let supported_kind = READONLY_PROVIDERS
            .iter()
            .copied()
            .find(|kind| *kind == custom.kind);
        let Some(kind) = supported_kind else {
            return Ok(ResolvedAiProvider {
                available: false,
                label: custom.name.clone(),
                kind: None,
                command: Some(custom.command),
                prefix_args: Vec::new(),
                provider_mode: Some("personal"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "Configured agent \"{}\" uses kind \"{}\", which is not supported for read-only AI lint (supported: {}).",
                    custom.name, custom.kind, READONLY_PROVIDERS.join(", ")
                )),
            });
        };
        if !has_bin(&custom.command) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: custom.name.clone(),
                kind: Some(kind),
                command: Some(custom.command.clone()),
                prefix_args: Vec::new(),
                provider_mode: Some("personal"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "Configured agent \"{}\" command \"{}\" was not found or is not executable.",
                    custom.name, custom.command
                )),
            });
        }
        let mut extra_env = custom.env;
        extra_env
            .entry("PDD_CLOUD_STEP_ISOLATED".to_string())
            .or_insert_with(|| "1".to_string());
        return Ok(ResolvedAiProvider {
            available: true,
            label: custom.name,
            kind: Some(kind),
            command: Some(custom.command),
            prefix_args: Vec::new(),
            provider_mode: Some("personal"),
            extra_env,
            unavailable_reason: None,
        });
    }

    Err(format!(
        "Unsupported --provider value \"{provider_raw}\". Choose one of: auto, {}, pdd-codex, pdd-claude, pdd-agy, or an entry from ~/.config/pdd/agents.json.",
        READONLY_PROVIDERS.join(", ")
    ))
}

fn read_plumbing_input(path_or_dash: &str, cwd: &Path) -> Result<String, String> {
    if path_or_dash == "-" {
        let mut buf = Vec::new();
        let mut reader = std::io::stdin().take((MAX_PLUMBING_BYTES + 1) as u64);
        reader
            .read_to_end(&mut buf)
            .map_err(|e| format!("Failed reading stdin: {e}"))?;
        if buf.len() > MAX_PLUMBING_BYTES {
            return Err("Plumbing input from stdin exceeds 4 MiB limit.".to_string());
        }
        return String::from_utf8(buf)
            .map_err(|_| "Plumbing input from stdin is not valid UTF-8.".to_string());
    }
    let abs = if Path::new(path_or_dash).is_absolute() {
        PathBuf::from(path_or_dash)
    } else {
        cwd.join(path_or_dash)
    };
    let st = fs::symlink_metadata(&abs)
        .map_err(|e| format!("Cannot inspect plumbing input {path_or_dash}: {e}"))?;
    if st.file_type().is_symlink() || !st.file_type().is_file() {
        return Err(format!(
            "Plumbing input must be a regular non-symlink file: {path_or_dash}"
        ));
    }
    if st.len() as usize > MAX_PLUMBING_BYTES {
        return Err(format!(
            "Plumbing input exceeds 4 MiB limit: {path_or_dash}"
        ));
    }
    read_bounded_utf8(&abs, MAX_PLUMBING_BYTES, true)
}

fn parse_verifier_decisions(raw_verifier: &Value) -> Option<Vec<VerifierDecision>> {
    let arr: Vec<Value> = if let Some(list) = raw_verifier.as_array() {
        list.clone()
    } else if let Some(s) = raw_verifier.as_str() {
        let unwrapped =
            extract_json_object(s, |doc| doc.get("decisions").is_some_and(Value::is_array))?;
        unwrapped.get("decisions")?.as_array()?.clone()
    } else {
        let obj = raw_verifier.as_object()?;
        obj.get("decisions")?.as_array()?.clone()
    };

    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let obj = item.as_object()?;
        let id = obj.get("id")?.as_str()?.trim();
        if id.is_empty() {
            return None;
        }
        let verdict = obj.get("verdict")?.as_str()?.trim().to_ascii_lowercase();
        if !matches!(verdict.as_str(), "keep" | "drop") {
            return None;
        }
        let reason = obj
            .get("reason")
            .and_then(Value::as_str)
            .map(str::trim)
            .unwrap_or("")
            .to_string();
        out.push(VerifierDecision {
            id: id.to_string(),
            verdict,
            reason,
        });
    }
    Some(out)
}

fn format_summary_line(
    provider_label: &str,
    provider_mode: Option<&str>,
    cached: bool,
    clean_warning: Option<&str>,
    target_count: usize,
    checklist_count: usize,
    finding_count: usize,
) -> String {
    let provider_desc = match provider_mode {
        Some(pm) => format!("{provider_label}, {pm}"),
        None => provider_label.to_string(),
    };
    let cache_suffix = if cached { ", cached" } else { "" };
    if let Some(warn) = clean_warning {
        format!("AI lint incomplete/unavailable ({provider_desc}): {warn}")
    } else if target_count == 0 {
        format!("AI lint OK ({provider_desc}, 0 targets, 0 findings).")
    } else if finding_count == 0 {
        format!(
            "AI lint OK ({provider_desc}, {checklist_count} checklist(s), 0 findings{cache_suffix})."
        )
    } else {
        format!(
            "AI lint: {finding_count} finding(s) ({provider_desc}, {checklist_count} checklist(s){cache_suffix})."
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_adaptive_ai_lint_output(
    as_json: bool,
    mode: &str,
    provider_label: &str,
    provider_mode: Option<&str>,
    model: Option<&str>,
    cached: bool,
    cache_key: &str,
    ai_status: &str,
    ai_warning: Option<&str>,
    checklists: &[String],
    checklist_reasons: &BTreeMap<String, Vec<String>>,
    targets: &[AiLintTarget],
    manifest: &pdd_lint::ai_lint::LinkedManifest,
    graph_facts: &pdd_lint::ai_lint::GraphFacts,
    funnel: Value,
    findings: &[pdd_lint::ai_lint::VerifiedAiFinding],
    off_out: &str,
    secrets: &[String],
) -> i32 {
    let clean_warning = ai_warning.map(|w| redact_secrets(w, secrets));
    let summary_line = format_summary_line(
        provider_label,
        provider_mode,
        cached,
        clean_warning.as_deref(),
        targets.len(),
        checklists.len(),
        findings.len(),
    );

    if as_json {
        let payload = serde_json::json!({
            "schema_version": "pdd.ai-lint.v2",
            "ok": true,
            "exit_code": 0,
            "advisory_only": true,
            "ai_status": ai_status,
            "ai_warning": clean_warning,
            "cached": cached,
            "cache_key": cache_key,
            "mode": mode,
            "provider": provider_label,
            "provider_mode": provider_mode,
            "model": model,
            "checklists": checklists,
            "checklist_reasons": checklist_reasons,
            "targets": targets.iter().map(|t| serde_json::json!({
                "path": t.path,
                "kind": t.kind,
                "lines": t.lines,
                "is_new": t.is_new,
                "native_only": t.native_only,
            })).collect::<Vec<_>>(),
            "manifest": manifest,
            "graph_facts": graph_facts,
            "tier0_errors": [],
            "findings": findings,
            "funnel": funnel,
            "warnings": [],
            "summary_line": summary_line,
        });
        if let Ok(encoded) = serde_json::to_string_pretty(&payload) {
            let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
        }
    } else if let Some(ref warn) = clean_warning {
        if !off_out.is_empty() && ai_status == "unavailable" {
            let _ = write_stdout_epipe_safe(off_out);
        }
        write_stderr_safe(&format!("Note: AI lint unavailable/incomplete: {warn}\n"));
    } else {
        for f in findings {
            let _ = write_stdout_epipe_safe(&format!(
                "[{}] {}:{}: {} — {}\n",
                f.severity,
                f.file,
                f.line,
                f.checklist,
                redact_secrets(&f.message, secrets)
            ));
        }
        let _ = write_stdout_epipe_safe(&format!("{summary_line}\n"));
    }
    0
}

fn expand_operand_targets(
    operands: &[String],
    real_root: &Path,
    real_cwd: &Path,
    allowed_files: &[String],
    arch_docs: &[String],
) -> Vec<(String, bool)> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut out: Vec<(String, bool)> = Vec::new();
    let mut push_unique = |rel: String| {
        if !rel.is_empty() && seen.insert(rel.clone()) {
            out.push((rel, false));
        }
    };

    for op in operands {
        let abs = real_cwd.join(op);
        let rel_opt = pdd_core::ownership::normalize_candidate_rel(real_root, &abs);
        let is_dir = fs::metadata(&abs).is_ok_and(|m| m.is_dir());
        if is_dir {
            let dir_rel = rel_opt
                .as_deref()
                .map(|s| s.trim_matches('/'))
                .unwrap_or("");
            let is_repo_root = dir_rel.is_empty() || dir_rel == ".";
            let prefix = if is_repo_root {
                String::new()
            } else {
                format!("{dir_rel}/")
            };
            for file in allowed_files {
                if (is_repo_root || file == dir_rel || file.starts_with(&prefix))
                    && is_ai_lint_primary_path(file, arch_docs)
                {
                    push_unique(file.clone());
                }
            }
        } else {
            let rel = rel_opt.unwrap_or_else(|| op.trim_start_matches("./").to_string());
            push_unique(rel);
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

pub(super) fn dispatch_adaptive_ai_lint(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    max_warnings: Option<usize>,
) -> i32 {
    let has_flag = |key| plan.options.get(key).is_some_and(OptionValue::is_flag);
    let opt_str = |key| plan.options.get(key).and_then(OptionValue::as_str);
    let raw_mode = env_nonempty(opts.env, "PDD_AI_LINT_MODE").unwrap_or("adaptive");
    let mode_lower = raw_mode.to_ascii_lowercase();
    if !AI_LINT_MODES.contains(&mode_lower.as_str()) {
        write_stderr_safe(&format!(
            "Unsupported PDD_AI_LINT_MODE \"{raw_mode}\". Choose one of: {}.\n",
            AI_LINT_MODES.join(", ")
        ));
        return 2;
    }
    let resolved_mode = mode_lower.as_str();

    let emit_pack = has_flag("--ai-emit-pack");
    let emit_verify_path = opt_str("--ai-emit-verify");
    let apply_path = opt_str("--ai-apply");
    let is_plumbing = emit_pack || emit_verify_path.is_some() || apply_path.is_some();

    let provider_raw = opt_str("--provider")
        .or_else(|| opt_str("--agent"))
        .or_else(|| env_nonempty(opts.env, "PDD_AI_LINT_PROVIDER"))
        .or_else(|| env_nonempty(opts.env, "PDD_LINT_AGENT"))
        .unwrap_or("auto");
    let prov_res = match resolve_ai_provider(provider_raw, opts.env, opts.current_bin, is_plumbing)
    {
        Ok(r) => r,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return 2;
        }
    };

    let as_json = has_flag("--json");
    let model = opt_str("--model").or_else(|| env_nonempty(opts.env, "PDD_AI_LINT_MODEL"));
    let verify_min_override = env_nonempty(opts.env, "PDD_AI_LINT_VERIFY_MIN")
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1);
    let verify_gate_spec = match verify_min_override {
        Some(n) => Value::Number((n as u64).into()),
        None => Value::String("adaptive".to_string()),
    };
    let max_findings = env_nonempty(opts.env, "PDD_AI_LINT_MAX_FINDINGS")
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or(MAX_AI_LINT_FINDINGS);
    let no_cache = env_nonempty(opts.env, "PDD_AI_LINT_NO_CACHE")
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));

    // Run offline structural lint before any AI review.
    let raw_diff_opt: Option<Option<&str>> = plan.options.get("--diff").map(|v| match v {
        OptionValue::Text(s) => Some(s.as_str()),
        _ => None,
    });
    let base_ref = opt_str("--base");
    if let (Some(b), Some(d)) = (
        base_ref.map(str::trim).filter(|s| !s.is_empty()),
        raw_diff_opt
            .flatten()
            .map(str::trim)
            .filter(|s| !s.is_empty()),
    ) {
        if b != d {
            write_stderr_safe(
                "Pass one base ref: use either --diff BASE or --base BASE, not two different refs.\n",
            );
            return 2;
        }
    }
    let diff_opt: Option<Option<&str>> =
        raw_diff_opt.or_else(|| plan.options.contains_key("--base").then_some(None));
    let mut off_out = String::new();
    let mut off_err = String::new();
    let offline_rc = run_local_lint_buffered_with_warning_limit(
        &LocalLintRequest {
            cwd: opts.cwd,
            words: &plan.operands,
            json: as_json,
            diff: diff_opt,
            base_ref,
            include_svg: true,
        },
        max_warnings,
        &mut off_out,
        &mut off_err,
    );
    if offline_rc != 0 {
        if !off_out.is_empty() {
            let _ = write_stdout_epipe_safe(&off_out);
        }
        if !off_err.is_empty() {
            write_stderr_safe(&off_err);
        }
        return offline_rc;
    }

    let real_root = fs::canonicalize(opts.cwd).unwrap_or_else(|_| opts.cwd.to_path_buf());
    let real_cwd = fs::canonicalize(opts.cwd).unwrap_or_else(|_| opts.cwd.to_path_buf());
    let allowed_files = discover_project(&real_root, false)
        .map(|proj| proj.visible().to_vec())
        .unwrap_or_default();
    let arch_docs = find_architecture_docs(&real_root, &allowed_files);
    let mut changed_support_files: Vec<String> = Vec::new();
    let diff_spotlight = diff_opt.map(|diff| {
        let base = diff
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .or(base_ref.map(str::trim).filter(|s| !s.is_empty()));
        run_diff_spotlight_with_options(&real_root, base, None, false)
    });
    let mut resolved_diff_base_sha: Option<String> = diff_spotlight
        .as_ref()
        .and_then(|spot| spot.base_sha().map(String::from));

    let candidate_paths: Vec<(String, bool)> = if !plan.operands.is_empty() {
        expand_operand_targets(
            &plan.operands,
            &real_root,
            &real_cwd,
            &allowed_files,
            &arch_docs,
        )
    } else if let Some(spot) = diff_spotlight.as_ref() {
        // `--diff` reviews only the changed primary files; the rest route checklists.
        let changed: Vec<(String, bool)> = spot
            .changed_entries()
            .iter()
            .filter(|e| !e.new_path().is_empty())
            .map(|e| (e.new_path().to_string(), e.status().starts_with('A')))
            .collect();
        let (selected, support) = select_diff_targets(&allowed_files, &changed, &arch_docs);
        changed_support_files = support;
        selected
    } else {
        let all_primary: Vec<(String, bool)> = allowed_files
            .iter()
            .filter(|rel| is_ai_lint_primary_path(rel, &arch_docs))
            .map(|rel| (rel.clone(), false))
            .collect();
        if all_primary.len() > AI_LINT_AUTO_DIFF_THRESHOLD {
            let spot = run_diff_spotlight_with_options(&real_root, None, None, false);
            if !spot.not_git() && spot.base_available() {
                resolved_diff_base_sha = spot.base_sha().map(String::from);
                let changed: Vec<(String, bool)> = spot
                    .changed_entries()
                    .iter()
                    .filter(|e| !e.new_path().is_empty())
                    .map(|e| (e.new_path().to_string(), e.status().starts_with('A')))
                    .collect();
                let (selected, support) = select_diff_targets(&allowed_files, &changed, &arch_docs);
                changed_support_files = support;
                write_stderr_safe(&format!(
                    "Note: repository has {} targets (>{AI_LINT_AUTO_DIFF_THRESHOLD}); auto-scoped to --diff ({} changed target(s)). Run `pdd lint --ai .` to review all targets in batches of {AI_LINT_BATCH_SIZE}.\n",
                    all_primary.len(),
                    selected.len()
                ));
                selected
            } else {
                write_stderr_safe(&format!(
                    "Note: repository has {} targets (>{AI_LINT_AUTO_DIFF_THRESHOLD}, no Git diff base available); reviewing in deterministic batches of {AI_LINT_BATCH_SIZE}.\n",
                    all_primary.len()
                ));
                all_primary
            }
        } else {
            all_primary
        }
    };
    let mut targets: Vec<AiLintTarget> = candidate_paths
        .iter()
        .filter_map(|(rel, is_new)| build_ai_lint_target(&real_root, rel, *is_new))
        .collect();
    targets.sort_by(|a, b| a.path.cmp(&b.path));

    let mut all_secret_env = opts.env.clone();
    for (k, v) in &prov_res.extra_env {
        all_secret_env.insert(k.clone(), v.clone());
    }
    let secrets = known_secret_values(&all_secret_env, &[]);
    let cache_dir = if no_cache {
        None
    } else {
        resolve_ai_lint_cache_dir(opts.env)
    };
    let policy = load_workspace_policy(&real_root).ok();
    let (manifest, graph_facts) = collect_linked_manifest(&real_root, &allowed_files, &targets);
    let security_delta = resolved_diff_base_sha.as_deref().and_then(|base_sha| {
        collect_prompt_security_delta(&real_root, base_sha, &targets, &manifest, &secrets)
    });
    let selected = select_review_checklists_with_delta(
        resolved_mode,
        &targets,
        &manifest,
        &graph_facts,
        &changed_support_files,
        security_delta.as_deref(),
    );
    let checklist_docs = load_checklist_docs(selected.checklists(), opts.package_root);
    let cache_key = compute_ai_lint_cache_key_with_delta(
        &real_root,
        resolved_mode,
        &prov_res.label,
        model,
        verify_min_override,
        None,
        &checklist_docs,
        &targets,
        &manifest,
        &graph_facts,
        security_delta.as_deref(),
    );

    if emit_pack {
        if targets.len() > AI_LINT_BATCH_SIZE {
            let chunks: Vec<&[AiLintTarget]> = targets.chunks(AI_LINT_BATCH_SIZE).collect();
            let total_batches = chunks.len();
            let mut batches_meta: Vec<Value> = Vec::with_capacity(total_batches);
            let mut first_prompt = String::new();
            let mut first_cache_key = cache_key.clone();
            let mut first_cache_hit = false;
            let mut first_manifest = manifest.clone();
            let mut first_graph_facts = graph_facts.clone();
            let mut first_checklists = selected.checklists().to_vec();
            let mut first_reasons = selected.reasons().clone();

            for (idx, chunk) in chunks.iter().enumerate() {
                let (b_manifest, b_facts) =
                    collect_linked_manifest(&real_root, &allowed_files, chunk);
                let b_delta = resolved_diff_base_sha.as_deref().and_then(|base_sha| {
                    collect_prompt_security_delta(
                        &real_root,
                        base_sha,
                        chunk,
                        &b_manifest,
                        &secrets,
                    )
                });
                let b_sel = select_review_checklists_with_delta(
                    resolved_mode,
                    chunk,
                    &b_manifest,
                    &b_facts,
                    &changed_support_files,
                    b_delta.as_deref(),
                );
                let b_docs = load_checklist_docs(b_sel.checklists(), opts.package_root);
                let b_key = compute_ai_lint_cache_key_with_delta(
                    &real_root,
                    resolved_mode,
                    &prov_res.label,
                    model,
                    verify_min_override,
                    None,
                    &b_docs,
                    chunk,
                    &b_manifest,
                    &b_facts,
                    b_delta.as_deref(),
                );
                let b_hit = cache_dir
                    .as_deref()
                    .and_then(|d| read_ai_lint_cache(d, &b_key))
                    .is_some();
                if idx == 0 {
                    let b_linked = collect_pass1_linked_excerpts(
                        &real_root,
                        chunk,
                        &b_manifest,
                        &b_facts,
                        policy.as_ref(),
                        &secrets,
                    );
                    first_prompt = build_adaptive_lint_prompt_with_context(
                        chunk,
                        &b_docs,
                        &b_manifest,
                        &b_facts,
                        &secrets,
                        b_delta.as_deref(),
                        &b_linked,
                    );
                    first_cache_key = b_key.clone();
                    first_cache_hit = b_hit;
                    first_manifest = b_manifest;
                    first_graph_facts = b_facts;
                    first_checklists = b_sel.checklists().to_vec();
                    first_reasons = b_sel.reasons().clone();
                }
                batches_meta.push(serde_json::json!({
                    "batch_index": idx + 1,
                    "total_batches": total_batches,
                    "targets": chunk.iter().map(|t| t.path.as_str()).collect::<Vec<_>>(),
                    "cache_key": b_key,
                    "cache_hit": b_hit,
                    "checklists": b_sel.checklists(),
                }));
            }

            let pack = serde_json::json!({
                "schema_version": "pdd.ai-lint-pack.v1",
                "mode": resolved_mode,
                "provider": prov_res.label,
                "provider_mode": prov_res.provider_mode,
                "model": model,
                "verify_min": verify_gate_spec,
                "cache_key": first_cache_key,
                "cache_hit": first_cache_hit,
                "repo_root": real_root.to_string_lossy(),
                "batch_size": AI_LINT_BATCH_SIZE,
                "batch_count": total_batches,
                "batches": batches_meta,
                "targets": chunks[0].iter().map(|t| serde_json::json!({
                    "path": t.path,
                    "kind": t.kind,
                    "lines": t.lines,
                    "is_new": t.is_new,
                    "native_only": t.native_only,
                })).collect::<Vec<_>>(),
                "checklists": first_checklists,
                "checklist_reasons": first_reasons,
                "manifest": first_manifest,
                "graph_facts": first_graph_facts,
                "tier0_errors": [],
                "prompt": first_prompt,
                "json_schema": pass1_json_schema(),
            });
            if let Ok(encoded) = serde_json::to_string_pretty(&pack) {
                let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
            }
            return 0;
        }

        let cached = cache_dir
            .as_deref()
            .and_then(|d| read_ai_lint_cache(d, &cache_key));
        let prompt = if targets.is_empty() {
            String::new()
        } else {
            let pass1_linked = collect_pass1_linked_excerpts(
                &real_root,
                &targets,
                &manifest,
                &graph_facts,
                policy.as_ref(),
                &secrets,
            );
            build_adaptive_lint_prompt_with_context(
                &targets,
                &checklist_docs,
                &manifest,
                &graph_facts,
                &secrets,
                security_delta.as_deref(),
                &pass1_linked,
            )
        };
        let pack = serde_json::json!({
            "schema_version": "pdd.ai-lint-pack.v1",
            "mode": resolved_mode,
            "provider": prov_res.label,
            "provider_mode": prov_res.provider_mode,
            "model": model,
            "verify_min": verify_gate_spec,
            "cache_key": cache_key,
            "cache_hit": cached.is_some(),
            "repo_root": real_root.to_string_lossy(),
            "targets": targets.iter().map(|t| serde_json::json!({
                "path": t.path,
                "kind": t.kind,
                "lines": t.lines,
                "is_new": t.is_new,
                "native_only": t.native_only,
            })).collect::<Vec<_>>(),
            "checklists": selected.checklists(),
            "checklist_reasons": selected.reasons(),
            "manifest": manifest,
            "graph_facts": graph_facts,
            "tier0_errors": [],
            "prompt": prompt,
            "json_schema": pass1_json_schema(),
        });
        if let Ok(encoded) = serde_json::to_string_pretty(&pack) {
            let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
        }
        return 0;
    }

    if let Some(verify_input_path) = emit_verify_path {
        let raw_input = match read_plumbing_input(verify_input_path, &real_cwd) {
            Ok(text) => text,
            Err(err) => {
                write_stderr_safe(&format!(
                    "Could not read --ai-emit-verify input: {}\n",
                    cause_text(&err, &secrets)
                ));
                return 2;
            }
        };
        let Some(parsed) = extract_json_object(&raw_input, |doc| {
            doc.get("findings").is_some_and(Value::is_array)
        }) else {
            write_stderr_safe(
                "Could not parse JSON with \"findings\" array for --ai-emit-verify.\n",
            );
            return 2;
        };
        let raw_findings = parsed
            .get("findings")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let qv = verify_candidate_findings(&real_root, &raw_findings, policy.as_ref(), false);
        let needs_verify =
            should_run_second_eyes_verifier(&qv.verified, resolved_mode, verify_min_override);
        let verify_prompt = if needs_verify {
            let verifier_linked = collect_verifier_linked_excerpts(
                &real_root,
                &qv.verified,
                &targets,
                &manifest,
                &graph_facts,
                policy.as_ref(),
                &secrets,
            );
            build_verifier_prompt_with_context(
                &qv.verified,
                &targets,
                &manifest,
                &secrets,
                &verifier_linked,
            )
        } else {
            String::new()
        };
        let verify_pack = serde_json::json!({
            "schema_version": "pdd.ai-lint-verify-pack.v1",
            "mode": resolved_mode,
            "provider": prov_res.label,
            "provider_mode": prov_res.provider_mode,
            "model": model,
            "cache_key": cache_key,
            "verify_min": verify_gate_spec,
            "needs_verify": needs_verify,
            "candidates": qv.verified,
            "quote_dropped": qv.dropped,
            "funnel": {
                "raw_candidates": qv.raw_candidates,
                "quote_verified": qv.quote_verified,
                "quote_dropped": qv.quote_dropped,
            },
            "verify_prompt": verify_prompt,
            "json_schema": verifier_json_schema(),
        });
        if let Ok(encoded) = serde_json::to_string_pretty(&verify_pack) {
            let _ = write_stdout_epipe_safe(&format!("{encoded}\n"));
        }
        return 0;
    }

    if let Some(apply_input_path) = apply_path {
        let raw_input = match read_plumbing_input(apply_input_path, &real_cwd) {
            Ok(text) => text,
            Err(err) => {
                write_stderr_safe(&format!(
                    "Could not read --ai-apply input: {}\n",
                    cause_text(&err, &secrets)
                ));
                return 2;
            }
        };
        let parsed_opt = extract_json_object(&raw_input, |doc| {
            doc.get("findings").is_some_and(Value::is_array)
                || doc.get("candidates").is_some_and(Value::is_array)
                || doc
                    .get("candidates")
                    .and_then(Value::as_object)
                    .is_some_and(|c| {
                        c.get("findings").is_some_and(Value::is_array)
                            || c.get("candidates").is_some_and(Value::is_array)
                    })
                || doc
                    .get("verify_pack")
                    .and_then(Value::as_object)
                    .is_some_and(|vp| vp.get("candidates").is_some_and(Value::is_array))
        });
        let Some(parsed) = parsed_opt else {
            return emit_adaptive_ai_lint_output(
                as_json,
                resolved_mode,
                &prov_res.label,
                prov_res.provider_mode,
                model,
                false,
                &cache_key,
                "incomplete",
                Some("unreadable JSON payload supplied to --ai-apply"),
                selected.checklists(),
                selected.reasons(),
                &targets,
                &manifest,
                &graph_facts,
                serde_json::json!({
                    "raw_candidates": 0,
                    "quote_verified": 0,
                    "quote_dropped": 0,
                    "verifier_ran": false,
                    "verifier_kept": 0,
                    "verifier_dropped": 0,
                    "cap7_dropped": 0,
                    "final_count": 0,
                }),
                &[],
                &off_out,
                &secrets,
            );
        };

        let verify_pack_obj = parsed
            .get("verify_pack")
            .and_then(Value::as_object)
            .filter(|vp| {
                vp.get("schema_version").and_then(Value::as_str)
                    == Some("pdd.ai-lint-verify-pack.v1")
            })
            .or_else(|| {
                parsed
                    .get("candidates")
                    .and_then(Value::as_object)
                    .filter(|vp| {
                        vp.get("schema_version").and_then(Value::as_str)
                            == Some("pdd.ai-lint-verify-pack.v1")
                    })
            });
        if let Some(vp) = verify_pack_obj {
            if let Some(vp_key) = vp.get("cache_key").and_then(Value::as_str) {
                if vp_key != cache_key {
                    write_stderr_safe(
                        "Stale verify_pack: cache_key does not match current repository inputs; re-run --ai-emit-pack and --ai-emit-verify.\n",
                    );
                    return 2;
                }
            }
        }

        let raw_candidates: Vec<Value> = if let Some(vp) = verify_pack_obj {
            vp.get("candidates")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default()
        } else if let Some(arr) = parsed.get("findings").and_then(Value::as_array) {
            arr.clone()
        } else if let Some(arr) = parsed
            .get("candidates")
            .and_then(|c| c.get("findings"))
            .and_then(Value::as_array)
        {
            arr.clone()
        } else if let Some(arr) = parsed.get("candidates").and_then(Value::as_array) {
            arr.clone()
        } else {
            Vec::new()
        };

        let qv = verify_candidate_findings(&real_root, &raw_candidates, policy.as_ref(), true);
        let prior_dropped = verify_pack_obj
            .and_then(|vp| vp.get("funnel"))
            .and_then(|f| f.get("quote_dropped"))
            .and_then(Value::as_u64)
            .map(|n| n as usize)
            .unwrap_or(0);
        let total_raw_candidates = verify_pack_obj
            .and_then(|vp| vp.get("funnel"))
            .and_then(|f| f.get("raw_candidates"))
            .and_then(Value::as_u64)
            .map(|n| (n as usize).max(qv.raw_candidates + prior_dropped))
            .unwrap_or(qv.raw_candidates);
        let total_quote_dropped = qv.quote_dropped + prior_dropped;

        let mut working = qv.verified.clone();
        let mut verifier_ran = false;
        let mut verifier_kept = working.len();
        let mut verifier_dropped = 0usize;
        let mut apply_ai_status = "ok";
        let mut apply_ai_warning: Option<&str> = None;

        let raw_verifier = if parsed.contains_key("verifier") {
            parsed.get("verifier")
        } else {
            parsed.get("decisions")
        };
        if let Some(rv) = raw_verifier.filter(|v| !v.is_null()) {
            if resolved_mode != "single" {
                match parse_verifier_decisions(rv) {
                    Some(decisions) => {
                        verifier_ran = true;
                        let applied = apply_verifier_decisions(&working, &decisions);
                        working = applied.kept;
                        verifier_kept = applied.verifier_kept;
                        verifier_dropped = applied.verifier_dropped;
                    }
                    None => {
                        apply_ai_status = "incomplete";
                        apply_ai_warning =
                            Some("malformed verifier payload supplied to --ai-apply");
                    }
                }
            }
        }

        let capped = rank_and_cap_findings(&working, max_findings);
        let verifier_required =
            should_run_second_eyes_verifier(&qv.verified, resolved_mode, verify_min_override);
        if apply_ai_status == "ok" && !no_cache && (!verifier_required || verifier_ran) {
            if let Some(cdir) = cache_dir.as_deref() {
                let cached_res = AdaptiveAiLintResult {
                    schema_version: "pdd.ai-lint.v2".to_string(),
                    ok: true,
                    exit_code: 0,
                    mode: resolved_mode.to_string(),
                    provider: prov_res.label.clone(),
                    checklists: selected.checklists().to_vec(),
                    cache_key: cache_key.clone(),
                    cache_hit: false,
                    raw_candidates: total_raw_candidates,
                    quote_verified: qv.quote_verified,
                    quote_dropped: total_quote_dropped,
                    verifier_ran,
                    verifier_kept,
                    verifier_dropped,
                    cap7_dropped: 0,
                    findings: working,
                    error: None,
                };
                let record = serde_json::json!({
                    "cache_schema": AI_LINT_CACHE_SCHEMA,
                    "cache_key": cache_key,
                    "result": cached_res,
                });
                let _ = write_ai_lint_cache(cdir, &cache_key, &record);
            }
        }

        return emit_adaptive_ai_lint_output(
            as_json,
            resolved_mode,
            &prov_res.label,
            prov_res.provider_mode,
            model,
            false,
            &cache_key,
            apply_ai_status,
            apply_ai_warning,
            selected.checklists(),
            selected.reasons(),
            &targets,
            &manifest,
            &graph_facts,
            serde_json::json!({
                "raw_candidates": total_raw_candidates,
                "quote_verified": qv.quote_verified,
                "quote_dropped": total_quote_dropped,
                "verifier_ran": verifier_ran,
                "verifier_kept": verifier_kept,
                "verifier_dropped": verifier_dropped,
                "cap7_dropped": capped.cap7_dropped,
                "final_count": capped.findings.len(),
            }),
            &capped.findings,
            &off_out,
            &secrets,
        );
    }

    // Zero targets selected (e.g. bare auto-scoped to `--diff` on a clean tree): skip AI call.
    if targets.is_empty() {
        return emit_adaptive_ai_lint_output(
            as_json,
            resolved_mode,
            &prov_res.label,
            prov_res.provider_mode,
            model,
            false,
            &cache_key,
            "ok",
            None,
            &[],
            &BTreeMap::new(),
            &targets,
            &manifest,
            &graph_facts,
            serde_json::json!({
                "raw_candidates": 0,
                "quote_verified": 0,
                "quote_dropped": 0,
                "verifier_ran": false,
                "verifier_kept": 0,
                "verifier_dropped": 0,
                "cap7_dropped": 0,
                "final_count": 0,
            }),
            &[],
            &off_out,
            &secrets,
        );
    }

    if !prov_res.available {
        return emit_adaptive_ai_lint_output(
            as_json,
            resolved_mode,
            &prov_res.label,
            prov_res.provider_mode,
            model,
            false,
            &cache_key,
            "unavailable",
            prov_res.unavailable_reason.as_deref(),
            selected.checklists(),
            selected.reasons(),
            &targets,
            &manifest,
            &graph_facts,
            serde_json::json!({
                "raw_candidates": 0,
                "quote_verified": 0,
                "quote_dropped": 0,
                "verifier_ran": false,
                "verifier_kept": 0,
                "verifier_dropped": 0,
                "cap7_dropped": 0,
                "final_count": 0,
            }),
            &[],
            &off_out,
            &secrets,
        );
    }

    let kind = prov_res.kind.expect("available provider must have kind");
    let command = prov_res.command.as_deref().unwrap_or(kind);
    let timeout_min = opt_str("--timeout")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(DEFAULT_AI_LINT_TIMEOUT_MIN);
    let total_timeout_ms = timeout_min.saturating_mul(60_000);
    let deadline = Instant::now() + Duration::from_millis(total_timeout_ms);
    let reserve_pass2 = resolved_mode != "single";

    if targets.len() <= AI_LINT_BATCH_SIZE {
        let mut runner = CliAiLintRunner {
            repo_root: &real_root,
            label: &prov_res.label,
            kind,
            command,
            prefix_args: &prov_res.prefix_args,
            provider_mode: prov_res.provider_mode,
            model,
            deadline,
            batch_budget_ms: total_timeout_ms,
            reserve_pass2,
            env: opts.env,
            extra_env: &prov_res.extra_env,
            secrets: &secrets,
        };
        let res = run_adaptive_ai_lint(
            &AdaptiveAiLintRequest {
                real_root: &real_root,
                package_root: opts.package_root,
                allowed_files: &allowed_files,
                targets: &targets,
                changed_support_files: &changed_support_files,
                mode: resolved_mode,
                provider: &prov_res.label,
                model,
                verify_min: verify_min_override,
                max_findings,
                use_cache: cache_dir.is_some(),
                cache_dir: cache_dir.as_deref(),
                workspace_policy: policy.as_ref(),
                secrets: &secrets,
                security_delta: security_delta.as_deref(),
            },
            &mut runner,
        );
        let ai_status = if res.error.is_some() {
            "unavailable"
        } else if res.cache_hit {
            "cached"
        } else {
            "ok"
        };
        return emit_adaptive_ai_lint_output(
            as_json,
            &res.mode,
            &res.provider,
            prov_res.provider_mode,
            model,
            res.cache_hit,
            &res.cache_key,
            ai_status,
            res.error.as_deref(),
            &res.checklists,
            selected.reasons(),
            &targets,
            &manifest,
            &graph_facts,
            serde_json::json!({
                "raw_candidates": res.raw_candidates,
                "quote_verified": res.quote_verified,
                "quote_dropped": res.quote_dropped,
                "verifier_ran": res.verifier_ran,
                "verifier_kept": res.verifier_kept,
                "verifier_dropped": res.verifier_dropped,
                "cap7_dropped": res.cap7_dropped,
                "final_count": res.findings.len(),
            }),
            &res.findings,
            &off_out,
            &secrets,
        );
    }

    // Deterministic batches of 6 targets with per-batch cache keys and shared total timeout.
    let batches: Vec<&[AiLintTarget]> = targets.chunks(AI_LINT_BATCH_SIZE).collect();
    let total_batches = batches.len();
    let mut all_findings = Vec::new();
    let mut batch_cache_keys = Vec::with_capacity(total_batches);
    let mut merged_checklist_set: BTreeSet<String> = BTreeSet::new();
    let mut merged_reasons: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut raw_candidates = 0usize;
    let mut quote_verified = 0usize;
    let mut quote_dropped = 0usize;
    let mut verifier_ran = false;
    let mut verifier_kept = 0usize;
    let mut verifier_dropped = 0usize;
    let mut all_cached = true;
    let mut completed_batches = 0usize;
    let mut batch_error: Option<String> = None;

    for (idx, chunk) in batches.iter().enumerate() {
        let remaining_ms = deadline
            .saturating_duration_since(Instant::now())
            .as_millis() as u64;
        let remaining_batches = (total_batches - idx) as u64;
        let batch_budget_ms = remaining_ms / remaining_batches.max(1);
        let (b_manifest, b_facts) = collect_linked_manifest(&real_root, &allowed_files, chunk);
        let b_delta = resolved_diff_base_sha.as_deref().and_then(|base_sha| {
            collect_prompt_security_delta(&real_root, base_sha, chunk, &b_manifest, &secrets)
        });
        let b_sel = select_review_checklists_with_delta(
            resolved_mode,
            chunk,
            &b_manifest,
            &b_facts,
            &changed_support_files,
            b_delta.as_deref(),
        );
        for cl in b_sel.checklists() {
            merged_checklist_set.insert(cl.clone());
        }
        for (cl, rs) in b_sel.reasons() {
            let entry = merged_reasons.entry(cl.clone()).or_default();
            for r in rs {
                if !entry.contains(r) {
                    entry.push(r.clone());
                }
            }
        }

        let mut runner = CliAiLintRunner {
            repo_root: &real_root,
            label: &prov_res.label,
            kind,
            command,
            prefix_args: &prov_res.prefix_args,
            provider_mode: prov_res.provider_mode,
            model,
            deadline,
            batch_budget_ms,
            reserve_pass2,
            env: opts.env,
            extra_env: &prov_res.extra_env,
            secrets: &secrets,
        };
        let b_res = run_adaptive_ai_lint(
            &AdaptiveAiLintRequest {
                real_root: &real_root,
                package_root: opts.package_root,
                allowed_files: &allowed_files,
                targets: chunk,
                changed_support_files: &changed_support_files,
                mode: resolved_mode,
                provider: &prov_res.label,
                model,
                verify_min: verify_min_override,
                max_findings: usize::MAX,
                use_cache: cache_dir.is_some(),
                cache_dir: cache_dir.as_deref(),
                workspace_policy: policy.as_ref(),
                secrets: &secrets,
                security_delta: b_delta.as_deref(),
            },
            &mut runner,
        );
        batch_cache_keys.push(b_res.cache_key.clone());
        if let Some(err) = b_res.error {
            all_cached = false;
            batch_error = Some(format!("batch {}/{total_batches}: {err}", idx + 1));
            break;
        }
        completed_batches += 1;
        all_cached &= b_res.cache_hit;
        raw_candidates += b_res.raw_candidates;
        quote_verified += b_res.quote_verified;
        quote_dropped += b_res.quote_dropped;
        verifier_ran |= b_res.verifier_ran;
        verifier_kept += b_res.verifier_kept;
        verifier_dropped += b_res.verifier_dropped;
        all_findings.extend(b_res.findings);
    }

    let mut capped = rank_and_cap_findings(&all_findings, max_findings);
    for (idx, finding) in capped.findings.iter_mut().enumerate() {
        finding.id = format!("C{}", idx + 1);
    }
    let merged_checklists: Vec<String> = REVIEW_CHECKLISTS
        .iter()
        .filter(|cl| merged_checklist_set.contains(**cl))
        .map(|cl| (*cl).to_string())
        .collect();
    let combined_cache_key = sha256_hex(batch_cache_keys.join(":").as_bytes());
    let ai_status = if batch_error.is_some() {
        if completed_batches > 0 {
            "incomplete"
        } else {
            "unavailable"
        }
    } else if all_cached {
        "cached"
    } else {
        "ok"
    };

    emit_adaptive_ai_lint_output(
        as_json,
        resolved_mode,
        &prov_res.label,
        prov_res.provider_mode,
        model,
        all_cached && batch_error.is_none(),
        &combined_cache_key,
        ai_status,
        batch_error.as_deref(),
        &merged_checklists,
        &merged_reasons,
        &targets,
        &manifest,
        &graph_facts,
        serde_json::json!({
            "raw_candidates": raw_candidates,
            "quote_verified": quote_verified,
            "quote_dropped": quote_dropped,
            "verifier_ran": verifier_ran,
            "verifier_kept": verifier_kept,
            "verifier_dropped": verifier_dropped,
            "cap7_dropped": capped.cap7_dropped,
            "final_count": capped.findings.len(),
        }),
        &capped.findings,
        &off_out,
        &secrets,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[cfg(unix)]
    fn write_exec(path: &Path) {
        use std::os::unix::fs::PermissionsExt;
        fs::write(path, "#!/bin/sh\nexit 0\n").unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    #[test]
    fn sanitize_provider_error_line_picks_last_line_redacts_and_bounds() {
        let echoed_prompt = "=== TARGET FILES ===\n".repeat(500);
        let stderr = format!(
            "{echoed_prompt}\nwarning: bwrap\n\x1b[31mERROR: 401 Unauthorized token=sk-supersecret123456\x1b[0m\n---\n"
        );
        let secrets = vec!["sk-supersecret123456".to_string()];
        let out = sanitize_provider_error_line(&stderr, "", &secrets);
        assert!(
            out.contains("ERROR: 401 Unauthorized"),
            "expected final error line, got: {out}"
        );
        assert!(
            !out.contains("sk-supersecret123456"),
            "secret must be redacted: {out}"
        );
        assert!(
            !out.contains("=== TARGET FILES ==="),
            "echoed prompt must not leak: {out}"
        );
        assert!(!out.contains('\n'), "must be single line: {out}");
        assert!(out.chars().count() <= MAX_PROVIDER_ERROR_LINE_CHARS);

        let huge_line = "E".repeat(600);
        let bounded = sanitize_provider_error_line(&huge_line, "", &[]);
        assert_eq!(bounded.chars().count(), MAX_PROVIDER_ERROR_LINE_CHARS);
        assert!(bounded.ends_with("..."));
    }

    #[test]
    fn compute_pass_timeout_reserves_40_percent_for_pass2() {
        let total_5m = DEFAULT_AI_LINT_TIMEOUT_MIN * 60_000;
        assert_eq!(total_5m, 300_000);
        // Pass 1 gets 60% = 180s, reserving 40% = 120s for Pass 2
        assert_eq!(
            compute_pass_timeout_ms(total_5m, total_5m, true, true),
            180_000
        );
        // After Pass 1 uses all 180s, Pass 2 still has 120s (40%) remaining
        assert_eq!(
            compute_pass_timeout_ms(120_000, total_5m, true, false),
            120_000
        );
        // In single mode (no Pass 2), Pass 1 gets 100%
        assert_eq!(
            compute_pass_timeout_ms(total_5m, total_5m, false, true),
            300_000
        );
    }

    #[test]
    fn format_summary_line_includes_provider_mode_and_cache() {
        assert_eq!(
            format_summary_line("pdd-codex", Some("cloud"), false, None, 3, 3, 2),
            "AI lint: 2 finding(s) (pdd-codex, cloud, 3 checklist(s))."
        );
        assert_eq!(
            format_summary_line("claude", Some("personal"), true, None, 2, 2, 0),
            "AI lint OK (claude, personal, 2 checklist(s), 0 findings, cached)."
        );
        assert_eq!(
            format_summary_line("pdd-codex", Some("cloud"), false, None, 0, 0, 0),
            "AI lint OK (pdd-codex, cloud, 0 targets, 0 findings)."
        );
    }

    #[cfg(unix)]
    #[test]
    fn cloud_providers_require_enrollment_and_invoke_pdd_wrapper() {
        let tmp = tempdir().unwrap();
        let bin = tmp.path().join("bin");
        let state = tmp.path().join("state");
        let home = tmp.path().join("home");
        fs::create_dir_all(&bin).unwrap();
        fs::create_dir_all(&state).unwrap();
        fs::create_dir_all(&home).unwrap();
        for tool in ["codex", "claude", "agy"] {
            write_exec(&bin.join(tool));
        }
        let mut env = BTreeMap::new();
        env.insert("PATH".to_string(), bin.display().to_string());
        env.insert("HOME".to_string(), home.display().to_string());
        env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());

        let fake_pdd = PathBuf::from("/fake/bin/pdd");

        // Unenrolled: explicit pdd-codex / pdd-claude / pdd-agy must report unavailable visibly.
        for prov in ["pdd-codex", "pdd-claude", "pdd-agy"] {
            let res = resolve_ai_provider(prov, &env, Some(&fake_pdd), false).unwrap();
            assert!(
                !res.available,
                "{prov} should be unavailable when unenrolled"
            );
            assert_eq!(res.provider_mode, Some("cloud"));
            assert!(res
                .unavailable_reason
                .as_deref()
                .unwrap_or("")
                .contains("not enrolled"));
        }

        // Enrolled for codex, claude, agy with NO personal auth:
        fs::write(
            state.join("accounts-state.json"),
            r#"{"version":1,"enrolled":true,"providers":["codex","claude","agy"],"active":{}}"#,
        )
        .unwrap();

        for (prov, subcmd) in [
            ("pdd-codex", "codex"),
            ("pdd-claude", "claude"),
            ("pdd-agy", "agy"),
        ] {
            let res = resolve_ai_provider(prov, &env, Some(&fake_pdd), false).unwrap();
            assert!(res.available, "{prov} should be available when enrolled");
            assert_eq!(res.label, prov);
            assert_eq!(res.provider_mode, Some("cloud"));
            assert_eq!(res.command.as_deref(), Some("/fake/bin/pdd"));
            assert_eq!(res.prefix_args, vec![subcmd.to_string()]);
            assert!(!res.extra_env.contains_key("PDD_CLOUD_STEP_ISOLATED"));
        }

        // Auto without personal auth falls back to enrolled `pdd-codex` (cloud).
        let auto_cloud = resolve_ai_provider("auto", &env, Some(&fake_pdd), false).unwrap();
        assert!(auto_cloud.available);
        assert_eq!(auto_cloud.label, "pdd-codex");
        assert_eq!(auto_cloud.provider_mode, Some("cloud"));
        assert_eq!(auto_cloud.command.as_deref(), Some("/fake/bin/pdd"));
        assert_eq!(auto_cloud.prefix_args, vec!["codex".to_string()]);

        // Adding personal ~/.codex/auth.json makes `auto` prefer personal `codex`.
        fs::create_dir_all(home.join(".codex")).unwrap();
        fs::write(home.join(".codex/auth.json"), r#"{"tokens":{}}"#).unwrap();
        let auto_personal = resolve_ai_provider("auto", &env, Some(&fake_pdd), false).unwrap();
        assert!(auto_personal.available);
        assert_eq!(auto_personal.label, "codex");
        assert_eq!(auto_personal.provider_mode, Some("personal"));
        assert_eq!(auto_personal.command.as_deref(), Some("codex"));
        assert!(auto_personal.prefix_args.is_empty());
        assert_eq!(
            auto_personal
                .extra_env
                .get("PDD_CLOUD_STEP_ISOLATED")
                .map(String::as_str),
            Some("1")
        );

        // Standalone retired `gemini` remains rejected.
        assert!(resolve_ai_provider("gemini", &env, Some(&fake_pdd), false).is_err());
    }
}

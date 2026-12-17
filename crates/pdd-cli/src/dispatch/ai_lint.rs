// Prompt: prompts/cli/ai-lint.prompt.md

//! Adaptive AI lint dispatch, provider selection, and host plumbing.

use super::readonly_agent::{
    build_readonly_agent_args, extract_json_object, scrub_readonly_env, READONLY_PROVIDERS,
};
use super::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_core::discovery::discover_project;
use pdd_core::workspace::load_workspace_policy;
use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::redact::known_secret_values;
use pdd_infra::redact::{cause_text, redact_secrets};
use pdd_infra::subprocess::run_command_with_stdin;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_lint::ai_lint::{
    apply_verifier_decisions, build_adaptive_lint_prompt_with_delta, build_ai_lint_target,
    build_verifier_prompt, collect_linked_manifest, collect_prompt_security_delta,
    compute_ai_lint_cache_key_with_delta, find_architecture_docs, is_ai_lint_primary_path,
    load_checklist_docs, pass1_json_schema, rank_and_cap_findings, read_ai_lint_cache,
    resolve_ai_lint_cache_dir, run_adaptive_ai_lint, select_diff_targets,
    select_review_checklists_with_delta, should_run_second_eyes_verifier, verifier_json_schema,
    verify_candidate_findings, write_ai_lint_cache, AdaptiveAiLintRequest, AdaptiveAiLintResult,
    AiLintModelRunner, VerifierDecision, AI_LINT_CACHE_SCHEMA, AI_LINT_MODES, MAX_AI_LINT_FINDINGS,
};
use pdd_lint::rules::diff_spotlight::run_diff_spotlight_with_options;
use pdd_lint::runner::{run_local_lint_buffered_with_warning_limit, LocalLintRequest};
use pdd_setup::mcp::{load_agent_definitions, AgentDefinition};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

const MAX_PLUMBING_BYTES: usize = 4 * 1024 * 1024;

struct CliAiLintRunner<'a> {
    /// The reviewer reads the real repository with read-only tools.
    repo_root: &'a Path,
    label: &'a str,
    kind: &'static str,
    command: &'a str,
    model: Option<&'a str>,
    timeout_ms: u64,
    env: &'a BTreeMap<String, String>,
    extra_env: &'a BTreeMap<String, String>,
    secrets: &'a [String],
}

impl CliAiLintRunner<'_> {
    /// `key` is the field the answer must hold; provider envelopes such as Claude's
    /// `{"result": "..."}` are unwrapped until it appears.
    fn invoke_json(&self, prompt: &str, key: &str) -> Result<Value, String> {
        // The temporary folder holds only the provider's output file.
        let scratch =
            tempfile::tempdir().map_err(|e| format!("Failed to create AI lint temp dir: {e}"))?;
        let output_file = (self.kind == "codex").then(|| scratch.path().join("last-message.json"));
        let (default_bin, args) =
            build_readonly_agent_args(self.kind, self.model, false, output_file.as_deref(), None)?;
        let bin = if self.command.trim().is_empty() {
            default_bin.as_str()
        } else {
            self.command
        };
        let mut clean_env = scrub_readonly_env(self.env, self.kind);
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
            &args,
            self.repo_root,
            &clean_env,
            Some(input.as_bytes()),
            self.timeout_ms,
        );
        if !res.ok() {
            let detail = if res.stderr().trim().is_empty() {
                res.stdout().trim()
            } else {
                res.stderr().trim()
            };
            return Err(format!(
                "AI lint provider {} failed (exit {:?}): {}",
                self.label,
                res.exit_code(),
                redact_secrets(detail, self.secrets)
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
        self.invoke_json(prompt, "findings")
    }

    fn run_verifier(&mut self, prompt: &str, _schema: &Value) -> Result<Value, String> {
        self.invoke_json(prompt, "decisions")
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
    let in_gemini = env.iter().any(|(k, v)| {
        k.to_ascii_uppercase().starts_with("GEMINI_CLI_SESSION") && !v.trim().is_empty()
    });
    if in_gemini {
        return Some("gemini");
    }
    None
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

struct ResolvedAiProvider {
    available: bool,
    label: String,
    kind: Option<&'static str>,
    command: Option<String>,
    provider_mode: Option<&'static str>,
    extra_env: BTreeMap<String, String>,
    unavailable_reason: Option<String>,
}

fn resolve_ai_provider(
    provider_raw: &str,
    env: &BTreeMap<String, String>,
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
        let mut extra_env = BTreeMap::new();
        extra_env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
        if !has_bin(kind) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: kind.to_string(),
                kind: Some(kind),
                command: Some(kind.to_string()),
                provider_mode: Some("personal"),
                extra_env,
                unavailable_reason: Some(format!(
                    "AI CLI \"{kind}\" was not found on PATH. Install \"{kind}\" or choose another tool with --provider."
                )),
            });
        }
        return Ok(ResolvedAiProvider {
            available: true,
            label: kind.to_string(),
            kind: Some(kind),
            command: Some(kind.to_string()),
            provider_mode: Some("personal"),
            extra_env,
            unavailable_reason: None,
        });
    }

    // 2. Cloud pool providers: pdd-codex | pdd-claude
    if let Some(kind) = match chosen_lower.as_str() {
        "pdd-codex" => Some("codex"),
        "pdd-claude" => Some("claude"),
        _ => None,
    } {
        if !has_bin(kind) {
            return Ok(ResolvedAiProvider {
                available: false,
                label: chosen_lower.clone(),
                kind: Some(kind),
                command: Some(kind.to_string()),
                provider_mode: Some("cloud"),
                extra_env: BTreeMap::new(),
                unavailable_reason: Some(format!(
                    "{chosen_lower} requires \"{kind}\" on PATH. Install \"{kind}\" or choose another tool with --provider."
                )),
            });
        }
        return Ok(ResolvedAiProvider {
            available: true,
            label: chosen_lower,
            kind: Some(kind),
            command: Some(kind.to_string()),
            provider_mode: Some("cloud"),
            extra_env: BTreeMap::new(),
            unavailable_reason: None,
        });
    }

    // 3. Auto-detection
    if chosen_lower == "auto" {
        let mut extra_env = BTreeMap::new();
        extra_env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
        if let Some(host_kind) = detect_host_session_provider(env) {
            if command_on_path(host_kind, env) {
                return Ok(ResolvedAiProvider {
                    available: true,
                    label: host_kind.to_string(),
                    kind: Some(host_kind),
                    command: Some(host_kind.to_string()),
                    provider_mode: Some("personal"),
                    extra_env,
                    unavailable_reason: None,
                });
            }
        }
        for cand in ["codex", "claude", "gemini"] {
            if command_on_path(cand, env) {
                return Ok(ResolvedAiProvider {
                    available: true,
                    label: cand.to_string(),
                    kind: Some(cand),
                    command: Some(cand.to_string()),
                    provider_mode: Some("personal"),
                    extra_env,
                    unavailable_reason: None,
                });
            }
        }
        return Ok(ResolvedAiProvider {
            available: false,
            label: "auto".to_string(),
            kind: None,
            command: None,
            provider_mode: None,
            extra_env: BTreeMap::new(),
            unavailable_reason: Some(
                "No supported AI CLI provider (codex, claude, gemini) found on PATH; offline checks passed (advisory exit 0).".to_string()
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
            provider_mode: Some("personal"),
            extra_env,
            unavailable_reason: None,
        });
    }

    Err(format!(
        "Unsupported --provider value \"{provider_raw}\". Choose one of: auto, {}, pdd-codex, pdd-claude, or an entry from ~/.config/pdd/agents.json.",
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
    targets: &[pdd_lint::ai_lint::AiLintTarget],
    manifest: &pdd_lint::ai_lint::LinkedManifest,
    graph_facts: &pdd_lint::ai_lint::GraphFacts,
    funnel: Value,
    findings: &[pdd_lint::ai_lint::VerifiedAiFinding],
    off_out: &str,
    secrets: &[String],
) -> i32 {
    let clean_warning = ai_warning.map(|w| redact_secrets(w, secrets));
    let summary_line = if let Some(ref warn) = clean_warning {
        format!("AI lint incomplete/unavailable ({provider_label}): {warn}")
    } else if findings.is_empty() {
        format!(
            "AI lint OK ({}, {} checklist(s), 0 findings).",
            provider_label,
            checklists.len()
        )
    } else {
        format!(
            "AI lint: {} finding(s) ({}, {} checklist(s)).",
            findings.len(),
            provider_label,
            checklists.len()
        )
    };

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
    } else if findings.is_empty() {
        let _ = write_stdout_epipe_safe(&format!("{summary_line}\n"));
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
    }
    0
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
    let prov_res = match resolve_ai_provider(provider_raw, opts.env, is_plumbing) {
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
    let mut resolved_diff_base_sha: Option<String> = None;
    let candidate_paths: Vec<(String, bool)> = if !plan.operands.is_empty() {
        if let Some(diff) = diff_opt {
            let base = diff
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .or(base_ref.map(str::trim).filter(|s| !s.is_empty()));
            let spot = run_diff_spotlight_with_options(&real_root, base, None, false);
            resolved_diff_base_sha = spot.base_sha().map(String::from);
        }
        plan.operands
            .iter()
            .map(|op| {
                let rel =
                    pdd_core::ownership::normalize_candidate_rel(&real_root, &real_cwd.join(op))
                        .unwrap_or_else(|| op.trim_start_matches("./").to_string());
                (rel, false)
            })
            .collect()
    } else if let Some(diff) = diff_opt {
        // `--diff` reviews only the changed primary files; the rest route checklists.
        let base = diff
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .or(base_ref.map(str::trim).filter(|s| !s.is_empty()));
        let spot = run_diff_spotlight_with_options(&real_root, base, None, false);
        resolved_diff_base_sha = spot.base_sha().map(String::from);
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
        allowed_files
            .iter()
            .filter(|rel| is_ai_lint_primary_path(rel, &arch_docs))
            .map(|rel| (rel.clone(), false))
            .collect()
    };
    let targets: Vec<_> = candidate_paths
        .iter()
        .filter_map(|(rel, is_new)| build_ai_lint_target(&real_root, rel, *is_new))
        .collect();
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
        let cached = cache_dir
            .as_deref()
            .and_then(|d| read_ai_lint_cache(d, &cache_key));
        let prompt = build_adaptive_lint_prompt_with_delta(
            &targets,
            &checklist_docs,
            &manifest,
            &graph_facts,
            &secrets,
            security_delta.as_deref(),
        );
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
        let policy = load_workspace_policy(&real_root).ok();
        let qv = verify_candidate_findings(&real_root, &raw_findings, policy.as_ref(), false);
        let needs_verify =
            should_run_second_eyes_verifier(&qv.verified, resolved_mode, verify_min_override);
        let verify_prompt = if needs_verify {
            build_verifier_prompt(&qv.verified, &targets, &manifest, &secrets)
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

        let policy = load_workspace_policy(&real_root).ok();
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
        .unwrap_or(10);
    let mut runner = CliAiLintRunner {
        repo_root: &real_root,
        label: &prov_res.label,
        kind,
        command,
        model,
        timeout_ms: timeout_min.saturating_mul(60_000),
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
            workspace_policy: None,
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
    emit_adaptive_ai_lint_output(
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
    )
}

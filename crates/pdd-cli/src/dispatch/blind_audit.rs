// Prompt: prompts/cli/blind-audit.prompt.md

//! CLI dispatch for `pdd audit --blind`: mechanically isolated blind-consumer oracle.

use super::readonly_agent::{
    build_readonly_agent_args_with_effort, extract_json_object, scrub_readonly_env,
    validate_readonly_effort,
};
use super::{find_local_project_root, RunCliOptions};
use crate::parser::{OptionValue, ParsedPlan};
use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::redact::{known_secret_values, redact_secrets};
use pdd_infra::subprocess::{run_command_with_stdin, write_stderr_safe, write_stdout_epipe_safe};
use pdd_prove::blind_audit::probes::{
    execute_repro_scripts, generate_blind_canary, promote_verified_repros, run_live_blackbox_probes,
};
use pdd_prove::blind_audit::sandbox::{
    collect_repo_blind_surface, export_blind_bundle, persist_cached_receipt,
    validate_safe_output_path, ReadonlyBlindSandbox,
};
use pdd_prove::blind_audit::{
    evaluate_repro_gate, format_human_report, scan_blackbox_surface, sort_and_number_findings,
    summarize_findings, BlindAuditEvidence, BlindAuditFinding, BlindAuditOracleInfo,
    BlindAuditReport, BlindAuditRepro, BlindAuditReproGate, DiscoveredSurfaces, PublicDocInput,
    ScanBlackboxRequest, BLIND_AUDIT_REPORT_SCHEMA, DEFAULT_COLD_START_SLA_MS,
    MAX_COLD_START_SLA_MS, MIN_COLD_START_SLA_MS,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const DEFAULT_AUDIT_TIMEOUT_MIN: u64 = 5;
const MAX_PROMPT_DOC_BYTES: usize = 32 * 1024;
const MAX_PROMPT_TOTAL_BYTES: usize = 160 * 1024;

const ALLOWED_AI_CATEGORIES: &[&str] = &[
    "canary-leak",
    "cold-start-sla",
    "surface-missing",
    "doc-cli-parity",
    "template-leak",
    "fixture-leak",
    "protocol-conformance",
    "security-invariant",
    "isolation-violation",
];

fn opt_flag(plan: &ParsedPlan, name: &str) -> bool {
    plan.options.get(name).is_some_and(OptionValue::is_flag)
}

fn opt_str<'a>(plan: &'a ParsedPlan, name: &str) -> Option<&'a str> {
    plan.options
        .get(name)
        .and_then(OptionValue::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
}

fn opt_int(plan: &ParsedPlan, name: &str) -> Option<i64> {
    plan.options
        .get(name)
        .and_then(OptionValue::as_str)
        .and_then(|s| s.trim().parse::<i64>().ok())
}

fn opt_list(plan: &ParsedPlan, name: &str) -> Vec<String> {
    match plan.options.get(name) {
        Some(OptionValue::List(v)) => v.clone(),
        Some(OptionValue::Text(s)) => vec![s.clone()],
        _ => Vec::new(),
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

fn resolve_blind_provider(
    requested: &str,
    opts: &RunCliOptions<'_>,
) -> Result<(String, String, Vec<String>), String> {
    let low = requested.trim().to_ascii_lowercase();
    let resolve_kind = |kind: &str, cloud_wrapper: bool| -> Option<(String, String, Vec<String>)> {
        if cloud_wrapper {
            let bin = opts
                .current_bin
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|| "pdd".to_string());
            return Some((kind.to_string(), bin, vec![kind.to_string()]));
        }
        let override_key = match kind {
            "codex" => Some("PDD_CODEX_BIN"),
            "claude" => Some("PDD_CLAUDE_BIN"),
            "agy" => Some("PDD_AGY_BIN"),
            _ => None,
        };
        if let Some(ov) = override_key
            .and_then(|k| opts.env.get(k))
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
        {
            if command_on_path(ov, opts.env) {
                return Some((kind.to_string(), ov.to_string(), Vec::new()));
            }
            return None;
        }
        if command_on_path(kind, opts.env) {
            return Some((kind.to_string(), kind.to_string(), Vec::new()));
        }
        None
    };

    match low.as_str() {
        "auto" => {
            for kind in ["codex", "claude", "agy"] {
                if let Some(found) = resolve_kind(kind, false) {
                    return Ok(found);
                }
            }
            Err(
                "No read-only AI provider (codex, claude, agy) was found on PATH for --provider auto."
                    .to_string(),
            )
        }
        "codex" | "claude" | "agy" => resolve_kind(&low, false)
            .ok_or_else(|| format!("Requested --provider \"{low}\" is not installed on PATH.")),
        "pdd-codex" => Ok(resolve_kind("codex", true).expect("wrapper")),
        "pdd-claude" => Ok(resolve_kind("claude", true).expect("wrapper")),
        "pdd-agy" => Ok(resolve_kind("agy", true).expect("wrapper")),
        _ => Err(format!(
            "Unsupported --provider \"{requested}\". Choose auto, codex, claude, agy, pdd-codex, pdd-claude, or pdd-agy."
        )),
    }
}

fn build_blind_oracle_prompt(
    manifest_sha: &str,
    public_docs: &[PublicDocInput],
    discovered_files: &BTreeMap<String, Vec<u8>>,
    canaries_redacted: &[String],
) -> String {
    let mut prompt = String::new();
    prompt.push_str(
        "You are a mechanically isolated BLIND-CONSUMER ORACLE auditing a product strictly from public deliverables and live discovered black-box surfaces.\n\
         You have ZERO access to internal source code, private tests, prompts, or Git history.\n\
         Evaluate strictly from an external consumer's perspective and anti-laundering base security invariants:\n\
         1. Missing advertised HTTP/SSE routes, OAuth 2.1 discovery routes (/.well-known/oauth-protected-resource, /.well-known/oauth-authorization-server), or Streamable HTTP MCP methods/tools.\n\
         2. Cross-surface doc-to-CLI parity gaps where README/landing docs advertise commands or flags missing from live --help.\n\
         3. Security invariants: 0-height JPEG DNL handling, unbracketed terminal paste injection, unauthenticated same-UID local-socket IPC calls, forged post-tool receipt payloads, cross-channel data leaks, or unresolved template/fixture leaks.\n\
         4. Only cite exact `source` paths present in the BLIND SURFACE MANIFEST or `_discovered/*` below.\n\
         5. Never echo raw secrets or canary tokens.\n\n",
    );
    prompt.push_str(&format!("BLIND SURFACE MANIFEST SHA-256: {manifest_sha}\n"));
    if !canaries_redacted.is_empty() {
        prompt.push_str(&format!(
            "ACTIVE REDACTED CANARIES: {}\n",
            canaries_redacted.join(", ")
        ));
    }
    prompt.push_str("\n=== PUBLIC DELIVERABLES ===\n");
    let mut total = 0usize;
    for doc in public_docs {
        if total >= MAX_PROMPT_TOTAL_BYTES {
            break;
        }
        let slice_len = doc.text.len().min(MAX_PROMPT_DOC_BYTES);
        let mut end = slice_len;
        while end > 0 && !doc.text.is_char_boundary(end) {
            end -= 1;
        }
        let excerpt = &doc.text[..end];
        prompt.push_str(&format!("\n--- FILE: {} ---\n{}\n", doc.path, excerpt));
        total += excerpt.len();
    }
    if !discovered_files.is_empty() {
        prompt.push_str("\n=== LIVE DISCOVERED SURFACES ===\n");
        for (name, bytes) in discovered_files {
            if total >= MAX_PROMPT_TOTAL_BYTES {
                break;
            }
            let text = String::from_utf8_lossy(bytes);
            let slice_len = text.len().min(MAX_PROMPT_DOC_BYTES);
            let mut end = slice_len;
            while end > 0 && !text.is_char_boundary(end) {
                end -= 1;
            }
            let excerpt = &text[..end];
            prompt.push_str(&format!("\n--- FILE: _discovered/{name} ---\n{excerpt}\n"));
            total += excerpt.len();
        }
    }
    prompt.push_str(
        "\nReturn ONLY one JSON object matching:\n\
         {\"findings\":[{\"severity\":\"critical|high|medium|low|info\",\"category\":\"surface-missing|doc-cli-parity|protocol-conformance|security-invariant|template-leak|fixture-leak|canary-leak|cold-start-sla\",\"title\":\"...\",\"summary\":\"...\",\"source\":\"exact path from manifest or _discovered/...\",\"line\":1,\"excerpt\":\"...\",\"recommendation\":\"...\"}]}\n",
    );
    prompt
}

fn parse_verified_ai_findings(
    raw_obj: &serde_json::Map<String, Value>,
    valid_sources: &BTreeSet<String>,
    raw_canaries: &[String],
) -> Vec<BlindAuditFinding> {
    let Some(arr) = raw_obj.get("findings").and_then(Value::as_array) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in arr {
        let Some(o) = item.as_object() else {
            continue;
        };
        let source = o
            .get("source")
            .and_then(Value::as_str)
            .map(str::trim)
            .unwrap_or("");
        if source.is_empty() || !valid_sources.contains(source) {
            // Drop any finding that cites a path outside the isolated blind surface!
            continue;
        }
        let sev_raw = o
            .get("severity")
            .and_then(Value::as_str)
            .unwrap_or("medium")
            .trim()
            .to_ascii_lowercase();
        let severity = match sev_raw.as_str() {
            "critical" | "high" | "medium" | "low" | "info" => sev_raw,
            _ => "medium".to_string(),
        };
        let cat_raw = o
            .get("category")
            .and_then(Value::as_str)
            .unwrap_or("security-invariant")
            .trim()
            .to_ascii_lowercase();
        let category = if ALLOWED_AI_CATEGORIES.contains(&cat_raw.as_str()) {
            cat_raw
        } else {
            "security-invariant".to_string()
        };
        let scrub = |s: &str| redact_secrets(s, raw_canaries);
        let title = scrub(
            o.get("title")
                .and_then(Value::as_str)
                .unwrap_or("Blind-consumer finding"),
        );
        let summary = scrub(
            o.get("summary")
                .and_then(Value::as_str)
                .unwrap_or("Consumer-visible defect detected in blind surface."),
        );
        let excerpt = scrub(o.get("excerpt").and_then(Value::as_str).unwrap_or(source));
        let recommendation = scrub(
            o.get("recommendation")
                .and_then(Value::as_str)
                .unwrap_or("Address the consumer-visible gap and add a regression reproducer."),
        );
        let line = o
            .get("line")
            .and_then(Value::as_u64)
            .map(|n| n as usize)
            .filter(|&n| n > 0);
        out.push(BlindAuditFinding {
            id: String::new(),
            severity,
            category,
            title,
            summary,
            evidence: vec![BlindAuditEvidence {
                source: source.to_string(),
                line,
                excerpt,
            }],
            repro: BlindAuditRepro::not_required(),
            recommendation,
        });
    }
    out
}

struct BlindAiOracleRequest<'a> {
    provider_req: &'a str,
    model: Option<&'a str>,
    effort: Option<&'a str>,
    timeout_min: u64,
    sandbox_dir: &'a Path,
    prompt_text: &'a str,
    valid_sources: &'a BTreeSet<String>,
    raw_canaries: &'a [String],
}

fn invoke_blind_ai_oracle(
    req: &BlindAiOracleRequest<'_>,
    opts: &RunCliOptions<'_>,
) -> Result<(String, Vec<BlindAuditFinding>), String> {
    let (kind, bin, mut prefix_args) = resolve_blind_provider(req.provider_req, opts)?;
    let out_tmp = if kind == "codex" {
        tempfile::NamedTempFile::new().ok()
    } else {
        None
    };
    let out_file = out_tmp.as_ref().map(|t| t.path());
    let (_, agent_args) =
        build_readonly_agent_args_with_effort(&kind, req.model, req.effort, false, out_file)?;
    prefix_args.extend(agent_args);

    let scrubbed = scrub_readonly_env(opts.env, &kind);
    let timeout_ms = req.timeout_min.saturating_mul(60_000);
    let stdin_payload = if kind == "agy" {
        serde_json::json!({
            "event": "user",
            "message": req.prompt_text,
        })
        .to_string()
            + "\n"
    } else {
        req.prompt_text.to_string()
    };

    // CRITICAL ISOLATION BOUNDARY: `cwd` is strictly the read-only isolated blind temp sandbox!
    let res = run_command_with_stdin(
        &bin,
        &prefix_args,
        req.sandbox_dir,
        &scrubbed,
        Some(stdin_payload.as_bytes()),
        timeout_ms,
    );
    if !res.ok() {
        let secrets = known_secret_values(opts.env, req.raw_canaries);
        let err_msg = redact_secrets(
            if res.stderr().trim().is_empty() {
                res.stdout()
            } else {
                res.stderr()
            },
            &secrets,
        );
        let first_line = err_msg
            .lines()
            .rev()
            .find(|l| !l.trim().is_empty())
            .unwrap_or("provider failed")
            .trim();
        return Err(format!("AI blind oracle ({kind}) failed: {first_line}"));
    }

    let raw_text = out_file
        .and_then(|p| fs::read_to_string(p).ok())
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| res.stdout().to_string());
    let extracted_text = if kind == "agy" {
        if let Ok(Value::Object(obj)) = serde_json::from_str(&raw_text) {
            if !obj.contains_key("event") && obj.contains_key("findings") {
                return Ok((
                    kind,
                    parse_verified_ai_findings(&obj, req.valid_sources, req.raw_canaries),
                ));
            }
        }
        raw_text
            .lines()
            .rev()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .find(|ev| ev["event"] == "result")
            .filter(|ev| ev["result"]["status"] == "SUCCESS")
            .and_then(|ev| ev["result"]["response"].as_str().map(str::to_owned))
            .ok_or_else(|| "AI blind oracle (agy) returned no successful result.".to_string())?
    } else {
        raw_text
    };

    let obj = extract_json_object(&extracted_text, |m| m.contains_key("findings"))
        .ok_or_else(|| format!("AI blind oracle ({kind}) returned non-JSON output."))?;
    let findings = parse_verified_ai_findings(&obj, req.valid_sources, req.raw_canaries);
    Ok((kind, findings))
}

pub fn dispatch_blind_audit(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    if !opt_flag(plan, "--blind") {
        write_stderr_safe(
            "pdd audit requires --blind for mechanically isolated blind-consumer verification. Run pdd audit --help.\n",
        );
        return 2;
    }

    let dry_run = opt_flag(plan, "--dry-run");
    let json_mode = opt_flag(plan, "--json");
    let include_stories = opt_flag(plan, "--include-stories");
    let inject_canaries = opt_flag(plan, "--inject-canaries");
    let require_repro = opt_flag(plan, "--require-repro");
    let promote_repros = opt_flag(plan, "--promote-repros");
    let export_bundle = opt_str(plan, "--export-bundle");
    let base_ref = opt_str(plan, "--base");
    let endpoint = opt_str(plan, "--endpoint");
    let mcp_url = opt_str(plan, "--mcp-url");
    let cli_bin = opt_str(plan, "--cli-bin");
    let repro_dir_opt = opt_str(plan, "--repro-dir");
    let receipt_out_opt = opt_str(plan, "--receipt-out");
    let provider_opt = opt_str(plan, "--provider");
    let model_opt = opt_str(plan, "--model");
    let effort_opt = opt_str(plan, "--effort");

    let cold_start_sla_ms = match opt_int(plan, "--cold-start-sla-ms") {
        Some(v) if v >= MIN_COLD_START_SLA_MS as i64 && v <= MAX_COLD_START_SLA_MS as i64 => {
            v as u64
        }
        Some(v) => {
            write_stderr_safe(&format!(
                "--cold-start-sla-ms must be between {MIN_COLD_START_SLA_MS} and {MAX_COLD_START_SLA_MS} (got {v}).\n"
            ));
            return 2;
        }
        None => DEFAULT_COLD_START_SLA_MS,
    };

    let timeout_min = match opt_int(plan, "--timeout") {
        Some(v) if (1..=120).contains(&v) => v as u64,
        Some(v) => {
            write_stderr_safe(&format!(
                "--timeout must be between 1 and 120 whole minutes (got {v}).\n"
            ));
            return 2;
        }
        None => DEFAULT_AUDIT_TIMEOUT_MIN,
    };

    if let Some(m) = model_opt {
        if m != m.trim()
            || m.starts_with('-')
            || m.chars().any(|c| (c as u32) <= 0x1f || (c as u32) == 0x7f)
        {
            write_stderr_safe(
                "Invalid --model value: must be nonblank without control characters or a leading dash.\n",
            );
            return 2;
        }
    }
    if let Some(e) = effort_opt {
        if let Err(msg) = validate_readonly_effort(e) {
            write_stderr_safe(&format!("{msg}\n"));
            return 2;
        }
    }

    let validated_receipt_out = match receipt_out_opt {
        Some(raw) => match validate_safe_output_path(opts.cwd, raw) {
            Ok(p) => Some(p),
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        },
        None => None,
    };

    let repo_root = find_local_project_root(opts.cwd).unwrap_or_else(|| opts.cwd.to_path_buf());

    // 1. Mechanically select ONLY public consumer deliverables (excluding code/tests/prompts/.git/symlinks).
    let collected = match collect_repo_blind_surface(&repo_root, base_ref, include_stories) {
        Ok(c) => c,
        Err(err) => {
            write_stderr_safe(&format!("{}\n", err.message));
            return err.exit_code;
        }
    };

    let public_docs: Vec<PublicDocInput> = collected
        .selection
        .manifest
        .files
        .iter()
        .filter_map(|f| {
            let bytes = collected.file_bytes.get(&f.path)?;
            let text = String::from_utf8_lossy(bytes).into_owned();
            Some(PublicDocInput {
                path: f.path.clone(),
                text,
            })
        })
        .collect();

    // 2. Assemble confidential canaries (never echoed raw in outputs).
    let mut canaries: Vec<String> = opt_list(plan, "--canary")
        .into_iter()
        .filter(|s| !s.is_empty())
        .collect();
    if inject_canaries {
        canaries.push(generate_blind_canary());
    }

    // 3. Run live black-box discovery probes (--endpoint / --mcp-url / --cli-bin).
    let probe_timeout_ms = timeout_min
        .saturating_mul(60_000)
        .min(cold_start_sla_ms.saturating_mul(4).max(15_000));
    let discovery = match run_live_blackbox_probes(
        endpoint,
        mcp_url,
        cli_bin,
        &public_docs,
        &canaries,
        probe_timeout_ms,
        opts.env,
    ) {
        Ok(d) => d,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return 2;
        }
    };

    // 4. Materialize OS-enforced read-only clean sandbox (`mkdtemp`) and verify zero leaks!
    let sandbox = match ReadonlyBlindSandbox::materialize(
        &collected.selection.manifest,
        &collected.file_bytes,
        &discovery.discovered_files,
    ) {
        Ok(sb) => sb,
        Err(err) => {
            write_stderr_safe(&format!("{}\n", err.message));
            return err.exit_code;
        }
    };

    // 5. Optional `--export-bundle PATH` for human/CI inspection of the exact blind workspace.
    let exported_str = match export_bundle {
        Some(raw) => match export_blind_bundle(
            &collected.selection.manifest,
            &collected.file_bytes,
            &discovery.discovered_files,
            opts.cwd,
            raw,
        ) {
            Ok(p) => Some(p.to_string_lossy().into_owned()),
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        },
        None => None,
    };

    // 6. Run deterministic black-box surface scanner.
    let scan_req = ScanBlackboxRequest {
        public_docs: public_docs.clone(),
        probes: discovery.probes,
        canaries: canaries.clone(),
        cold_start_sla_ms: Some(cold_start_sla_ms),
        cli_help_text: discovery.cli_help_text,
        cli_bin_name: discovery.cli_bin_name,
    };
    let mut findings = match scan_blackbox_surface(&scan_req) {
        Ok(res) => res.findings,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return 2;
        }
    };

    // 7. Live AI blind-consumer reviewer (skipped on `--dry-run`, invoked when `--provider` set).
    let mut provider_unavailable = false;
    let oracle_info = if dry_run {
        BlindAuditOracleInfo {
            mode: "offline-dry-run".to_string(),
            provider: provider_opt.map(String::from),
            model: model_opt.map(String::from),
            effort: effort_opt.map(String::from),
            status: "skipped-dry-run".to_string(),
            warning: None,
        }
    } else if let Some(prov_req) = provider_opt {
        let mut valid_sources: BTreeSet<String> = collected
            .selection
            .manifest
            .files
            .iter()
            .map(|f| f.path.clone())
            .collect();
        for name in discovery.discovered_files.keys() {
            valid_sources.insert(format!("_discovered/{name}"));
        }
        for pm in &discovery.probe_meta {
            valid_sources.insert(pm.target.clone());
        }
        let redacted_canaries: Vec<String> = canaries
            .iter()
            .map(|c| pdd_prove::blind_audit::redact_canary(c))
            .collect();
        let prompt_text = build_blind_oracle_prompt(
            &collected.selection.manifest.sha256,
            &public_docs,
            &discovery.discovered_files,
            &redacted_canaries,
        );
        let ai_req = BlindAiOracleRequest {
            provider_req: prov_req,
            model: model_opt,
            effort: effort_opt,
            timeout_min,
            sandbox_dir: sandbox.path(),
            prompt_text: &prompt_text,
            valid_sources: &valid_sources,
            raw_canaries: &canaries,
        };
        match invoke_blind_ai_oracle(&ai_req, opts) {
            Ok((resolved_kind, ai_findings)) => {
                findings.extend(ai_findings);
                sort_and_number_findings(&mut findings);
                BlindAuditOracleInfo {
                    mode: "ai-blind-consumer".to_string(),
                    provider: Some(resolved_kind),
                    model: model_opt.map(String::from),
                    effort: effort_opt.map(String::from),
                    status: "completed".to_string(),
                    warning: None,
                }
            }
            Err(err_msg) => {
                provider_unavailable = true;
                BlindAuditOracleInfo {
                    mode: "ai-blind-consumer".to_string(),
                    provider: Some(prov_req.to_string()),
                    model: model_opt.map(String::from),
                    effort: effort_opt.map(String::from),
                    status: "unavailable".to_string(),
                    warning: Some(err_msg),
                }
            }
        }
    } else {
        BlindAuditOracleInfo {
            mode: "deterministic-probes".to_string(),
            provider: None,
            model: model_opt.map(String::from),
            effort: effort_opt.map(String::from),
            status: "completed".to_string(),
            warning: None,
        }
    };

    // 8. Executable reproducer gate (`--require-repro`, optional `--promote-repros`).
    let repro_dir_path = repro_dir_opt.map(|r| {
        let p = Path::new(r);
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            opts.cwd.join(p)
        }
    });
    let repro_results = if require_repro {
        execute_repro_scripts(&findings, repro_dir_path.as_deref(), &repo_root, opts.env)
    } else {
        Vec::new()
    };
    let gate = evaluate_repro_gate(&findings, require_repro, &repro_results);
    let final_findings = gate.findings;

    if promote_repros && !dry_run {
        if let Err(err) = promote_verified_repros(&final_findings, &repo_root) {
            write_stderr_safe(&format!("Failed to promote verified repros: {err}\n"));
            return 1;
        }
    }

    let mut summary = summarize_findings(&final_findings);
    if provider_unavailable && summary.exit_code == 0 {
        summary.outcome = "Not proved".to_string();
        summary.exit_code = 3;
    }

    let report = BlindAuditReport {
        schema_version: BLIND_AUDIT_REPORT_SCHEMA.to_string(),
        mode: "blind-consumer".to_string(),
        dry_run,
        include_stories,
        head_sha: collected.head_sha,
        base_ref: base_ref.map(String::from),
        blind_surface_manifest: collected.selection.manifest,
        discovered_surfaces: DiscoveredSurfaces {
            endpoint: endpoint.map(String::from),
            mcp_url: mcp_url.map(String::from),
            cli_bin: cli_bin.map(String::from),
            cold_start_sla_ms,
            probes: discovery.probe_meta,
        },
        oracle: oracle_info,
        repro_gate: BlindAuditReproGate {
            required: require_repro,
            admitted: gate.admitted,
            rejected_unreproduced: gate.rejected_unreproduced,
        },
        summary: summary.clone(),
        findings: final_findings,
        export_path: exported_str,
    };

    let report_json = format!(
        "{}\n",
        serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_string())
    );

    // Persist cached receipt strictly on non-dry-run runs inside a repo (gitignored `.pdd/cache/`).
    if !dry_run && repo_root.join(".git").exists() {
        let _ = persist_cached_receipt(&repo_root, &report_json);
    }
    if let Some(ref out_path) = validated_receipt_out {
        if let Err(e) = write_atomic_private(out_path, report_json.as_bytes(), 0o700, 0o600) {
            write_stderr_safe(&format!(
                "Failed to write --receipt-out \"{}\": {e}\n",
                out_path.display()
            ));
            return 1;
        }
    }

    if json_mode {
        let _ = write_stdout_epipe_safe(&report_json);
    } else {
        let _ = write_stdout_epipe_safe(&format_human_report(&report));
        if let Some(ref warn) = report.oracle.warning {
            write_stderr_safe(&format!("{warn}\n"));
        }
    }

    // Explicitly drop sandbox so temp dir cleanup runs cleanly before process exit.
    drop(sandbox);
    summary.exit_code
}

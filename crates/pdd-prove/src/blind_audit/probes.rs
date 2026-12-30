// Prompt: prompts/cli/blind-audit.prompt.md

//! Live black-box discovery probes (`--endpoint`, `--mcp-url`, `--cli-bin`),
//! deterministic canary generation, and executable reproducer gate execution.

use super::{
    BlackboxProbeInput, BlindAuditFinding, DiscoveredProbeMeta, PublicDocInput, ReproResultInput,
};
use pdd_infra::blind_http::{send_blind_http_probe, validate_blind_probe_url};
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::redact::scrub_child_env;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::Instant;

pub struct LiveDiscoveryOutput {
    pub probes: Vec<BlackboxProbeInput>,
    pub probe_meta: Vec<DiscoveredProbeMeta>,
    pub discovered_files: BTreeMap<String, Vec<u8>>,
    pub cli_help_text: Option<String>,
    pub cli_bin_name: Option<String>,
}

/// Generates a deterministic-format high-entropy canary token for black-box leakage testing.
pub fn generate_blind_canary() -> String {
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seed = format!("pdd-blind-canary-{now}-{}", std::process::id());
    let digest = sha256_hex(seed.as_bytes());
    format!("PDD_BLIND_CANARY_{}", &digest[..20])
}

fn route_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\b(GET|POST|DELETE)\s+(/[A-Za-z0-9_.\-/]+)").expect("route regex")
    })
}

fn extract_declared_http_routes(public_docs: &[PublicDocInput]) -> Vec<(String, String)> {
    let mut routes: BTreeSet<(String, String)> = BTreeSet::new();
    let mut mentions_oauth = false;
    for doc in public_docs {
        let low = doc.text.to_ascii_lowercase();
        if low.contains("oauth") || low.contains(".well-known/oauth") {
            mentions_oauth = true;
        }
        for cap in route_re().captures_iter(&doc.text) {
            let method = cap[1].to_string();
            let path = cap[2].trim_end_matches(['.', ',', ')', '`']).to_string();
            // Skip templated path params for direct unparameterized black-box GET/DELETE smoke.
            if !path.contains('{') && !path.contains('<') && path.len() <= 128 {
                routes.insert((method, path));
            }
        }
    }
    if mentions_oauth {
        routes.insert((
            "GET".to_string(),
            "/.well-known/oauth-protected-resource".to_string(),
        ));
        routes.insert((
            "GET".to_string(),
            "/.well-known/oauth-authorization-server".to_string(),
        ));
    }
    routes.into_iter().take(24).collect()
}

/// Runs live black-box discovery probes against `--endpoint`, `--mcp-url`, and `--cli-bin`.
pub fn run_live_blackbox_probes(
    endpoint: Option<&str>,
    mcp_url: Option<&str>,
    cli_bin: Option<&str>,
    public_docs: &[PublicDocInput],
    canaries: &[String],
    timeout_ms: u64,
    env: &BTreeMap<String, String>,
) -> Result<LiveDiscoveryOutput, String> {
    let mut probes = Vec::new();
    let mut probe_meta = Vec::new();
    let mut discovered_files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut cli_help_text = None;
    let mut cli_bin_name = None;

    let canary_header = canaries.first().map(String::as_str);

    // 1. HTTP / OpenAPI / declared route discovery
    if let Some(raw_ep) = endpoint.map(str::trim).filter(|s| !s.is_empty()) {
        let base = validate_blind_probe_url(raw_ep)?;
        let mut headers = Vec::new();
        if let Some(c) = canary_header {
            headers.push(("x-pdd-blind-canary", c));
        }

        // Always discover /openapi.json first
        let openapi_url = format!("{base}/openapi.json");
        let resp = send_blind_http_probe("GET", &openapi_url, &headers, None, timeout_ms);
        if resp.ok && !resp.body.trim().is_empty() {
            discovered_files.insert("openapi.json".to_string(), resp.body.as_bytes().to_vec());
        }
        probe_meta.push(DiscoveredProbeMeta {
            surface: "http".to_string(),
            target: "GET /openapi.json".to_string(),
            status_code: resp.status_code,
            elapsed_ms: resp.elapsed_ms,
            ok: resp.ok,
        });
        probes.push(BlackboxProbeInput {
            surface: "http".to_string(),
            target: "GET /openapi.json".to_string(),
            status_code: resp.status_code,
            elapsed_ms: resp.elapsed_ms,
            body: resp.body,
            headers_text: resp.headers_text,
            ok: Some(resp.ok),
        });

        // Probe declared GET routes from PRD/contracts (e.g. GET /sse, /.well-known/oauth-*)
        for (method, path) in extract_declared_http_routes(public_docs) {
            if path == "/openapi.json" || method != "GET" {
                continue;
            }
            let target = format!("{method} {path}");
            let full_url = format!("{base}{path}");
            let r = send_blind_http_probe(&method, &full_url, &headers, None, timeout_ms);
            probe_meta.push(DiscoveredProbeMeta {
                surface: "http".to_string(),
                target: target.clone(),
                status_code: r.status_code,
                elapsed_ms: r.elapsed_ms,
                ok: r.ok,
            });
            probes.push(BlackboxProbeInput {
                surface: "http".to_string(),
                target,
                status_code: r.status_code,
                elapsed_ms: r.elapsed_ms,
                body: r.body,
                headers_text: r.headers_text,
                ok: Some(r.ok),
            });
        }
    }

    // 2. Live MCP Streamable HTTP / JSON-RPC discovery (initialize + tools/list)
    if let Some(raw_mcp) = mcp_url.map(str::trim).filter(|s| !s.is_empty()) {
        let url = validate_blind_probe_url(raw_mcp)?;
        let mut headers = Vec::new();
        if let Some(c) = canary_header {
            headers.push(("x-pdd-blind-canary", c));
        }

        let init_req = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2025-03-26",
                "capabilities": {},
                "clientInfo": { "name": "pdd-blind-audit", "version": "0.2.13" }
            }
        });
        let init_resp = send_blind_http_probe("POST", &url, &headers, Some(&init_req), timeout_ms);
        let init_valid_rpc = init_resp.ok
            && serde_json::from_str::<Value>(&init_resp.body)
                .ok()
                .is_some_and(|v| v.get("result").is_some());
        probe_meta.push(DiscoveredProbeMeta {
            surface: "mcp".to_string(),
            target: "MCP initialize".to_string(),
            status_code: init_resp.status_code,
            elapsed_ms: init_resp.elapsed_ms,
            ok: init_valid_rpc,
        });
        probes.push(BlackboxProbeInput {
            surface: "mcp".to_string(),
            target: "MCP initialize".to_string(),
            status_code: init_resp.status_code,
            elapsed_ms: init_resp.elapsed_ms,
            body: init_resp.body,
            headers_text: init_resp.headers_text,
            ok: Some(init_valid_rpc),
        });

        let list_req = json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/list",
            "params": {}
        });
        let list_resp = send_blind_http_probe("POST", &url, &headers, Some(&list_req), timeout_ms);
        let list_valid_rpc = list_resp.ok
            && serde_json::from_str::<Value>(&list_resp.body)
                .ok()
                .is_some_and(|v| v.get("result").is_some());
        if list_valid_rpc {
            discovered_files.insert(
                "mcp-tools.json".to_string(),
                list_resp.body.as_bytes().to_vec(),
            );
        }
        probe_meta.push(DiscoveredProbeMeta {
            surface: "mcp".to_string(),
            target: "MCP tools/list".to_string(),
            status_code: list_resp.status_code,
            elapsed_ms: list_resp.elapsed_ms,
            ok: list_valid_rpc,
        });
        probes.push(BlackboxProbeInput {
            surface: "mcp".to_string(),
            target: "MCP tools/list".to_string(),
            status_code: list_resp.status_code,
            elapsed_ms: list_resp.elapsed_ms,
            body: list_resp.body,
            headers_text: list_resp.headers_text,
            ok: Some(list_valid_rpc),
        });
    }

    // 3. Live CLI `--help` discovery inside an isolated empty working directory
    if let Some(raw_bin) = cli_bin.map(str::trim).filter(|s| !s.is_empty()) {
        if raw_bin.chars().any(char::is_control) {
            return Err("--cli-bin must not contain control characters.".to_string());
        }
        let bin_path = Path::new(raw_bin);
        let basename = bin_path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or(raw_bin)
            .to_string();
        cli_bin_name = Some(basename.clone());

        let clean_cwd = tempfile::Builder::new()
            .prefix("pdd-blind-cli-probe-")
            .tempdir()
            .map_err(|e| format!("Failed to create CLI probe temp dir: {e}"))?;
        let mut child_env = scrub_child_env(env);
        for (i, c) in canaries.iter().enumerate() {
            child_env.insert(format!("PDD_BLIND_CANARY_{i}"), c.clone());
        }

        let start = Instant::now();
        let output = Command::new(raw_bin)
            .arg("--help")
            .current_dir(clean_cwd.path())
            .env_clear()
            .envs(&child_env)
            .stdin(Stdio::null())
            .output();
        let elapsed_ms = start.elapsed().as_millis() as u64;
        let target = format!("{basename} --help");

        match output {
            Ok(out) => {
                let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
                let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                let combined = if stderr.trim().is_empty() {
                    stdout.clone()
                } else {
                    format!("{stdout}\n{stderr}")
                };
                let ok = out.status.success();
                if ok {
                    discovered_files
                        .insert("cli-help.txt".to_string(), combined.as_bytes().to_vec());
                    cli_help_text = Some(combined.clone());
                }
                probe_meta.push(DiscoveredProbeMeta {
                    surface: "cli".to_string(),
                    target: target.clone(),
                    status_code: out.status.code().map(|c| c as u16),
                    elapsed_ms,
                    ok,
                });
                probes.push(BlackboxProbeInput {
                    surface: "cli".to_string(),
                    target,
                    status_code: if ok { Some(200) } else { Some(500) },
                    elapsed_ms,
                    body: combined,
                    headers_text: String::new(),
                    ok: Some(ok),
                });
            }
            Err(e) => {
                probe_meta.push(DiscoveredProbeMeta {
                    surface: "cli".to_string(),
                    target: target.clone(),
                    status_code: None,
                    elapsed_ms,
                    ok: false,
                });
                probes.push(BlackboxProbeInput {
                    surface: "cli".to_string(),
                    target,
                    status_code: None,
                    elapsed_ms,
                    body: format!("Failed to invoke `{raw_bin} --help`: {e}"),
                    headers_text: String::new(),
                    ok: Some(false),
                });
            }
        }
    }

    Ok(LiveDiscoveryOutput {
        probes,
        probe_meta,
        discovered_files,
        cli_help_text,
        cli_bin_name,
    })
}

/// Runs candidate reproducer scripts found in `repro_dir` (matching `<finding_id>.sh` or
/// `blind_<finding_id>.sh`, case-insensitive) against `repo_root` with scrubbed env,
/// returning deterministic `ReproResultInput` rows for `evaluate_repro_gate`.
pub fn execute_repro_scripts(
    findings: &[BlindAuditFinding],
    repro_dir: Option<&Path>,
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> Vec<ReproResultInput> {
    let Some(dir) = repro_dir else {
        return Vec::new();
    };
    if !dir.is_dir() {
        return Vec::new();
    }
    let child_env = scrub_child_env(env);
    let mut results = Vec::new();
    for f in findings {
        if !matches!(f.severity.as_str(), "critical" | "high") {
            continue;
        }
        let slug = f.id.to_ascii_lowercase().replace('-', "_");
        let candidates = [
            dir.join(format!("{}.sh", f.id)),
            dir.join(format!("{}.sh", f.id.to_ascii_lowercase())),
            dir.join(format!("blind_{slug}.sh")),
        ];
        let Some(script) = candidates.into_iter().find(|p| {
            fs::symlink_metadata(p)
                .map(|m| !m.file_type().is_symlink() && m.is_file())
                .unwrap_or(false)
        }) else {
            continue;
        };
        let cmd_label = format!("sh {}", script.display());
        let status = Command::new("sh")
            .arg(&script)
            .current_dir(repo_root)
            .env_clear()
            .envs(&child_env)
            .stdin(Stdio::null())
            .output();
        let exit_code = match status {
            Ok(out) => out.status.code().unwrap_or(1),
            Err(_) => 127,
        };
        results.push(ReproResultInput {
            finding_id: f.id.clone(),
            command: Some(cmd_label),
            script_path: Some(script.to_string_lossy().into_owned()),
            exit_code,
        });
    }
    results
}

/// Promotes verified (`verified-fails-head`) reproducer scripts into `tests/regressions/blind_<id>.sh`.
pub fn promote_verified_repros(
    findings: &[BlindAuditFinding],
    repo_root: &Path,
) -> Result<Vec<PathBuf>, String> {
    let dest_dir = repo_root.join("tests").join("regressions");
    let mut promoted = Vec::new();
    for f in findings {
        if f.repro.status != "verified-fails-head" {
            continue;
        }
        let Some(src_str) = f.repro.script_path.as_deref() else {
            continue;
        };
        let src = Path::new(src_str);
        if !fs::symlink_metadata(src)
            .map(|m| !m.file_type().is_symlink() && m.is_file())
            .unwrap_or(false)
        {
            continue;
        }
        fs::create_dir_all(&dest_dir).map_err(|e| e.to_string())?;
        let slug: String =
            f.id.to_ascii_lowercase()
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                .collect();
        let dest = dest_dir.join(format!("blind_{slug}.sh"));
        let bytes = fs::read(src).map_err(|e| e.to_string())?;
        fs::write(&dest, bytes).map_err(|e| e.to_string())?;
        promoted.push(dest);
    }
    Ok(promoted)
}

// Prompt: prompts/cli/login-pool.prompt.md

//! Canonical #3531 Codex gateway URL/WebSocket builder, CLI `-c` flag synthesis,
//! managed Codex home symlink mirroring, daemon stop, restore, and local auth materialization.

use super::codex_mirror::{
    assert_no_symlink_codex_path, build_codex_home_mirror_cli_args, canonicalize_codex_path,
    is_isolated_codex_home_entry, remap_codex_home_config_object, resolve_user_codex_config_target,
    MIRRORED_CODEX_DOT_TMP_ENTRIES,
};
use crate::cloud::state::{
    local_codex_home, managed_codex_auth_path, managed_codex_config_path, pdd_managed_codex_home,
    strip_codex_auth_bundle,
};
use crate::core::lock::default_is_pid_alive;
use crate::core::toml_codec::{
    format_toml_key, format_toml_value, is_managed_codex_gateway_url, parse_codex_toml_quiet,
    read_codex_toml_object, read_codex_toml_quiet, serialize_toml_config,
    strip_gateway_from_toml_object, CODEX_GATEWAY_PROVIDER_ID,
};
use crate::core::types::CloudAccountsError;
use pdd_infra::fs_safe::set_unix_mode;
use pdd_infra::fs_safe::{is_path_at_or_inside, resolve_absolute, write_atomic_private};
use pdd_infra::redact::remember_secret;
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub use super::codex_identity::{
    build_codex_synthetic_id_token_claims, build_gateway_auth_json,
    build_gateway_auth_json_for_seat, build_synthetic_gateway_id_token,
    build_synthetic_gateway_id_token_for_seat, codex_refresh_url_for_scope,
    codex_runtime_auth_matches_lease, codex_seat_scoped_ids_enabled,
    extract_codex_id_token_chatgpt_account_id, SyntheticCodexIdTokenClaims,
    CODEX_GATEWAY_SYNTHETIC_ACCOUNT_ID,
};
use url::Url;
use uuid::Uuid;

pub const REQUIRED_CODEX_SUBSHELL_EXCLUDES: &[&str] = &[
    "PDD_*",
    "PDD_TOKEN",
    "PDD_ACCOUNTS_TOKEN",
    "PDD_CODEX_GATEWAY_GRANT",
    "CODEX_API_KEY",
    "CODEX_ACCESS_TOKEN",
    "CODEX_CONNECTORS_TOKEN",
    "CODEX_HOME",
];

const FORBIDDEN_CODEX_CONFIG_KEYS: &[&str] = &[
    "openai_base_url",
    "chatgpt_base_url",
    "base_url",
    "model_provider",
    "model_providers",
    "cli_auth_credentials_store",
    "auth",
    "shell_environment_policy",
    "experimental_instructions_file",
];

fn is_forbidden_codex_key_name(key: &str) -> bool {
    let lower = key.to_ascii_lowercase();
    FORBIDDEN_CODEX_CONFIG_KEYS.contains(&lower.as_str())
}

fn split_first_unquoted_eq(expr: &str) -> (&str, Option<&str>) {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, ch) in expr.char_indices() {
        if in_double {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double = false;
            }
        } else if in_single {
            if ch == '\'' {
                in_single = false;
            }
        } else {
            match ch {
                '"' => in_double = true,
                '\'' => in_single = true,
                '=' => return (&expr[..idx], Some(&expr[idx + 1..])),
                _ => {}
            }
        }
    }
    (expr, None)
}

fn parse_codex_config_key_segments(key_part: &str) -> Option<Vec<String>> {
    let trimmed = key_part.trim();
    if trimmed.is_empty() || trimmed.contains('\n') || trimmed.contains('\r') {
        return None;
    }
    let table = toml::from_str::<toml::Table>(&format!("{trimmed} = 0")).ok()?;
    let mut segments = Vec::new();
    let mut current = &table;
    loop {
        if current.len() != 1 {
            return None;
        }
        let (key, value) = current.iter().next()?;
        segments.push(key.clone());
        match value {
            toml::Value::Integer(0) => return Some(segments),
            toml::Value::Table(next) => current = next,
            _ => return None,
        }
    }
}

fn toml_value_contains_forbidden_key(value: &toml::Value) -> bool {
    match value {
        toml::Value::Table(map) => map
            .iter()
            .any(|(k, v)| is_forbidden_codex_key_name(k) || toml_value_contains_forbidden_key(v)),
        toml::Value::Array(items) => items.iter().any(toml_value_contains_forbidden_key),
        _ => false,
    }
}

fn is_forbidden_codex_config_override(expr: &str) -> bool {
    let (key_part, rhs) = split_first_unquoted_eq(expr);
    let Some(segments) = parse_codex_config_key_segments(key_part) else {
        // Fail closed when the override key path is not valid TOML.
        return true;
    };
    let Some(first) = segments.first() else {
        return true;
    };
    if is_forbidden_codex_key_name(first) {
        return true;
    }
    if first.eq_ignore_ascii_case("profiles") {
        if segments.len() >= 3 {
            return is_forbidden_codex_key_name(&segments[2]);
        }
        let Some(rhs_raw) = rhs.map(str::trim).filter(|s| !s.is_empty()) else {
            return true;
        };
        let Ok(parsed_rhs) = toml::from_str::<toml::Table>(&format!("v = {rhs_raw}")) else {
            return true;
        };
        if parsed_rhs.len() != 1 {
            return true;
        }
        let Some(val) = parsed_rhs.get("v") else {
            return true;
        };
        if segments.len() == 1 {
            return match val {
                toml::Value::Table(profiles) => {
                    profiles.values().any(toml_value_contains_forbidden_key)
                }
                toml::Value::Array(items) => items.iter().any(toml_value_contains_forbidden_key),
                _ => false,
            };
        }
        return toml_value_contains_forbidden_key(val);
    }
    false
}

/// Reject forbidden Codex `-c` / `--config` overrides strictly before `--`.
///
/// Covers `-c <expr>`, `-c=<expr>`, attached `-c<expr>`, `--config <expr>`, and
/// `--config=<expr>`. Fails closed with exit code `2` and error code
/// `forbidden_config_override` before any lease is acquired.
pub fn validate_codex_config_overrides(args: &[String]) -> Result<(), CloudAccountsError> {
    let mut i = 0usize;
    while i < args.len() {
        let token = &args[i];
        if token == "--" {
            break;
        }
        let expr: Option<&str> = if token == "-c" || token == "--config" {
            let next = args.get(i + 1).map(String::as_str);
            i += if next.is_some() { 2 } else { 1 };
            next
        } else if let Some(rest) = token.strip_prefix("--config=") {
            i += 1;
            Some(rest)
        } else if let Some(rest) = token.strip_prefix("-c=") {
            i += 1;
            Some(rest)
        } else if let Some(rest) = token.strip_prefix("-c") {
            i += 1;
            (!rest.is_empty()).then_some(rest)
        } else {
            i += 1;
            None
        };

        if let Some(expr) = expr {
            if is_forbidden_codex_config_override(expr) {
                let (key_part, _) = split_first_unquoted_eq(expr);
                let display_key = key_part.trim();
                let shown = if display_key.is_empty() {
                    expr.trim()
                } else {
                    display_key
                };
                return Err(CloudAccountsError::new(
                    format!(
                        "Refusing forbidden Codex configuration override \"{shown}\": PDD manages gateway routing, auth storage, subshell environment policy, and instructions."
                    ),
                    "forbidden_config_override",
                )
                .with_exit_code(2));
            }
        }
    }
    Ok(())
}

const REPLACED_MANAGED_CACHE_DIRS: &[&str] = &[
    "plugins",
    "browser",
    "computer-use",
    "node_repl",
    "cache",
    "packages",
];
const REPLACED_MANAGED_CACHE_FILES: &[&str] = &[
    "chrome-native-hosts-v2.json",
    "session_index.jsonl.lock",
    "slash_command_usage.lock",
    "installation_id",
    "version.json",
];

pub fn validate_codex_gateway_url(raw_url: &str) -> Result<String, CloudAccountsError> {
    let raw = raw_url.trim().trim_end_matches('/').to_string();
    if raw.is_empty() {
        return Err(CloudAccountsError::new(
            "Cloud lease returned no Codex gateway URL.",
            "invalid_lease",
        ));
    }
    let parsed = Url::parse(&raw).map_err(|_| {
        CloudAccountsError::new("Invalid Codex gateway URL in Cloud lease.", "invalid_lease")
    })?;
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err(CloudAccountsError::new(
            "Codex gateway URL must not include embedded credentials.",
            "invalid_lease",
        ));
    }
    let host = parsed.host_str().unwrap_or("").to_ascii_lowercase();
    let loopback = matches!(host.as_str(), "127.0.0.1" | "localhost" | "[::1]" | "::1");
    if parsed.scheme() != "https" && !(parsed.scheme() == "http" && loopback) {
        return Err(CloudAccountsError::new(
            "Codex gateway URL requires https://.",
            "invalid_lease",
        ));
    }
    Ok(raw)
}

pub fn resolve_codex_gateway_grant(lease: &Value) -> Result<String, CloudAccountsError> {
    let token = lease
        .get("codex_gateway_token")
        .or_else(|| lease.get("gateway_bearer_token"))
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("")
        .to_string();
    if token.is_empty() {
        return Err(CloudAccountsError::new(
            "Cloud lease returned no Codex gateway token.",
            "invalid_lease",
        ));
    }
    remember_secret(&token);
    if !token.starts_with("pddg_") {
        return Err(CloudAccountsError::new(
            "Codex gateway token must start with pddg_.",
            "invalid_lease",
        ));
    }
    Ok(token)
}

pub fn is_embedded_lease_gateway_grant(grant_token: &str) -> bool {
    grant_token.starts_with("pddg_lse_")
}

pub fn normalize_codex_gateway_base_url(validated_url: &str, grant_token: &str) -> String {
    static EMBEDDED_RE: OnceLock<Regex> = OnceLock::new();
    if is_embedded_lease_gateway_grant(grant_token) {
        let re =
            EMBEDDED_RE.get_or_init(|| Regex::new(r"(?i)(/codex-gateway)/lse_[^/]+$").expect("re"));
        re.replace(validated_url, "$1").into_owned()
    } else {
        validated_url.to_string()
    }
}

pub fn resolve_codex_backend_api_url(
    auth_or_lease: &Value,
    fallback_gateway_url: Option<&str>,
    preserve_legacy_base: bool,
) -> Result<Option<String>, CloudAccountsError> {
    if let Some(explicit) = auth_or_lease
        .get("codex_backend_api_url")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return Ok(Some(validate_codex_gateway_url(explicit)?));
    }
    let base = if let Some(fb) = fallback_gateway_url.filter(|s| !s.is_empty()) {
        Some(fb.to_string())
    } else if let Some(raw_gw) = auth_or_lease
        .get("codex_gateway_url")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        let validated = validate_codex_gateway_url(raw_gw)?;
        let grant = resolve_codex_gateway_grant(auth_or_lease)?;
        Some(normalize_codex_gateway_base_url(&validated, &grant))
    } else {
        None
    };

    let Some(b) = base else {
        return Ok(None);
    };
    if preserve_legacy_base {
        return Ok(Some(b));
    }
    let lower = b.to_ascii_lowercase();
    if lower.ends_with("/backend-api") {
        Ok(Some(b))
    } else if lower.ends_with("/codex-gateway") {
        Ok(Some(format!("{b}/backend-api")))
    } else {
        Ok(Some(b))
    }
}

pub fn resolve_codex_responses_base_url(backend_api_url: Option<&str>) -> Option<String> {
    let url = backend_api_url?;
    if url.to_ascii_lowercase().ends_with("/backend-api") {
        Some(format!("{url}/codex"))
    } else {
        Some(url.to_string())
    }
}

#[derive(Clone)]
pub struct CodexGatewayEndpoints {
    grant_token: String,
    gateway_url: Option<String>,
    backend_api_url: Option<String>,
    codex_api_url: Option<String>,
    native_backend_api: bool,
    embedded_lease_grant: bool,
}

impl std::fmt::Debug for CodexGatewayEndpoints {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CodexGatewayEndpoints")
            .field("grant_token", &"[redacted]")
            .field("gateway_url", &self.gateway_url)
            .field("backend_api_url", &self.backend_api_url)
            .field("codex_api_url", &self.codex_api_url)
            .field("native_backend_api", &self.native_backend_api)
            .field("embedded_lease_grant", &self.embedded_lease_grant)
            .finish()
    }
}

impl CodexGatewayEndpoints {
    pub fn grant_token(&self) -> &str {
        &self.grant_token
    }

    pub fn gateway_url(&self) -> Option<&str> {
        self.gateway_url.as_deref()
    }

    pub fn backend_api_url(&self) -> Option<&str> {
        self.backend_api_url.as_deref()
    }

    pub fn codex_api_url(&self) -> Option<&str> {
        self.codex_api_url.as_deref()
    }

    pub fn native_backend_api(&self) -> bool {
        self.native_backend_api
    }

    pub fn embedded_lease_grant(&self) -> bool {
        self.embedded_lease_grant
    }
}

pub fn resolve_codex_gateway_endpoints(
    auth_or_lease: &Value,
    fallback_gateway_url: Option<&str>,
    require_gateway_url: bool,
) -> Result<CodexGatewayEndpoints, CloudAccountsError> {
    let grant_token = resolve_codex_gateway_grant(auth_or_lease)?;
    let embedded_lease_grant = is_embedded_lease_gateway_grant(&grant_token);
    let raw_gw_opt = auth_or_lease
        .get("codex_gateway_url")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let raw_gateway_url = if require_gateway_url || raw_gw_opt.is_some() {
        Some(validate_codex_gateway_url(raw_gw_opt.unwrap_or(""))?)
    } else {
        None
    };
    let gateway_url = raw_gateway_url
        .as_deref()
        .map(|u| normalize_codex_gateway_base_url(u, &grant_token))
        .or_else(|| fallback_gateway_url.map(String::from));

    let native_backend_api = auth_or_lease
        .get("codex_backend_api_url")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());

    let backend_api_url =
        resolve_codex_backend_api_url(auth_or_lease, gateway_url.as_deref(), !native_backend_api)?;
    let codex_api_url = if native_backend_api {
        resolve_codex_responses_base_url(backend_api_url.as_deref())
    } else {
        backend_api_url.clone()
    };

    Ok(CodexGatewayEndpoints {
        grant_token,
        gateway_url,
        backend_api_url,
        codex_api_url,
        native_backend_api,
        embedded_lease_grant,
    })
}

pub fn build_codex_gateway_provider_block(
    codex_api_url: &str,
    native_backend_api: bool,
    embedded_lease_grant: bool,
    grant_token: Option<&str>,
    header_mode: &str,
) -> Map<String, Value> {
    let mut base = Map::new();
    base.insert(
        "name".to_string(),
        Value::String("PDD Codex Gateway".to_string()),
    );
    base.insert(
        "base_url".to_string(),
        Value::String(codex_api_url.to_string()),
    );
    base.insert(
        "model_catalog_url".to_string(),
        Value::String(format!("{codex_api_url}/models")),
    );
    base.insert(
        "wire_api".to_string(),
        Value::String("responses".to_string()),
    );
    base.insert(
        "requires_openai_auth".to_string(),
        Value::Bool(embedded_lease_grant),
    );
    if !native_backend_api {
        base.insert("supports_websockets".to_string(), Value::Bool(false));
    }
    if embedded_lease_grant {
        return base;
    }
    if header_mode == "env" {
        base.insert(
            "env_http_headers".to_string(),
            json!({ "x-pdd-gateway-grant": "PDD_CODEX_GATEWAY_GRANT" }),
        );
    } else if let Some(tok) = grant_token {
        base.insert(
            "http_headers".to_string(),
            json!({ "x-pdd-gateway-grant": tok }),
        );
    }
    base
}

pub fn build_codex_gateway_feature_patch(
    prev_features: Option<&Map<String, Value>>,
    native_backend_api: bool,
    _include_shell_snapshot: bool,
) -> Map<String, Value> {
    let mut next = prev_features.cloned().unwrap_or_default();
    if native_backend_api {
        next.remove("responses_websockets");
        next.insert("daemon_auto_start".to_string(), Value::Bool(false));
    } else {
        next.insert("responses_websockets".to_string(), Value::Bool(false));
    }
    next.insert("apps".to_string(), Value::Bool(false));
    next
}

fn parse_cli_config_exclude_value(expr: &str) -> (bool, Vec<String>) {
    static EX_RE: OnceLock<Regex> = OnceLock::new();
    static TBL_RE: OnceLock<Regex> = OnceLock::new();
    let ex_re = EX_RE.get_or_init(|| {
        Regex::new(r"(?s)^shell_environment_policy\.exclude\s*=(.+)$").expect("re")
    });
    if let Some(caps) = ex_re.captures(expr) {
        let parsed = parse_codex_toml_quiet(Some(&format!("v = {}", caps[1].trim())));
        let patterns = parsed
            .and_then(|m| m.get("v").and_then(Value::as_array).cloned())
            .map(|arr| {
                arr.into_iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default();
        return (true, patterns);
    }
    let tbl_re =
        TBL_RE.get_or_init(|| Regex::new(r"(?s)^shell_environment_policy\s*=(.+)$").expect("re"));
    if let Some(caps) = tbl_re.captures(expr) {
        let parsed = parse_codex_toml_quiet(Some(&format!("v = {}", caps[1].trim())));
        if let Some(arr) = parsed.and_then(|m| {
            m.get("v")
                .and_then(|v| v.get("exclude"))
                .and_then(Value::as_array)
                .cloned()
        }) {
            let patterns = arr
                .into_iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect();
            return (true, patterns);
        }
    }
    (false, Vec::new())
}

fn strip_exclude_from_cli_env_policy_expr(expr: &str) -> (bool, Option<String>) {
    static EX_RE: OnceLock<Regex> = OnceLock::new();
    static TBL_RE: OnceLock<Regex> = OnceLock::new();
    let trimmed = expr.trim();
    let ex_re =
        EX_RE.get_or_init(|| Regex::new(r"^shell_environment_policy\.exclude\s*=").expect("re"));
    if ex_re.is_match(trimmed) {
        return (true, None);
    }
    let tbl_re =
        TBL_RE.get_or_init(|| Regex::new(r"(?s)^shell_environment_policy\s*=(.+)$").expect("re"));
    if let Some(caps) = tbl_re.captures(trimmed) {
        if let Some(parsed) = parse_codex_toml_quiet(Some(&format!("v = {}", caps[1].trim()))) {
            if let Some(obj) = parsed.get("v").and_then(Value::as_object) {
                if obj.get("exclude").is_some_and(Value::is_array) {
                    let rest: Vec<String> = obj
                        .iter()
                        .filter(|(k, _)| k.as_str() != "exclude")
                        .map(|(k, v)| format!("{} = {}", format_toml_key(k), format_toml_value(v)))
                        .collect();
                    if rest.is_empty() {
                        return (true, None);
                    }
                    return (
                        true,
                        Some(format!(
                            "shell_environment_policy={{ {} }}",
                            rest.join(", ")
                        )),
                    );
                }
            }
        }
    }
    (false, None)
}

pub fn strip_codex_cli_env_exclude_args(codex_args: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(codex_args.len());
    let mut i = 0;
    while i < codex_args.len() {
        let arg = &codex_args[i];
        if arg == "--" {
            out.extend_from_slice(&codex_args[i..]);
            break;
        }
        if (arg == "-c" || arg == "--config") && i + 1 < codex_args.len() {
            let (stripped, replacement) =
                strip_exclude_from_cli_env_policy_expr(&codex_args[i + 1]);
            if stripped {
                if let Some(rep) = replacement {
                    out.push(arg.clone());
                    out.push(rep);
                }
                i += 2;
                continue;
            }
            out.push(arg.clone());
            out.push(codex_args[i + 1].clone());
            i += 2;
            continue;
        }
        if let Some(rest) = arg.strip_prefix("--config=") {
            let (stripped, replacement) = strip_exclude_from_cli_env_policy_expr(rest);
            if stripped {
                if let Some(rep) = replacement {
                    out.push(format!("--config={rep}"));
                }
                i += 1;
                continue;
            }
        }
        out.push(arg.clone());
        i += 1;
    }
    out
}

struct CliProfileAndFlags {
    profile: Option<String>,
    cd_dir: Option<String>,
    has_oss_flag: bool,
    has_legacy_cli_env_policy: bool,
    cli_exclude_patterns: Vec<String>,
}

fn extract_codex_cli_profile_and_flags(codex_args: &[String]) -> CliProfileAndFlags {
    static INC_RE: OnceLock<Regex> = OnceLock::new();
    let inc_re = INC_RE
        .get_or_init(|| Regex::new(r"^shell_environment_policy\.include_only\s*=").expect("re"));
    let mut out = CliProfileAndFlags {
        profile: None,
        cd_dir: None,
        has_oss_flag: false,
        has_legacy_cli_env_policy: false,
        cli_exclude_patterns: Vec::new(),
    };
    let mut inspect = |expr: &str| {
        let (matched, pats) = parse_cli_config_exclude_value(expr);
        if matched {
            out.has_legacy_cli_env_policy = true;
            out.cli_exclude_patterns = pats;
        } else if inc_re.is_match(expr) {
            out.has_legacy_cli_env_policy = true;
        }
    };
    let mut i = 0;
    while i < codex_args.len() {
        let arg = &codex_args[i];
        if arg == "--" {
            break;
        }
        if arg == "--oss" || arg == "--local-provider" || arg.starts_with("--local-provider=") {
            out.has_oss_flag = true;
        }
        if (arg == "-C" || arg == "--cd") && i + 1 < codex_args.len() {
            let val = codex_args[i + 1].trim();
            if !val.is_empty() {
                out.cd_dir = Some(val.to_string());
            }
            i += 2;
            continue;
        }
        if let Some(val) = arg.strip_prefix("--cd=") {
            let t = val.trim();
            if !t.is_empty() {
                out.cd_dir = Some(t.to_string());
            }
            i += 1;
            continue;
        }
        if (arg == "-p" || arg == "--profile") && i + 1 < codex_args.len() {
            let val = codex_args[i + 1].trim();
            if !val.is_empty() {
                out.profile = Some(val.to_string());
            }
            i += 2;
            continue;
        }
        if let Some(val) = arg.strip_prefix("--profile=") {
            let t = val.trim();
            if !t.is_empty() {
                out.profile = Some(t.to_string());
            }
            i += 1;
            continue;
        }
        if (arg == "-c" || arg == "--config") && i + 1 < codex_args.len() {
            inspect(codex_args[i + 1].trim());
            i += 2;
            continue;
        }
        if let Some(val) = arg.strip_prefix("--config=") {
            inspect(val.trim());
        }
        i += 1;
    }
    out
}

fn collect_project_codex_config_docs(
    start_dir: &Path,
    user_codex_home: Option<&Path>,
) -> Vec<Map<String, Value>> {
    let canonical_user_home = user_codex_home.map(canonicalize_codex_path);
    let mut chain = Vec::new();
    let mut dir = resolve_absolute(start_dir);
    for _ in 0..64 {
        let has_git = fs::symlink_metadata(dir.join(".git")).is_ok();
        chain.push(dir.clone());
        if has_git {
            break;
        }
        let Some(parent) = dir.parent() else {
            break;
        };
        if parent == dir {
            break;
        }
        dir = parent.to_path_buf();
    }
    let mut docs = Vec::new();
    for candidate in chain.into_iter().rev() {
        let dot_codex = candidate.join(".codex");
        if canonical_user_home
            .as_ref()
            .is_some_and(|u| canonicalize_codex_path(&dot_codex) == *u)
        {
            continue;
        }
        if let Some(doc) = read_codex_toml_quiet(&dot_codex.join("config.toml")) {
            docs.push(doc);
        }
    }
    docs
}

pub fn resolve_effective_codex_analytics_enabled(
    user_config_text: Option<&str>,
    user_codex_home: Option<&Path>,
    codex_args: &[String],
    cwd: Option<&Path>,
) -> Option<bool> {
    let extract_enabled = |doc: &Map<String, Value>| -> Option<bool> {
        doc.get("analytics")
            .and_then(Value::as_object)
            .and_then(|t| t.get("enabled"))
            .and_then(Value::as_bool)
    };
    let parsed_user = parse_codex_toml_quiet(user_config_text);
    let flags = extract_codex_cli_profile_and_flags(codex_args);
    let active_profile = flags.profile.or_else(|| {
        parsed_user
            .as_ref()
            .and_then(|p| p.get("profile"))
            .and_then(Value::as_str)
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
    });

    let mut effective: Option<bool> = parsed_user.as_ref().and_then(extract_enabled);

    if let Some(ref prof) = active_profile {
        if let Some(prof_enabled) = parsed_user
            .as_ref()
            .and_then(|u| u.get("profiles"))
            .and_then(|ps| ps.get(prof))
            .and_then(Value::as_object)
            .and_then(extract_enabled)
        {
            effective = Some(prof_enabled);
        }
        if let Some(u_home) = user_codex_home {
            if let Some(prof_doc) =
                read_codex_toml_quiet(&resolve_absolute(u_home).join(format!("{prof}.config.toml")))
            {
                if let Some(v) = extract_enabled(&prof_doc) {
                    effective = Some(v);
                }
            }
        }
    }

    let effective_start = match (&flags.cd_dir, cwd) {
        (Some(cd), Some(base)) => Some(resolve_absolute(&base.join(cd))),
        (Some(cd), None) => Some(resolve_absolute(Path::new(cd))),
        (None, Some(base)) => Some(resolve_absolute(base)),
        (None, None) => None,
    };
    if let Some(start_dir) = effective_start {
        for repo_doc in collect_project_codex_config_docs(&start_dir, user_codex_home) {
            if let Some(v) = extract_enabled(&repo_doc) {
                effective = Some(v);
            }
        }
    }

    effective
}

pub fn resolve_effective_sqlite_home(
    user_codex_home: Option<&Path>,
    user_config_text: Option<&str>,
    parsed_config: Option<&Map<String, Value>>,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    if env
        .get("CODEX_SQLITE_HOME")
        .is_some_and(|s| !s.trim().is_empty())
    {
        return None;
    }
    let owned_parsed;
    let doc = match parsed_config {
        Some(p) => Some(p),
        None => {
            owned_parsed = parse_codex_toml_quiet(user_config_text);
            owned_parsed.as_ref()
        }
    };
    if doc
        .and_then(|d| d.get("sqlite_home"))
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
    {
        return None;
    }
    user_codex_home
        .map(|p| p.to_string_lossy().trim().to_string())
        .filter(|s| !s.is_empty())
}

fn build_codex_subshell_exclude_cli_args(
    user_config_text: Option<&str>,
    include_codex_home: bool,
    user_codex_home: Option<&Path>,
    codex_args: &[String],
    cwd: Option<&Path>,
) -> Vec<String> {
    let required: Vec<&str> = REQUIRED_CODEX_SUBSHELL_EXCLUDES
        .iter()
        .copied()
        .filter(|k| include_codex_home || *k != "CODEX_HOME")
        .collect();
    let parsed_user = parse_codex_toml_quiet(user_config_text);
    let flags = extract_codex_cli_profile_and_flags(codex_args);
    let active_profile = flags.profile.or_else(|| {
        parsed_user
            .as_ref()
            .and_then(|p| p.get("profile"))
            .and_then(Value::as_str)
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
    });

    let mut policy_layers: Vec<Map<String, Value>> = Vec::new();
    if let Some(p) = parsed_user
        .as_ref()
        .and_then(|u| u.get("shell_environment_policy"))
        .and_then(Value::as_object)
    {
        policy_layers.push(p.clone());
    }
    if let Some(ref prof) = active_profile {
        if let Some(p) = parsed_user
            .as_ref()
            .and_then(|u| u.get("profiles"))
            .and_then(|ps| ps.get(prof))
            .and_then(|pr| pr.get("shell_environment_policy"))
            .and_then(Value::as_object)
        {
            policy_layers.push(p.clone());
        }
        if let Some(u_home) = user_codex_home {
            if let Some(prof_doc) =
                read_codex_toml_quiet(&resolve_absolute(u_home).join(format!("{prof}.config.toml")))
            {
                if let Some(p) = prof_doc
                    .get("shell_environment_policy")
                    .and_then(Value::as_object)
                {
                    policy_layers.push(p.clone());
                }
            }
        }
    }

    let effective_start = match (&flags.cd_dir, cwd) {
        (Some(cd), Some(base)) => Some(resolve_absolute(&base.join(cd))),
        (Some(cd), None) => Some(resolve_absolute(Path::new(cd))),
        (None, Some(base)) => Some(resolve_absolute(base)),
        (None, None) => None,
    };
    if let Some(start_dir) = effective_start {
        for repo_doc in collect_project_codex_config_docs(&start_dir, user_codex_home) {
            if let Some(p) = repo_doc
                .get("shell_environment_policy")
                .and_then(Value::as_object)
            {
                policy_layers.push(p.clone());
            }
        }
    }

    let has_filters = policy_layers
        .iter()
        .any(|p| p.get("filters").is_some_and(Value::is_object));
    let has_legacy_array = flags.has_legacy_cli_env_policy
        || (!has_filters
            && policy_layers.iter().any(|p| {
                p.get("exclude").is_some_and(Value::is_array)
                    || p.get("include_only").is_some_and(Value::is_array)
            }));

    if has_legacy_array {
        let mut merged: Vec<String> = Vec::new();
        let mut seen = BTreeSet::new();
        for layer in &policy_layers {
            if let Some(arr) = layer.get("exclude").and_then(Value::as_array) {
                for item in arr {
                    if let Some(s) = item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                        if seen.insert(s.to_ascii_lowercase()) {
                            merged.push(s.to_string());
                        }
                    }
                }
            }
        }
        for item in &flags.cli_exclude_patterns {
            let trimmed = item.trim();
            if !trimmed.is_empty() && seen.insert(trimmed.to_ascii_lowercase()) {
                merged.push(trimmed.to_string());
            }
        }
        for req in required {
            if seen.insert(req.to_ascii_lowercase()) {
                merged.push(req.to_string());
            }
        }
        let serialized = serde_json::to_string(&merged).unwrap_or_else(|_| "[]".to_string());
        return vec![
            "-c".to_string(),
            format!("shell_environment_policy.exclude={serialized}"),
        ];
    }

    let entries: Vec<String> = required
        .iter()
        .map(|pat| format!("{} = \"exclude\"", format_toml_key(pat)))
        .collect();
    vec![
        "-c".to_string(),
        format!(
            "shell_environment_policy.filters={{ {} }}",
            entries.join(", ")
        ),
    ]
}

pub struct CodexGatewayCliArgsInput<'a> {
    pub backend_api_url: &'a str,
    pub user_codex_home: Option<&'a Path>,
    pub runtime_codex_home: Option<&'a Path>,
    pub empty_subshell_codex_home: Option<&'a Path>,
    pub user_config_text: Option<&'a str>,
    pub native_backend_api: bool,
    pub features_apps: bool,
    pub codex_args: &'a [String],
    pub cwd: Option<&'a Path>,
    pub env: &'a BTreeMap<String, String>,
}

pub fn build_codex_gateway_cli_args(input: &CodexGatewayCliArgsInput<'_>) -> Vec<String> {
    let codex_api_url = if input.native_backend_api {
        resolve_codex_responses_base_url(Some(input.backend_api_url))
            .unwrap_or_else(|| input.backend_api_url.to_string())
    } else {
        input.backend_api_url.to_string()
    };
    let parsed_user = parse_codex_toml_quiet(input.user_config_text);
    let flags = extract_codex_cli_profile_and_flags(input.codex_args);
    let active_profile = flags.profile.or_else(|| {
        parsed_user
            .as_ref()
            .and_then(|p| p.get("profile"))
            .and_then(Value::as_str)
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
    });

    let mut effective_provider = parsed_user
        .as_ref()
        .and_then(|p| p.get("model_provider"))
        .and_then(Value::as_str)
        .map(|s| s.trim().to_string())
        .unwrap_or_default();

    if let Some(ref prof) = active_profile {
        if let Some(inline_prov) = parsed_user
            .as_ref()
            .and_then(|u| u.get("profiles"))
            .and_then(|ps| ps.get(prof))
            .and_then(|pr| pr.get("model_provider"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            effective_provider = inline_prov.to_string();
        } else if let Some(u_home) = input.user_codex_home {
            if let Some(prof_doc) =
                read_codex_toml_quiet(&resolve_absolute(u_home).join(format!("{prof}.config.toml")))
            {
                if let Some(p) = prof_doc
                    .get("model_provider")
                    .and_then(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    effective_provider = p.to_string();
                }
            }
        }
    }

    let q_backend =
        serde_json::to_string(input.backend_api_url).unwrap_or_else(|_| "\"\"".to_string());
    let q_codex_api = serde_json::to_string(&codex_api_url).unwrap_or_else(|_| "\"\"".to_string());

    let mut args = vec![
        "-c".to_string(),
        "cli_auth_credentials_store=\"file\"".to_string(),
        "-c".to_string(),
        format!("chatgpt_base_url={q_backend}"),
        "-c".to_string(),
        format!("openai_base_url={q_codex_api}"),
    ];
    if !flags.has_oss_flag && !effective_provider.is_empty() && effective_provider != "openai" {
        args.push("-c".to_string());
        args.push("model_provider=\"openai\"".to_string());
    }
    if let Some(sqlite_home) =
        resolve_effective_sqlite_home(input.user_codex_home, None, parsed_user.as_ref(), input.env)
    {
        let q_sq = serde_json::to_string(&sqlite_home).unwrap_or_else(|_| "\"\"".to_string());
        args.push("-c".to_string());
        args.push(format!("sqlite_home={q_sq}"));
    }
    args.push("-c".to_string());
    args.push("features.daemon_auto_start=false".to_string());
    args.push("-c".to_string());
    args.push(if input.features_apps {
        "features.apps=true".to_string()
    } else {
        "features.apps=false".to_string()
    });
    if !input.native_backend_api {
        args.push("-c".to_string());
        args.push("features.responses_websockets=false".to_string());
    }

    let hide_codex_home =
        input.runtime_codex_home.is_some() || input.empty_subshell_codex_home.is_some();
    args.extend(build_codex_subshell_exclude_cli_args(
        input.user_config_text,
        hide_codex_home,
        input.user_codex_home,
        input.codex_args,
        input.cwd,
    ));
    args.extend(build_codex_home_mirror_cli_args(
        input.user_codex_home,
        input.runtime_codex_home,
        input.user_config_text,
        input.env,
    ));

    args.extend([
        "-c".to_string(),
        "model_providers.pdd_pool.name=\"PDD Pool\"".to_string(),
        "-c".to_string(),
        format!("model_providers.pdd_pool.base_url={q_codex_api}"),
        "-c".to_string(),
        "model_providers.pdd_pool.wire_api=\"responses\"".to_string(),
        "-c".to_string(),
        "model_providers.pdd_pool.requires_openai_auth=true".to_string(),
        "-c".to_string(),
        "model_providers.pdd_codex_gateway.name=\"PDD Codex Gateway\"".to_string(),
        "-c".to_string(),
        format!("model_providers.pdd_codex_gateway.base_url={q_codex_api}"),
        "-c".to_string(),
        "model_providers.pdd_codex_gateway.wire_api=\"responses\"".to_string(),
        "-c".to_string(),
        "model_providers.pdd_codex_gateway.requires_openai_auth=true".to_string(),
    ]);
    if !input.native_backend_api {
        args.push("-c".to_string());
        args.push("model_providers.pdd_pool.supports_websockets=false".to_string());
        args.push("-c".to_string());
        args.push("model_providers.pdd_codex_gateway.supports_websockets=false".to_string());
    }
    args
}

fn is_disallowed_codex_symlink_target_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.starts_with("auth.json") || lower.starts_with("config.toml")
}

pub fn has_live_codex_app_server_daemon(codex_home: &Path) -> bool {
    if codex_home.as_os_str().is_empty() {
        return false;
    }
    let control_sock = codex_home
        .join("app-server-control")
        .join("app-server-control.sock");
    if fs::metadata(&control_sock).is_ok() {
        return true;
    }
    let daemon_dir = codex_home.join("app-server-daemon");
    if fs::symlink_metadata(&daemon_dir)
        .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_dir())
    {
        if let Ok(entries) = fs::read_dir(&daemon_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".pid") {
                    continue;
                }
                let path = ent.path();
                if fs::symlink_metadata(&path)
                    .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_file())
                {
                    if let Ok(raw) = fs::read_to_string(&path) {
                        if let Ok(pid) = raw.trim().parse::<u32>() {
                            if pid > 0 && default_is_pid_alive(pid) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

pub fn stop_codex_app_server_daemon(
    codex_home: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
) -> bool {
    if codex_home.as_os_str().is_empty() {
        return false;
    }
    let bin = codex_bin
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .or_else(|| {
            env.get("PDD_CODEX_BIN")
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
        })
        .unwrap_or("codex");
    let mut child_env = env.clone();
    crate::core::types::remove_herdr_pane_env(&mut child_env);
    child_env.insert(
        "CODEX_HOME".to_string(),
        codex_home.to_string_lossy().into_owned(),
    );
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let args = vec![
        "app-server".to_string(),
        "daemon".to_string(),
        "stop".to_string(),
    ];
    let res = run_direct_command(bin, &args, &cwd, &child_env, 2500);
    res.ok()
}

pub fn stop_codex_app_server_daemon_if_running(
    codex_home: &Path,
    env: &BTreeMap<String, String>,
    codex_bin: Option<&str>,
) -> bool {
    if codex_home.as_os_str().is_empty() {
        return false;
    }
    if !has_live_codex_app_server_daemon(codex_home) {
        return true;
    }
    stop_codex_app_server_daemon(codex_home, env, codex_bin)
}

pub fn is_safe_codex_source_entry(
    src: &Path,
    target_roots: &[PathBuf],
    source_home: Option<&Path>,
) -> bool {
    let Some(base_name) = src.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    if is_disallowed_codex_symlink_target_name(base_name) {
        return false;
    }
    let Ok(src_stat) = fs::symlink_metadata(src) else {
        return false;
    };
    if !src_stat.file_type().is_symlink() {
        return true;
    }
    if let Ok(link_target) = fs::read_link(src) {
        if let Some(name) = link_target.file_name().and_then(|n| n.to_str()) {
            if is_disallowed_codex_symlink_target_name(name) {
                return false;
            }
        }
    }
    let Ok(real_src) = fs::canonicalize(src) else {
        return false;
    };
    if let Some(name) = real_src.file_name().and_then(|n| n.to_str()) {
        if is_disallowed_codex_symlink_target_name(name) {
            return false;
        }
    }
    for root in target_roots {
        if root.as_os_str().is_empty() {
            continue;
        }
        if is_path_at_or_inside(&real_src, root) {
            return false;
        }
        if let Ok(real_root) = fs::canonicalize(root) {
            if is_path_at_or_inside(&real_src, &real_root) {
                return false;
            }
        }
    }
    if let Some(sh) = source_home {
        if is_path_at_or_inside(sh, &real_src) {
            return false;
        }
        if let Ok(real_sh) = fs::canonicalize(sh) {
            if is_path_at_or_inside(&real_sh, &real_src) {
                return false;
            }
        }
    }
    true
}

fn replace_symlink_atomic(src: &Path, dst: &Path) {
    let unique = &Uuid::new_v4().simple().to_string()[..8];
    let tmp_link = PathBuf::from(format!(
        "{}.link-{}-{unique}",
        dst.display(),
        std::process::id()
    ));
    if symlink(src, &tmp_link).is_ok() {
        if fs::rename(&tmp_link, dst).is_ok() {
            return;
        }
        let _ = fs::remove_file(&tmp_link);
    }
    let _ = fs::remove_file(dst);
    let _ = symlink(src, dst);
}

fn sync_managed_codex_dot_tmp_links(
    resolved_source: &Path,
    resolved_managed: &Path,
    forbidden_roots: &[PathBuf],
) {
    let source_tmp = resolved_source.join(".tmp");
    let managed_tmp = resolved_managed.join(".tmp");

    let mut managed_tmp_stat = fs::symlink_metadata(&managed_tmp).ok();
    if managed_tmp_stat
        .as_ref()
        .is_some_and(|st| st.file_type().is_symlink())
    {
        let _ = fs::remove_file(&managed_tmp);
        managed_tmp_stat = None;
    }

    let source_tmp_ok =
        is_safe_codex_source_entry(&source_tmp, forbidden_roots, Some(resolved_source))
            && fs::metadata(&source_tmp).is_ok_and(|m| m.file_type().is_dir());

    let mut valid_entries = BTreeSet::new();
    if source_tmp_ok {
        for name in MIRRORED_CODEX_DOT_TMP_ENTRIES {
            if is_safe_codex_source_entry(
                &source_tmp.join(name),
                forbidden_roots,
                Some(resolved_source),
            ) {
                valid_entries.insert(*name);
            }
        }
    }

    if valid_entries.is_empty() {
        if managed_tmp_stat
            .as_ref()
            .is_some_and(|st| st.file_type().is_dir())
        {
            for name in MIRRORED_CODEX_DOT_TMP_ENTRIES {
                let p = managed_tmp.join(name);
                if fs::symlink_metadata(&p).is_ok_and(|st| st.file_type().is_symlink()) {
                    let _ = fs::remove_file(&p);
                }
            }
        }
        return;
    }

    if managed_tmp_stat
        .as_ref()
        .is_some_and(|st| !st.file_type().is_dir())
    {
        return;
    }
    let _ = fs::create_dir_all(&managed_tmp);
    let _ = set_unix_mode(&managed_tmp, 0o700);

    for name in MIRRORED_CODEX_DOT_TMP_ENTRIES {
        let src = source_tmp.join(name);
        let dst = managed_tmp.join(name);
        let dst_stat = fs::symlink_metadata(&dst).ok();
        if valid_entries.contains(name) {
            match dst_stat {
                None => {
                    let _ = symlink(&src, &dst);
                }
                Some(st) if st.file_type().is_symlink() => {
                    if fs::read_link(&dst).ok().as_deref() != Some(src.as_path()) {
                        replace_symlink_atomic(&src, &dst);
                    }
                }
                Some(st) if st.file_type().is_file() => {
                    replace_symlink_atomic(&src, &dst);
                }
                Some(st) if st.file_type().is_dir() => {
                    let _ = fs::remove_dir_all(&dst);
                    let _ = symlink(&src, &dst);
                }
                Some(_) => {}
            }
        } else if dst_stat.is_some_and(|st| st.file_type().is_symlink()) {
            let _ = fs::remove_file(&dst);
        }
    }
}

fn is_lock_only_directory(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    for ent in entries {
        let Ok(ent) = ent else {
            return false;
        };
        let Ok(ft) = ent.file_type() else {
            return false;
        };
        if ft.is_symlink() || !ft.is_file() {
            return false;
        }
        let name = ent.file_name().to_string_lossy().to_ascii_lowercase();
        if !name.ends_with(".lock") {
            return false;
        }
    }
    true
}

fn merge_slash_command_usage_json(user_path: &Path, runtime_path: &Path) {
    let Ok(user_meta) = fs::symlink_metadata(user_path) else {
        return;
    };
    let Ok(rt_meta) = fs::symlink_metadata(runtime_path) else {
        return;
    };
    if user_meta.file_type().is_symlink()
        || !user_meta.file_type().is_file()
        || rt_meta.file_type().is_symlink()
        || !rt_meta.file_type().is_file()
    {
        return;
    }
    let (Ok(user_raw), Ok(rt_raw)) = (fs::read(user_path), fs::read(runtime_path)) else {
        return;
    };
    let (Ok(mut user_val), Ok(rt_val)) = (
        serde_json::from_slice::<Value>(&user_raw),
        serde_json::from_slice::<Value>(&rt_raw),
    ) else {
        return;
    };
    let changed = match (&mut user_val, rt_val) {
        (Value::Array(u_arr), Value::Array(r_arr)) => {
            let mut added = false;
            for item in r_arr {
                if !u_arr.contains(&item) {
                    u_arr.push(item);
                    added = true;
                }
            }
            added
        }
        (Value::Object(u_obj), Value::Object(r_obj)) => {
            let mut added = false;
            for (k, v) in r_obj {
                if !u_obj.contains_key(&k) {
                    u_obj.insert(k, v);
                    added = true;
                }
            }
            added
        }
        _ => false,
    };
    if changed {
        if let Ok(bytes) = serde_json::to_vec(&user_val) {
            let _ = write_atomic_private(user_path, &bytes, 0o700, 0o600);
        }
    }
}

pub fn sync_managed_codex_home_links(
    source_home: &Path,
    managed_home: &Path,
    extra_forbidden_roots: &[PathBuf],
    preserve_links: &BTreeSet<String>,
) {
    let _ = fs::create_dir_all(managed_home);
    let _ = set_unix_mode(managed_home, 0o700);

    let resolved_source = resolve_absolute(source_home);
    let resolved_managed = resolve_absolute(managed_home);
    if resolved_source == resolved_managed {
        return;
    }
    if let (Ok(rs), Ok(rm)) = (
        fs::canonicalize(&resolved_source),
        fs::canonicalize(&resolved_managed),
    ) {
        if rs == rm {
            return;
        }
    }
    if fs::symlink_metadata(&resolved_managed).is_ok_and(|st| st.file_type().is_symlink()) {
        return;
    }

    let candidate_names: Vec<String> = match fs::read_dir(&resolved_source) {
        Ok(entries) => entries
            .flatten()
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect(),
        Err(_) => Vec::new(),
    };

    let mut forbidden = vec![resolved_managed.clone()];
    forbidden.extend(extra_forbidden_roots.iter().cloned());
    forbidden.push(resolved_source.clone());

    let mut active_valid = BTreeSet::new();
    for name in candidate_names {
        if is_isolated_codex_home_entry(&name) {
            continue;
        }
        let src = resolved_source.join(&name);
        let dst = resolved_managed.join(&name);
        if is_safe_codex_source_entry(&src, &forbidden, Some(&resolved_source)) {
            active_valid.insert(name.clone());
            match fs::symlink_metadata(&dst).ok() {
                None => {
                    let _ = symlink(&src, &dst);
                }
                Some(st) if st.file_type().is_symlink() => {
                    if fs::read_link(&dst).ok().as_deref() != Some(src.as_path()) {
                        replace_symlink_atomic(&src, &dst);
                    }
                }
                Some(st) if st.file_type().is_dir() => {
                    let is_empty_dir = fs::read_dir(&dst)
                        .ok()
                        .and_then(|mut it| it.next().transpose().ok())
                        .flatten()
                        .is_none();
                    let is_healable_mcp_locks = name.eq_ignore_ascii_case("mcp-oauth-locks")
                        && is_lock_only_directory(&dst);
                    if REPLACED_MANAGED_CACHE_DIRS.contains(&name.as_str())
                        || is_empty_dir
                        || is_healable_mcp_locks
                    {
                        let _ = fs::remove_dir_all(&dst);
                        let _ = symlink(&src, &dst);
                    }
                }
                Some(st) if st.file_type().is_file() => {
                    if name.eq_ignore_ascii_case("slash_command_usage.json") {
                        merge_slash_command_usage_json(&src, &dst);
                        replace_symlink_atomic(&src, &dst);
                    } else if REPLACED_MANAGED_CACHE_FILES
                        .iter()
                        .any(|candidate| candidate.eq_ignore_ascii_case(&name))
                    {
                        replace_symlink_atomic(&src, &dst);
                    }
                }
                Some(_) => {}
            }
        } else if fs::symlink_metadata(&dst).is_ok_and(|st| st.file_type().is_symlink()) {
            let _ = fs::remove_file(&dst);
        }
    }

    if let Ok(entries) = fs::read_dir(&resolved_managed) {
        for ent in entries.flatten() {
            let name = ent.file_name().to_string_lossy().into_owned();
            if preserve_links.contains(&name)
                || (active_valid.contains(&name) && !is_isolated_codex_home_entry(&name))
            {
                continue;
            }
            let p = resolved_managed.join(&name);
            if fs::symlink_metadata(&p).is_ok_and(|st| st.file_type().is_symlink()) {
                let _ = fs::remove_file(&p);
            }
        }
    }

    sync_managed_codex_dot_tmp_links(&resolved_source, &resolved_managed, &forbidden);
}

#[derive(Debug, Clone)]
pub struct RestoreCodexOutcome {
    codex_home: PathBuf,
    config_path: PathBuf,
    auth_path: PathBuf,
    user_config_path: PathBuf,
    restored_config: bool,
    removed_auth: bool,
}

impl RestoreCodexOutcome {
    pub fn codex_home(&self) -> &Path {
        &self.codex_home
    }

    pub fn config_path(&self) -> &Path {
        &self.config_path
    }

    pub fn auth_path(&self) -> &Path {
        &self.auth_path
    }

    pub fn user_config_path(&self) -> &Path {
        &self.user_config_path
    }

    pub fn restored_config(&self) -> bool {
        self.restored_config
    }

    pub fn removed_auth(&self) -> bool {
        self.removed_auth
    }
}

pub fn restore_local_codex_gateway_config(
    env: &BTreeMap<String, String>,
    previous_model_provider: Option<&str>,
    remove_auth_file: bool,
) -> Result<RestoreCodexOutcome, CloudAccountsError> {
    let managed_home = pdd_managed_codex_home(env);
    let config_path = managed_codex_config_path(env);
    let auth_path = managed_codex_auth_path(env);
    let user_config_path = local_codex_home(env).join("config.toml");
    let mut restored_config = false;
    let mut removed_auth = false;

    assert_no_symlink_codex_path(&config_path)?;
    let resolved_user_cfg = resolve_user_codex_config_target(
        &user_config_path,
        std::slice::from_ref(&managed_home),
        true,
    )?;
    let mut clean_user_data = Map::new();
    if let Some(read_p) = resolved_user_cfg.read_path() {
        let user_doc = read_codex_toml_object(read_p, true)?;
        if user_doc.exists() {
            let stripped = strip_gateway_from_toml_object(user_doc.data(), previous_model_provider);
            clean_user_data = stripped.next_data().clone();
            if stripped.changed() {
                let text = serialize_toml_config(
                    stripped.next_data(),
                    &user_config_path.to_string_lossy(),
                )?;
                write_atomic_private(
                    resolved_user_cfg.write_path(),
                    text.as_bytes(),
                    0o700,
                    0o600,
                )
                .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
                restored_config = true;
            }
        }
    }

    let managed_doc = read_codex_toml_object(&config_path, true)?;
    if managed_doc.exists() {
        let had_gw_openai = is_managed_codex_gateway_url(managed_doc.data().get("openai_base_url"));
        let had_gw_chatgpt =
            is_managed_codex_gateway_url(managed_doc.data().get("chatgpt_base_url"));
        let stripped = strip_gateway_from_toml_object(managed_doc.data(), previous_model_provider);
        if stripped.changed() {
            let mut next_managed = stripped.into_next_data();
            next_managed.insert(
                "cli_auth_credentials_store".to_string(),
                Value::String("file".to_string()),
            );
            if had_gw_openai {
                if let Some(u_url) = clean_user_data
                    .get("openai_base_url")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty())
                {
                    next_managed.insert(
                        "openai_base_url".to_string(),
                        Value::String(u_url.to_string()),
                    );
                }
            }
            if had_gw_chatgpt {
                if let Some(u_url) = clean_user_data
                    .get("chatgpt_base_url")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty())
                {
                    next_managed.insert(
                        "chatgpt_base_url".to_string(),
                        Value::String(u_url.to_string()),
                    );
                }
            }
            let text = serialize_toml_config(&next_managed, &config_path.to_string_lossy())?;
            write_atomic_private(&config_path, text.as_bytes(), 0o700, 0o600)
                .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
            restored_config = true;
        }
    }

    if remove_auth_file {
        assert_no_symlink_codex_path(&auth_path)?;
        if fs::metadata(&auth_path).is_ok_and(|m| m.file_type().is_file()) {
            match fs::remove_file(&auth_path) {
                Ok(()) => removed_auth = true,
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
                Err(err) => {
                    return Err(CloudAccountsError::new(
                        format!("remove {}: {err}", auth_path.display()),
                        "io_error",
                    ));
                }
            }
        }
    }

    if restored_config || removed_auth {
        stop_codex_app_server_daemon(&managed_home, env, None);
    }

    Ok(RestoreCodexOutcome {
        codex_home: managed_home,
        config_path,
        auth_path,
        user_config_path,
        restored_config,
        removed_auth,
    })
}

fn write_atomic_codex_pair(
    auth_path: &Path,
    auth_text: &str,
    config_path: &Path,
    config_text: &str,
) -> Result<(), CloudAccountsError> {
    let prev_auth = fs::read_to_string(auth_path).ok();
    let prev_config = fs::read_to_string(config_path).ok();

    let res = write_atomic_private(config_path, config_text.as_bytes(), 0o700, 0o600)
        .and_then(|()| write_atomic_private(auth_path, auth_text.as_bytes(), 0o700, 0o600));
    if let Err(err) = res {
        if let Some(pc) = prev_config {
            let _ = write_atomic_private(config_path, pc.as_bytes(), 0o700, 0o600);
        } else {
            let _ = fs::remove_file(config_path);
        }
        if let Some(pa) = prev_auth {
            let _ = write_atomic_private(auth_path, pa.as_bytes(), 0o700, 0o600);
        } else {
            let _ = fs::remove_file(auth_path);
        }
        return Err(CloudAccountsError::new(err, "io_error"));
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct MaterializedCodexOutcome {
    codex_home: PathBuf,
    auth_path: PathBuf,
    config_path: PathBuf,
    managed_codex_gateway: bool,
    codex_gateway_url: Option<String>,
    previous_codex_model_provider: Option<String>,
}

impl MaterializedCodexOutcome {
    pub fn codex_home(&self) -> &Path {
        &self.codex_home
    }

    pub fn auth_path(&self) -> &Path {
        &self.auth_path
    }

    pub fn config_path(&self) -> &Path {
        &self.config_path
    }

    pub fn managed_codex_gateway(&self) -> bool {
        self.managed_codex_gateway
    }

    pub fn codex_gateway_url(&self) -> Option<&str> {
        self.codex_gateway_url.as_deref()
    }

    pub fn previous_codex_model_provider(&self) -> Option<&str> {
        self.previous_codex_model_provider.as_deref()
    }
}

pub fn materialize_local_codex_auth(
    auth_or_lease: &Value,
    env: &BTreeMap<String, String>,
    previous_managed_codex_gateway: bool,
    previous_codex_model_provider: Option<&str>,
    now_ms: Option<i64>,
) -> Result<MaterializedCodexOutcome, CloudAccountsError> {
    let managed_home = pdd_managed_codex_home(env);
    let auth_path = managed_codex_auth_path(env);
    let config_path = managed_codex_config_path(env);
    let user_home = local_codex_home(env);
    let user_config_path = local_codex_home(env).join("config.toml");

    let is_gateway =
        auth_or_lease.get("delivery_mode").and_then(Value::as_str) == Some("gateway_grant");
    let endpoints = if is_gateway {
        Some(resolve_codex_gateway_endpoints(auth_or_lease, None, true)?)
    } else {
        None
    };
    let stripped = if is_gateway {
        None
    } else {
        Some(strip_codex_auth_bundle(auth_or_lease))
    };

    assert_no_symlink_codex_path(&auth_path)?;
    assert_no_symlink_codex_path(&config_path)?;
    let resolved_user_cfg = resolve_user_codex_config_target(
        &user_config_path,
        std::slice::from_ref(&managed_home),
        true,
    )?;
    let user_doc = match resolved_user_cfg.read_path() {
        Some(p) => read_codex_toml_object(p, true)?,
        None => read_codex_toml_object(&user_config_path, false)?,
    };
    let user_cur_provider = user_doc
        .data()
        .get("model_provider")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    let managed_doc = read_codex_toml_object(&config_path, false)?;
    let managed_cur_provider = managed_doc
        .data()
        .get("model_provider")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");

    let fallback_prior = if !user_cur_provider.is_empty()
        && user_cur_provider != CODEX_GATEWAY_PROVIDER_ID
    {
        Some(user_cur_provider.to_string())
    } else if !managed_cur_provider.is_empty() && managed_cur_provider != CODEX_GATEWAY_PROVIDER_ID
    {
        Some(managed_cur_provider.to_string())
    } else {
        previous_codex_model_provider
            .map(str::trim)
            .filter(|s| !s.is_empty() && *s != CODEX_GATEWAY_PROVIDER_ID)
            .map(String::from)
    };

    let cleaned_user = strip_gateway_from_toml_object(user_doc.data(), fallback_prior.as_deref());
    if user_doc.exists()
        && (cleaned_user.changed() || previous_managed_codex_gateway)
        && cleaned_user.changed()
    {
        let text = serialize_toml_config(
            cleaned_user.next_data(),
            &user_config_path.to_string_lossy(),
        )?;
        write_atomic_private(
            resolved_user_cfg.write_path(),
            text.as_bytes(),
            0o700,
            0o600,
        )
        .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
    }

    sync_managed_codex_home_links(&user_home, &managed_home, &[], &BTreeSet::new());

    if let Some(ep) = endpoints {
        let codex_api_url = ep.codex_api_url().unwrap_or("");
        let backend_api_url = ep.backend_api_url().unwrap_or("");
        let mut prev_providers = cleaned_user
            .next_data()
            .get("model_providers")
            .and_then(Value::as_object)
            .cloned()
            .unwrap_or_default();
        let provider_block = build_codex_gateway_provider_block(
            codex_api_url,
            ep.native_backend_api(),
            ep.embedded_lease_grant(),
            Some(ep.grant_token()),
            "inline",
        );
        prev_providers.insert(
            CODEX_GATEWAY_PROVIDER_ID.to_string(),
            Value::Object(provider_block),
        );

        let effective_sqlite = resolve_effective_sqlite_home(
            Some(&user_home),
            None,
            Some(cleaned_user.next_data()),
            env,
        );
        let mut raw_next = cleaned_user.into_next_data();
        raw_next.insert(
            "cli_auth_credentials_store".to_string(),
            Value::String("file".to_string()),
        );
        raw_next.insert(
            "openai_base_url".to_string(),
            Value::String(codex_api_url.to_string()),
        );
        raw_next.insert(
            "chatgpt_base_url".to_string(),
            Value::String(backend_api_url.to_string()),
        );
        if let Some(sq) = effective_sqlite {
            raw_next.insert("sqlite_home".to_string(), Value::String(sq));
        }
        let features = build_codex_gateway_feature_patch(
            raw_next.get("features").and_then(Value::as_object),
            ep.native_backend_api(),
            false,
        );
        raw_next.insert("features".to_string(), Value::Object(features));
        raw_next.insert("model_providers".to_string(), Value::Object(prev_providers));
        raw_next.remove("model_provider");

        let next_config =
            remap_codex_home_config_object(&raw_next, Some(&user_home), Some(&managed_home), env);
        let serialized_cfg = serialize_toml_config(&next_config, &config_path.to_string_lossy())?;
        let plan_type = auth_or_lease
            .get("plan_type")
            .or_else(|| auth_or_lease.get("plan"))
            .and_then(Value::as_str);
        let seat_account_id = auth_or_lease.get("account_id").and_then(Value::as_str);
        let seat_label = auth_or_lease.get("label").and_then(Value::as_str);
        let auth_val = build_gateway_auth_json_for_seat(
            ep.grant_token(),
            plan_type,
            seat_account_id,
            seat_label,
            codex_seat_scoped_ids_enabled(auth_or_lease),
            now_ms,
        );
        let auth_text = format!(
            "{}\n",
            serde_json::to_string_pretty(&auth_val).unwrap_or_else(|_| "{}".to_string())
        );

        let existing_cfg = fs::read_to_string(&config_path).ok();
        if existing_cfg.as_deref() == Some(serialized_cfg.as_str()) {
            write_atomic_private(&auth_path, auth_text.as_bytes(), 0o700, 0o600)
                .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
        } else {
            write_atomic_codex_pair(&auth_path, &auth_text, &config_path, &serialized_cfg)?;
        }

        return Ok(MaterializedCodexOutcome {
            codex_home: managed_home,
            auth_path,
            config_path,
            managed_codex_gateway: true,
            codex_gateway_url: ep.gateway_url().map(String::from),
            previous_codex_model_provider: fallback_prior,
        });
    }

    let effective_sqlite =
        resolve_effective_sqlite_home(Some(&user_home), None, Some(cleaned_user.next_data()), env);
    let mut raw_owner = cleaned_user.into_next_data();
    raw_owner.insert(
        "cli_auth_credentials_store".to_string(),
        Value::String("file".to_string()),
    );
    if let Some(sq) = effective_sqlite {
        raw_owner.insert("sqlite_home".to_string(), Value::String(sq));
    }
    let next_owner =
        remap_codex_home_config_object(&raw_owner, Some(&user_home), Some(&managed_home), env);
    let serialized_cfg = serialize_toml_config(&next_owner, &config_path.to_string_lossy())?;
    let auth_text = format!(
        "{}\n",
        serde_json::to_string_pretty(&stripped.unwrap_or_else(|| json!({})))
            .unwrap_or_else(|_| "{}".to_string())
    );
    write_atomic_codex_pair(&auth_path, &auth_text, &config_path, &serialized_cfg)?;
    Ok(MaterializedCodexOutcome {
        codex_home: managed_home,
        auth_path,
        config_path,
        managed_codex_gateway: false,
        codex_gateway_url: None,
        previous_codex_model_provider: None,
    })
}

fn symlink(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        if src.is_dir() {
            std::os::windows::fs::symlink_dir(src, dst)
        } else {
            std::os::windows::fs::symlink_file(src, dst)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn feature_patch_keeps_shell_snapshot_and_disables_shared_apps() {
        let mut prev = Map::new();
        prev.insert("apps".to_string(), Value::Bool(true));
        prev.insert("custom_flag".to_string(), Value::Bool(true));

        let native = build_codex_gateway_feature_patch(Some(&prev), true, true);
        assert_eq!(native.get("daemon_auto_start"), Some(&Value::Bool(false)));
        assert_eq!(native.get("shell_snapshot"), None);
        assert_eq!(native.get("apps"), Some(&Value::Bool(false)));
        assert_eq!(native.get("custom_flag"), Some(&Value::Bool(true)));
        assert_eq!(native.get("responses_websockets"), None);

        let legacy = build_codex_gateway_feature_patch(Some(&prev), false, false);
        assert_eq!(
            legacy.get("responses_websockets"),
            Some(&Value::Bool(false))
        );
        assert_eq!(legacy.get("apps"), Some(&Value::Bool(false)));
        assert_eq!(legacy.get("custom_flag"), Some(&Value::Bool(true)));
    }

    #[test]
    fn gateway_cli_args_toggle_apps_keep_shell_snapshot_and_preserve_openai_api_key() {
        let env = BTreeMap::new();
        for (native_backend_api, features_apps) in [(true, true), (true, false), (false, false)] {
            let args = build_codex_gateway_cli_args(&CodexGatewayCliArgsInput {
                backend_api_url: "https://accounts.example.invalid/v1/codex-gateway/backend-api",
                user_codex_home: None,
                runtime_codex_home: None,
                empty_subshell_codex_home: None,
                user_config_text: None,
                native_backend_api,
                features_apps,
                codex_args: &[],
                cwd: None,
                env: &env,
            });
            let pairs: Vec<(&str, &str)> = args
                .windows(2)
                .filter(|w| w[0] == "-c")
                .map(|w| (w[0].as_str(), w[1].as_str()))
                .collect();
            assert!(pairs.contains(&("-c", "features.daemon_auto_start=false")));
            assert!(!pairs.contains(&("-c", "features.shell_snapshot=false")));
            let expected_apps = if features_apps {
                "features.apps=true"
            } else {
                "features.apps=false"
            };
            assert!(pairs.contains(&("-c", expected_apps)));
            let joined = args.join(" ");
            assert!(!joined.contains("OPENAI_API_KEY"));
        }
    }

    #[test]
    fn gateway_auth_json_populates_synthetic_grant_as_refresh_token() {
        let grant = "pddg_lse_refresh_test_token";
        let auth = build_gateway_auth_json(grant, Some("pro"), Some(1_750_000_000_000));
        assert_eq!(
            auth.pointer("/tokens/access_token").and_then(Value::as_str),
            Some(grant)
        );
        assert_eq!(
            auth.pointer("/tokens/refresh_token")
                .and_then(Value::as_str),
            Some(grant)
        );
    }
}

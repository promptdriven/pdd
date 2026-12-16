// Prompt: prompts/cli/runtime-telemetry.prompt.md

//! Normalized privacy-respecting repository metadata, `pdd.json` budget/telemetry config,
//! and per-run budget circuit-breaker evaluation.

use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_context, git_exec};
use pdd_infra::glob_regex::sha256_hex;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::OnceLock;

pub const MAX_TOKENS_LIMIT: u64 = 1_000_000_000;
pub const MAX_COST_MICROS_LIMIT: u64 = 10_000_000_000; // $10,000.00
pub const MAX_CONSECUTIVE_RETRIES_LIMIT: u64 = 100;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TelemetryConfigError {
    pub code: &'static str,
    pub message: String,
}

impl TelemetryConfigError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RepoMetadata {
    pub enabled: bool,
    pub repo_slug: Option<String>,
    pub project_id: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BudgetLimits {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_tokens: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_cost_micros: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_consecutive_retries: Option<u64>,
}

impl BudgetLimits {
    pub fn is_active(&self) -> bool {
        self.max_tokens.is_some()
            || self.max_cost_micros.is_some()
            || self.max_consecutive_retries.is_some()
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProjectTelemetryConfig {
    pub repo_metadata: Option<bool>,
    pub project_id: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProjectRuntimeConfig {
    pub budget: BudgetLimits,
    pub telemetry: ProjectTelemetryConfig,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservedBudgetUsage {
    pub total_tokens: u64,
    pub cost_micros: u64,
    pub consecutive_retries: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BudgetTripVerdict {
    pub tripped: bool,
    pub outcome: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub trigger: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub observed: Option<u64>,
}

fn slug_part_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_.-]{1,100}$").expect("re"))
}

fn project_id_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$").expect("re"))
}

fn sha256_hex_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^[0-9a-f]{64}$").expect("re"))
}

/// Normalize a GitHub remote URL into `owner/name`, stripping credentials, port, query, fragment,
/// surrounding slashes, and trailing `.git`. Local paths and non-GitHub URLs return `None`.
pub fn normalize_github_repo_slug(origin_url: &str) -> Option<String> {
    let u = origin_url.trim();
    if u.is_empty() {
        return None;
    }
    let path = if u.contains("://") {
        let (scheme, after_scheme) = u.split_once("://")?;
        let scheme_lc = scheme.to_ascii_lowercase();
        if !matches!(scheme_lc.as_str(), "https" | "ssh" | "git+ssh") {
            return None;
        }
        let (authority, rest) = after_scheme.split_once('/')?;
        let host_port = authority.rsplit('@').next().unwrap_or(authority);
        let host = host_port.split(':').next().unwrap_or(host_port);
        if !host.eq_ignore_ascii_case("github.com") {
            return None;
        }
        rest
    } else if let Some((prefix, rest)) = u.split_once(':') {
        let (user, host) = prefix.split_once('@')?;
        if !user.eq_ignore_ascii_case("git") || !host.eq_ignore_ascii_case("github.com") {
            return None;
        }
        rest
    } else {
        return None;
    };

    let no_qf = path.split(['?', '#']).next().unwrap_or(path);
    let trimmed = no_qf.trim_matches('/');
    let stripped = trimmed.strip_suffix(".git").unwrap_or(trimmed);
    let mut parts = stripped.split('/');
    let owner = parts.next()?;
    let name = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    if owner == "." || owner == ".." || name == "." || name == ".." {
        return None;
    }
    if !slug_part_re().is_match(owner) || !slug_part_re().is_match(name) {
        return None;
    }
    Some(format!("{owner}/{name}"))
}

pub fn validate_project_id(raw: &str) -> Result<String, TelemetryConfigError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.contains("..") || !project_id_re().is_match(trimmed) {
        return Err(TelemetryConfigError::new(
            "invalid_project_id",
            format!(
                "Invalid telemetry.project_id \"{raw}\". Use 1..64 ASCII letters, digits, '.', '_', or '-' starting with a letter or digit (no '..' or path separators)."
            ),
        ));
    }
    Ok(trimmed.to_string())
}

pub fn resolve_repo_metadata(
    origin_url: Option<&str>,
    git_common_dir_sha256: Option<&str>,
    config_project_id: Option<&str>,
    opt_out: bool,
) -> Result<RepoMetadata, TelemetryConfigError> {
    if opt_out {
        return Ok(RepoMetadata {
            enabled: false,
            repo_slug: None,
            project_id: None,
        });
    }

    let explicit_id = match config_project_id {
        Some(raw) => Some(validate_project_id(raw)?),
        None => None,
    };

    let repo_slug = origin_url.and_then(normalize_github_repo_slug);
    let project_id = if let Some(id) = explicit_id {
        Some(id)
    } else if let Some(ref slug) = repo_slug {
        let input = format!("pdd-project:v1:repo:{}", slug.to_ascii_lowercase());
        Some(format!("proj-{}", &sha256_hex(input.as_bytes())[..16]))
    } else if let Some(hash) = git_common_dir_sha256
        .map(str::trim)
        .filter(|h| sha256_hex_re().is_match(h))
    {
        let input = format!("pdd-project:v1:git:{}", hash.to_ascii_lowercase());
        Some(format!("proj-{}", &sha256_hex(input.as_bytes())[..16]))
    } else {
        None
    };

    Ok(RepoMetadata {
        enabled: true,
        repo_slug,
        project_id,
    })
}

pub fn is_repo_metadata_opted_out(
    env: &BTreeMap<String, String>,
    cli_no_repo_metadata: bool,
    config: &ProjectTelemetryConfig,
) -> bool {
    if cli_no_repo_metadata || config.repo_metadata == Some(false) {
        return true;
    }
    if env
        .get("PDD_NO_REPO_METADATA")
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
    {
        return true;
    }
    if env.get("PDD_TELEMETRY").is_some_and(|v| {
        matches!(
            v.trim().to_ascii_lowercase().as_str(),
            "0" | "false" | "off"
        )
    }) {
        return true;
    }
    false
}

pub fn resolve_repo_metadata_for_workspace(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    cli_no_repo_metadata: bool,
    config: &ProjectTelemetryConfig,
) -> Result<RepoMetadata, TelemetryConfigError> {
    let opt_out = is_repo_metadata_opted_out(env, cli_no_repo_metadata, config);
    if opt_out {
        return resolve_repo_metadata(None, None, None, true);
    }
    let origin = git_exec(cwd, &["remote", "get-url", "origin"]);
    let origin_str = origin.ok().then(|| origin.stdout_utf8());
    let common_hash =
        git_context(cwd).map(|ctx| sha256_hex(ctx.common_dir.to_string_lossy().as_bytes()));
    resolve_repo_metadata(
        origin_str.as_deref(),
        common_hash.as_deref(),
        config.project_id.as_deref(),
        false,
    )
}

/// Parse a positive decimal USD string into exact integer micro-dollars (`1 USD = 1_000_000` micros).
/// Accepts whole numbers or decimals with up to 6 fractional digits in `0.000001..=10000`.
pub fn parse_cost_usd_to_micros(raw: &str) -> Result<u64, TelemetryConfigError> {
    let trimmed = raw.trim();
    let clean = trimmed.strip_prefix('$').unwrap_or(trimmed);
    if clean.is_empty() {
        return Err(TelemetryConfigError::new(
            "invalid_max_cost",
            format!("Invalid --max-cost \"{raw}\". Use a positive USD amount up to 10000 (e.g. 0.50 or 2.5)."),
        ));
    }
    let (whole_str, frac_str) = match clean.split_once('.') {
        Some((w, f)) => {
            if f.contains('.') || f.is_empty() || f.len() > 6 {
                return Err(TelemetryConfigError::new(
                    "invalid_max_cost",
                    format!("Invalid --max-cost \"{raw}\". Use a positive USD amount with at most 6 decimal places."),
                ));
            }
            (w, f)
        }
        None => (clean, ""),
    };
    if whole_str.is_empty()
        || !whole_str.bytes().all(|b| b.is_ascii_digit())
        || !frac_str.bytes().all(|b| b.is_ascii_digit())
    {
        return Err(TelemetryConfigError::new(
            "invalid_max_cost",
            format!("Invalid --max-cost \"{raw}\". Use a positive USD amount up to 10000 (e.g. 0.50 or 2.5)."),
        ));
    }
    let whole: u64 = whole_str.parse().map_err(|_| {
        TelemetryConfigError::new(
            "invalid_max_cost",
            format!("Invalid --max-cost \"{raw}\". Maximum allowed cost is 10000 USD."),
        )
    })?;
    let mut frac_micros = 0u64;
    if !frac_str.is_empty() {
        let mut padded = frac_str.to_string();
        while padded.len() < 6 {
            padded.push('0');
        }
        frac_micros = padded.parse::<u64>().unwrap_or(0);
    }
    let micros = whole
        .checked_mul(1_000_000)
        .and_then(|w| w.checked_add(frac_micros))
        .ok_or_else(|| {
            TelemetryConfigError::new(
                "invalid_max_cost",
                format!("Invalid --max-cost \"{raw}\". Maximum allowed cost is 10000 USD."),
            )
        })?;
    if micros == 0 || micros > MAX_COST_MICROS_LIMIT {
        return Err(TelemetryConfigError::new(
            "invalid_max_cost",
            format!("Invalid --max-cost \"{raw}\". Use an amount between 0.000001 and 10000 USD."),
        ));
    }
    Ok(micros)
}

pub fn parse_budget_and_telemetry_value(
    parsed: &Value,
    source: &str,
) -> Result<ProjectRuntimeConfig, TelemetryConfigError> {
    let mut out = ProjectRuntimeConfig::default();
    let Some(root_obj) = parsed.as_object() else {
        return Ok(out);
    };

    if let Some(budget_val) = root_obj.get("budget").filter(|v| !v.is_null()) {
        let Some(bobj) = budget_val.as_object() else {
            return Err(TelemetryConfigError::new(
                "invalid_budget_config",
                format!("\"budget\" in {source} must be a JSON object."),
            ));
        };
        for key in bobj.keys() {
            if !matches!(
                key.as_str(),
                "max_tokens" | "max_cost_usd" | "max_consecutive_retries"
            ) {
                return Err(TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("Unknown \"budget.{key}\" key in {source}."),
                ));
            }
        }
        if let Some(v) = bobj.get("max_tokens").filter(|v| !v.is_null()) {
            let n = v.as_u64().ok_or_else(|| {
                TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("\"budget.max_tokens\" in {source} must be an integer between 1 and {MAX_TOKENS_LIMIT}."),
                )
            })?;
            if !(1..=MAX_TOKENS_LIMIT).contains(&n) {
                return Err(TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("\"budget.max_tokens\" in {source} must be between 1 and {MAX_TOKENS_LIMIT}."),
                ));
            }
            out.budget.max_tokens = Some(n);
        }
        if let Some(v) = bobj.get("max_cost_usd").filter(|v| !v.is_null()) {
            let raw = if let Some(s) = v.as_str() {
                s.to_string()
            } else if v.is_number() {
                v.to_string()
            } else {
                return Err(TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("\"budget.max_cost_usd\" in {source} must be a positive USD number or decimal string."),
                ));
            };
            let micros = parse_cost_usd_to_micros(&raw).map_err(|e| {
                TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("\"budget.max_cost_usd\" in {source}: {}", e.message),
                )
            })?;
            out.budget.max_cost_micros = Some(micros);
        }
        if let Some(v) = bobj.get("max_consecutive_retries").filter(|v| !v.is_null()) {
            let n = v.as_u64().ok_or_else(|| {
                TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("\"budget.max_consecutive_retries\" in {source} must be an integer between 1 and {MAX_CONSECUTIVE_RETRIES_LIMIT}."),
                )
            })?;
            if !(1..=MAX_CONSECUTIVE_RETRIES_LIMIT).contains(&n) {
                return Err(TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("\"budget.max_consecutive_retries\" in {source} must be between 1 and {MAX_CONSECUTIVE_RETRIES_LIMIT}."),
                ));
            }
            out.budget.max_consecutive_retries = Some(n);
        }
    }

    if let Some(tel_val) = root_obj.get("telemetry").filter(|v| !v.is_null()) {
        let Some(tobj) = tel_val.as_object() else {
            return Err(TelemetryConfigError::new(
                "invalid_budget_config",
                format!("\"telemetry\" in {source} must be a JSON object."),
            ));
        };
        for key in tobj.keys() {
            if !matches!(key.as_str(), "repo_metadata" | "project_id") {
                return Err(TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("Unknown \"telemetry.{key}\" key in {source}."),
                ));
            }
        }
        if let Some(v) = tobj.get("repo_metadata").filter(|v| !v.is_null()) {
            let flag = v.as_bool().ok_or_else(|| {
                TelemetryConfigError::new(
                    "invalid_budget_config",
                    format!("\"telemetry.repo_metadata\" in {source} must be a boolean."),
                )
            })?;
            out.telemetry.repo_metadata = Some(flag);
        }
        if let Some(v) = tobj.get("project_id").filter(|v| !v.is_null()) {
            let raw = v.as_str().ok_or_else(|| {
                TelemetryConfigError::new(
                    "invalid_project_id",
                    format!("\"telemetry.project_id\" in {source} must be a string."),
                )
            })?;
            out.telemetry.project_id = Some(validate_project_id(raw)?);
        }
    }

    Ok(out)
}

pub fn load_project_runtime_config(
    root: &Path,
) -> Result<ProjectRuntimeConfig, TelemetryConfigError> {
    match read_regular_bytes(root, "pdd.json", DEFAULT_MAX_FILE_BYTES, false) {
        ReadStatus::Missing => Ok(ProjectRuntimeConfig::default()),
        ReadStatus::Symlink => Err(TelemetryConfigError::new(
            "invalid_budget_config",
            "pdd.json must be a regular file, not a symlink.",
        )),
        ReadStatus::NonFile => Err(TelemetryConfigError::new(
            "invalid_budget_config",
            "pdd.json must be a regular file.",
        )),
        ReadStatus::TooLarge => Err(TelemetryConfigError::new(
            "invalid_budget_config",
            format!("pdd.json exceeds maximum supported size ({DEFAULT_MAX_FILE_BYTES} bytes)."),
        )),
        ReadStatus::IoError(detail) => Err(TelemetryConfigError::new(
            "invalid_budget_config",
            format!("Could not read pdd.json: {detail}"),
        )),
        ReadStatus::Ok(bytes) => {
            let raw = String::from_utf8(bytes).map_err(|_| {
                TelemetryConfigError::new("invalid_budget_config", "pdd.json must be valid UTF-8.")
            })?;
            let parsed: Value = serde_json::from_str(&raw).map_err(|_| {
                TelemetryConfigError::new(
                    "invalid_budget_config",
                    "pdd.json contains invalid JSON.",
                )
            })?;
            parse_budget_and_telemetry_value(&parsed, "pdd.json")
        }
    }
}

pub fn resolve_budget_config(
    cli_max_tokens: Option<u64>,
    cli_max_cost_micros: Option<u64>,
    cli_max_consecutive_retries: Option<u64>,
    config_budget: Option<&BudgetLimits>,
) -> Result<BudgetLimits, TelemetryConfigError> {
    let max_tokens = cli_max_tokens.or_else(|| config_budget.and_then(|b| b.max_tokens));
    let max_cost_micros =
        cli_max_cost_micros.or_else(|| config_budget.and_then(|b| b.max_cost_micros));
    let max_consecutive_retries = cli_max_consecutive_retries
        .or_else(|| config_budget.and_then(|b| b.max_consecutive_retries));

    if let Some(n) = max_tokens {
        if !(1..=MAX_TOKENS_LIMIT).contains(&n) {
            return Err(TelemetryConfigError::new(
                "invalid_budget_config",
                format!("--max-tokens must be between 1 and {MAX_TOKENS_LIMIT}."),
            ));
        }
    }
    if let Some(m) = max_cost_micros {
        if !(1..=MAX_COST_MICROS_LIMIT).contains(&m) {
            return Err(TelemetryConfigError::new(
                "invalid_budget_config",
                "Maximum cost must be between 0.000001 and 10000 USD.",
            ));
        }
    }
    if let Some(r) = max_consecutive_retries {
        if !(1..=MAX_CONSECUTIVE_RETRIES_LIMIT).contains(&r) {
            return Err(TelemetryConfigError::new(
                "invalid_budget_config",
                format!(
                    "--max-consecutive-retries must be between 1 and {MAX_CONSECUTIVE_RETRIES_LIMIT}."
                ),
            ));
        }
    }

    Ok(BudgetLimits {
        max_tokens,
        max_cost_micros,
        max_consecutive_retries,
    })
}

/// Evaluate observed run telemetry against active budget limits in strict priority order:
/// `max_tokens` -> `max_cost` -> `max_consecutive_retries`.
pub fn evaluate_budget_trip(
    limits: &BudgetLimits,
    observed: &ObservedBudgetUsage,
) -> BudgetTripVerdict {
    if let Some(limit) = limits.max_tokens {
        if observed.total_tokens >= limit {
            return BudgetTripVerdict {
                tripped: true,
                outcome: "budget_exceeded".to_string(),
                trigger: Some("max_tokens".to_string()),
                limit: Some(limit),
                observed: Some(observed.total_tokens),
            };
        }
    }
    if let Some(limit) = limits.max_cost_micros {
        if observed.cost_micros >= limit {
            return BudgetTripVerdict {
                tripped: true,
                outcome: "budget_exceeded".to_string(),
                trigger: Some("max_cost".to_string()),
                limit: Some(limit),
                observed: Some(observed.cost_micros),
            };
        }
    }
    if let Some(limit) = limits.max_consecutive_retries {
        if observed.consecutive_retries >= limit {
            return BudgetTripVerdict {
                tripped: true,
                outcome: "budget_exceeded".to_string(),
                trigger: Some("max_consecutive_retries".to_string()),
                limit: Some(limit),
                observed: Some(observed.consecutive_retries),
            };
        }
    }
    BudgetTripVerdict {
        tripped: false,
        outcome: "ok".to_string(),
        trigger: None,
        limit: None,
        observed: None,
    }
}

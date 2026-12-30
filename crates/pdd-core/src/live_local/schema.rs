// Prompt: prompts/cli/live-local.prompt.md

//! Strict parser and validator for `pdd.json` live-local declarations:
//! `needs` (`spawn`, `tool`, `test-api`, `real`, plus fail-closed unknown kinds),
//! `runtime_parts`, and `proof_clauses`.
//!
//! Uses `parse_strict_exact_json` to reject duplicate keys anywhere in `pdd.json`.
//! Rejects repo-supplied `must_match`, credentials, mounts, privileges, invalid
//! host syntax, non-positive limits, escaping paths, unknown catalog aliases,
//! and dangling part/need references.

use super::catalog::lookup_catalog_image;
use crate::scenario::exact_json::{parse_strict_exact_json, ExactValue};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

/// Built-in non-optional ceiling applied by PDD to every `test-api` need.
pub const DEFAULT_PDD_MAX_CALLS_PER_RUN: u64 = 50;
pub const DEFAULT_PDD_MAX_CALLS_PER_24H: u64 = 500;

/// Forbidden security keys that repository config may NEVER supply on a need.
const FORBIDDEN_SECURITY_KEYS: &[&str] = &[
    "must_match",
    "key",
    "token",
    "secret",
    "headers",
    "approved",
    "credentials",
    "mounts",
    "volumes",
    "privileged",
    "flags",
    "cap_add",
    "devices",
    "network",
    "proxy",
    "approval",
];

/// Required proof strength for an acceptance clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofLevel {
    Simulated,
    LiveLocal,
}

impl ProofLevel {
    pub const fn as_str(&self) -> &'static str {
        match self {
            ProofLevel::Simulated => "Simulated",
            ProofLevel::LiveLocal => "Live-local",
        }
    }
}

/// Kind of declared project need.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum NeedKind {
    Spawn,
    Tool,
    TestApi,
    Real,
    Unknown(String),
}

impl NeedKind {
    pub fn parse(raw: &str) -> Self {
        match raw {
            "spawn" => Self::Spawn,
            "tool" => Self::Tool,
            "test-api" => Self::TestApi,
            "real" => Self::Real,
            other => Self::Unknown(other.to_string()),
        }
    }

    pub fn as_str(&self) -> &str {
        match self {
            Self::Spawn => "spawn",
            Self::Tool => "tool",
            Self::TestApi => "test-api",
            Self::Real => "real",
            Self::Unknown(s) => s.as_str(),
        }
    }
}

/// Positive per-run and per-24h call caps for `test-api` needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestApiLimits {
    pub max_calls_per_run: u64,
    pub max_calls_per_24h: u64,
}

impl TestApiLimits {
    pub const fn new(max_calls_per_run: u64, max_calls_per_24h: u64) -> Self {
        Self {
            max_calls_per_run,
            max_calls_per_24h,
        }
    }

    pub const fn is_valid(&self) -> bool {
        self.max_calls_per_run >= 1 && self.max_calls_per_24h >= 1
    }

    pub const fn default_pdd_ceiling() -> Self {
        Self {
            max_calls_per_run: DEFAULT_PDD_MAX_CALLS_PER_RUN,
            max_calls_per_24h: DEFAULT_PDD_MAX_CALLS_PER_24H,
        }
    }
}

/// Positive per-run and optional per-24h call caps for `real` needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct RealLimits {
    pub max_calls_per_run: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_calls_per_24h: Option<u64>,
}

impl RealLimits {
    pub const fn new(max_calls_per_run: u64, max_calls_per_24h: Option<u64>) -> Self {
        Self {
            max_calls_per_run,
            max_calls_per_24h,
        }
    }

    pub const fn is_valid(&self) -> bool {
        self.max_calls_per_run >= 1 && !matches!(self.max_calls_per_24h, Some(0))
    }
}

/// Spawn target selector: either a built-in digest-pinned catalog image or a
/// relative executable inside the disposable repo copy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpawnTarget {
    Image {
        alias: String,
    },
    Program {
        program: String,
        args: Vec<String>,
        ports: BTreeMap<String, u16>,
    },
}

/// Validated project need entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NeedSpec {
    Spawn(SpawnTarget),
    Tool {
        binary: String,
    },
    TestApi {
        hosts: Vec<String>,
        limits: TestApiLimits,
        human: String,
    },
    Real {
        target: String,
        limits: RealLimits,
        human: Option<String>,
    },
    /// Unrecognized need kind (no forbidden security fields): fails closed
    /// like an unapproved `real` need until explicitly approved per run.
    Unknown {
        kind: String,
    },
}

impl NeedSpec {
    pub fn kind(&self) -> NeedKind {
        match self {
            Self::Spawn(_) => NeedKind::Spawn,
            Self::Tool { .. } => NeedKind::Tool,
            Self::TestApi { .. } => NeedKind::TestApi,
            Self::Real { .. } => NeedKind::Real,
            Self::Unknown { kind } => NeedKind::Unknown(kind.clone()),
        }
    }
}

/// Built-in trusted `must_match` regex patterns owned by PDD (never read from `pdd.json`).
pub fn builtin_must_match_pattern(host: &str) -> Option<&'static str> {
    let bare = host.split(':').next().unwrap_or(host);
    match bare {
        "api.stripe.com" => Some(r"^(sk|rk)_test_"),
        "api.github.com" => Some(r"^(ghp_|github_pat_)"),
        "api.openai.com" => Some(r"^sk-test-"),
        "api.twilio.com" => Some(r"^SK_test_"),
        _ => None,
    }
}

/// Validated `proof_clauses.<id>` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofClause {
    parts: Vec<String>,
    level: ProofLevel,
    needs: Vec<String>,
}

impl ProofClause {
    pub fn new(parts: Vec<String>, level: ProofLevel, needs: Vec<String>) -> Self {
        Self {
            parts,
            level,
            needs,
        }
    }

    pub fn parts(&self) -> &[String] {
        &self.parts
    }

    pub const fn level(&self) -> ProofLevel {
        self.level
    }

    pub fn needs(&self) -> &[String] {
        &self.needs
    }
}

/// Per-need or top-level declaration error collected during validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclarationError {
    need_id: Option<String>,
    message: String,
}

impl DeclarationError {
    pub fn for_need(need_id: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            need_id: Some(need_id.into()),
            message: message.into(),
        }
    }

    pub fn general(message: impl Into<String>) -> Self {
        Self {
            need_id: None,
            message: message.into(),
        }
    }

    pub fn need_id(&self) -> Option<&str> {
        self.need_id.as_deref()
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Parsed live-local project declarations from `pdd.json`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LiveLocalDeclarations {
    declared: bool,
    needs: BTreeMap<String, NeedSpec>,
    runtime_parts: Vec<String>,
    proof_clauses: BTreeMap<String, ProofClause>,
    errors: Vec<DeclarationError>,
}

impl LiveLocalDeclarations {
    pub fn is_declared(&self) -> bool {
        self.declared
    }

    pub fn is_valid(&self) -> bool {
        self.errors.is_empty()
    }

    pub fn needs(&self) -> &BTreeMap<String, NeedSpec> {
        &self.needs
    }

    pub fn runtime_parts(&self) -> &[String] {
        &self.runtime_parts
    }

    pub fn proof_clauses(&self) -> &BTreeMap<String, ProofClause> {
        &self.proof_clauses
    }

    pub fn errors(&self) -> &[DeclarationError] {
        &self.errors
    }

    pub fn invalid_need_ids(&self) -> Vec<String> {
        let mut out = BTreeSet::new();
        for err in &self.errors {
            if let Some(id) = err.need_id() {
                out.insert(id.to_string());
            }
        }
        out.into_iter().collect()
    }

    pub fn has_live_clauses(&self) -> bool {
        self.proof_clauses
            .values()
            .any(|c| c.level == ProofLevel::LiveLocal)
    }

    /// Returns true when `needs` declares at least one non-`real` dependency
    /// (`tool`, `spawn`, `test-api`, or fail-closed `unknown`) that runs automatically
    /// without manual `--real <need>` opt-in.
    pub fn has_automatic_needs(&self) -> bool {
        self.needs
            .values()
            .any(|spec| !matches!(spec, NeedSpec::Real { .. }))
    }

    /// Returns true when default execution activates live-local proof: either explicit
    /// `Live-local` `proof_clauses` exist, or `proof_clauses` is omitted/empty and at
    /// least one automatic need is declared under `needs`.
    ///
    /// Explicit `proof_clauses` with zero `Live-local` clauses (e.g. `Simulated`-only)
    /// are respected and return `false`.
    pub fn requires_default_live_proof(&self) -> bool {
        self.has_live_clauses() || (self.proof_clauses.is_empty() && self.has_automatic_needs())
    }

    /// Synthesize a default `"live-local"` `Live-local` proof clause covering all
    /// declared automatic (non-`real`) needs whenever declarations are valid,
    /// `proof_clauses` is empty, and at least one automatic need is declared.
    ///
    /// Invalid declarations, declarations with explicit `proof_clauses`, and declarations
    /// with no automatic needs are returned unchanged.
    pub fn with_default_live_clause_if_needed(&self) -> Self {
        if !self.is_valid() || !self.proof_clauses.is_empty() {
            return self.clone();
        }
        let need_ids: Vec<String> = self
            .needs
            .iter()
            .filter(|(_, spec)| !matches!(spec, NeedSpec::Real { .. }))
            .map(|(nid, _)| nid.clone())
            .collect();
        if need_ids.is_empty() {
            return self.clone();
        }
        let parts = if self.runtime_parts.is_empty() {
            vec!["app".to_string()]
        } else {
            self.runtime_parts.clone()
        };
        let mut clauses = BTreeMap::new();
        clauses.insert(
            "live-local".to_string(),
            ProofClause::new(parts.clone(), ProofLevel::LiveLocal, need_ids),
        );
        Self::from_parts(self.needs.clone(), parts, clauses)
    }

    pub fn from_parts(
        needs: BTreeMap<String, NeedSpec>,
        runtime_parts: Vec<String>,
        proof_clauses: BTreeMap<String, ProofClause>,
    ) -> Self {
        let declared = !needs.is_empty() || !runtime_parts.is_empty() || !proof_clauses.is_empty();
        Self {
            declared,
            needs,
            runtime_parts,
            proof_clauses,
            errors: Vec::new(),
        }
    }
}

/// Validate a need or endpoint identifier: `^[a-z][a-z0-9_-]*$`.
pub fn is_valid_need_id(id: &str) -> bool {
    let mut chars = id.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_' || c == '-')
}

/// Validate an installed executable basename: nonempty, no separators, no `..`,
/// no whitespace or control characters.
pub fn is_valid_tool_binary(binary: &str) -> bool {
    if binary.is_empty() || binary == "." || binary == ".." {
        return false;
    }
    !binary.chars().any(|c| {
        c == '/'
            || c == '\\'
            || c == ','
            || c == '='
            || c.is_control()
            || c.is_whitespace()
            || c == '\0'
    })
}

/// Validate a relative executable path inside the disposable repo copy.
pub fn is_safe_relative_program(path: &str) -> bool {
    if path.is_empty() || path.starts_with('/') || path.starts_with('\\') {
        return false;
    }
    if path
        .chars()
        .any(|c| c.is_control() || c == '\0' || c == '\\')
    {
        return false;
    }
    if path.len() >= 2 && path.as_bytes()[1] == b':' {
        return false;
    }
    let mut saw_segment = false;
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return false;
        }
        saw_segment = true;
    }
    saw_segment
}

/// Strict normalized host syntax validation for `test-api.hosts`:
/// lowercase hostname with optional explicit `:port` (`1..=65535`),
/// rejecting schemes (`://`), paths (`/`), credentials (`@`), whitespace,
/// uppercase characters, and wildcards (`*`).
pub fn is_valid_normalized_host(raw: &str) -> bool {
    if raw.is_empty()
        || raw.contains("://")
        || raw.contains('/')
        || raw.contains('\\')
        || raw.contains('@')
        || raw.contains('*')
        || raw.contains('?')
        || raw.contains('#')
        || raw
            .chars()
            .any(|c| c.is_whitespace() || c.is_control() || c.is_ascii_uppercase())
    {
        return false;
    }
    let (host, port_opt) = match raw.rsplit_once(':') {
        Some((h, p)) => (h, Some(p)),
        None => (raw, None),
    };
    if let Some(p) = port_opt {
        if p.is_empty() || p.starts_with('0') || !p.chars().all(|c| c.is_ascii_digit()) {
            return false;
        }
        if p.parse::<u16>().ok().is_none_or(|n| n == 0) {
            return false;
        }
    }
    if host.is_empty() || host.starts_with('.') || host.ends_with('.') || host.contains("..") {
        return false;
    }
    host.split('.').all(|label| {
        !label.is_empty()
            && !label.starts_with('-')
            && !label.ends_with('-')
            && label
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
    })
}

fn parse_positive_u64(val: &ExactValue) -> Option<u64> {
    let ExactValue::Int(num) = val else {
        return None;
    };
    let s = num.to_decimal_string();
    if s.contains('.') || s.starts_with('-') {
        return None;
    }
    let parsed: u64 = s.parse().ok()?;
    (parsed >= 1).then_some(parsed)
}

fn parse_u16_port(val: &ExactValue) -> Option<u16> {
    let n = parse_positive_u64(val)?;
    u16::try_from(n).ok()
}

fn parse_need_entry(id: &str, raw: &ExactValue) -> Result<NeedSpec, DeclarationError> {
    if !is_valid_need_id(id) {
        return Err(DeclarationError::for_need(
            id,
            format!(
                "Invalid need ID \"{id}\": must start with a lowercase letter and contain only [a-z0-9_-]."
            ),
        ));
    }
    let Some(entries) = raw.as_object() else {
        return Err(DeclarationError::for_need(
            id,
            format!("Need \"{id}\" must be a JSON object."),
        ));
    };
    let mut fields: BTreeMap<&str, &ExactValue> = BTreeMap::new();
    for (k, v) in entries {
        fields.insert(k.as_str(), v);
    }
    let Some(kind_raw) = fields.get("kind").and_then(|v| v.as_str()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Need \"{id}\" is missing string field \"kind\"."),
        ));
    };
    if kind_raw.trim().is_empty() {
        return Err(DeclarationError::for_need(
            id,
            format!("Need \"{id}\" has blank \"kind\"."),
        ));
    }
    match NeedKind::parse(kind_raw) {
        NeedKind::Tool => parse_tool_need(id, &fields),
        NeedKind::Spawn => parse_spawn_need(id, &fields),
        NeedKind::TestApi => parse_test_api_need(id, &fields),
        NeedKind::Real => parse_real_need(id, &fields),
        NeedKind::Unknown(unknown) => parse_unknown_need(id, &unknown, &fields),
    }
}

fn parse_tool_need(
    id: &str,
    fields: &BTreeMap<&str, &ExactValue>,
) -> Result<NeedSpec, DeclarationError> {
    for &key in fields.keys() {
        if key != "kind" && key != "binary" {
            return Err(DeclarationError::for_need(
                id,
                format!("Tool need \"{id}\" has disallowed field \"{key}\"."),
            ));
        }
    }
    let Some(binary) = fields.get("binary").and_then(|v| v.as_str()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Tool need \"{id}\" requires string field \"binary\"."),
        ));
    };
    if !is_valid_tool_binary(binary) {
        return Err(DeclarationError::for_need(
            id,
            format!(
                "Tool need \"{id}\" binary \"{binary}\" must be an executable basename with no path separators."
            ),
        ));
    }
    Ok(NeedSpec::Tool {
        binary: binary.to_string(),
    })
}

fn parse_spawn_need(
    id: &str,
    fields: &BTreeMap<&str, &ExactValue>,
) -> Result<NeedSpec, DeclarationError> {
    let has_image = fields.contains_key("image");
    let has_program = fields.contains_key("program");
    if has_image == has_program {
        return Err(DeclarationError::for_need(
            id,
            format!("Spawn need \"{id}\" must declare exactly one of \"image\" or \"program\"."),
        ));
    }
    if has_image {
        for &key in fields.keys() {
            if key != "kind" && key != "image" {
                return Err(DeclarationError::for_need(
                    id,
                    format!("Image spawn need \"{id}\" has disallowed field \"{key}\"."),
                ));
            }
        }
        let Some(alias) = fields.get("image").and_then(|v| v.as_str()) else {
            return Err(DeclarationError::for_need(
                id,
                format!("Spawn need \"{id}\" field \"image\" must be a string."),
            ));
        };
        if lookup_catalog_image(alias).is_none() {
            return Err(DeclarationError::for_need(
                id,
                format!(
                    "Spawn need \"{id}\" image \"{alias}\" is not in PDD's built-in digest-pinned catalog."
                ),
            ));
        }
        return Ok(NeedSpec::Spawn(SpawnTarget::Image {
            alias: alias.to_string(),
        }));
    }

    for &key in fields.keys() {
        if !matches!(key, "kind" | "program" | "args" | "ports") {
            return Err(DeclarationError::for_need(
                id,
                format!("Program spawn need \"{id}\" has disallowed field \"{key}\"."),
            ));
        }
    }
    let Some(program) = fields.get("program").and_then(|v| v.as_str()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Spawn need \"{id}\" field \"program\" must be a string."),
        ));
    };
    if !is_safe_relative_program(program) {
        return Err(DeclarationError::for_need(
            id,
            format!(
                "Spawn need \"{id}\" program \"{program}\" must be a safe relative path inside the repo copy."
            ),
        ));
    }
    let mut args = Vec::new();
    if let Some(raw_args) = fields.get("args") {
        let Some(items) = raw_args.as_array() else {
            return Err(DeclarationError::for_need(
                id,
                format!("Spawn need \"{id}\" field \"args\" must be an array of strings."),
            ));
        };
        for item in items {
            let Some(s) = item.as_str() else {
                return Err(DeclarationError::for_need(
                    id,
                    format!(
                        "Spawn need \"{id}\" field \"args\" must contain only literal strings."
                    ),
                ));
            };
            args.push(s.to_string());
        }
    }
    let mut ports = BTreeMap::new();
    if let Some(raw_ports) = fields.get("ports") {
        let Some(entries) = raw_ports.as_object() else {
            return Err(DeclarationError::for_need(
                id,
                format!("Spawn need \"{id}\" field \"ports\" must be an object."),
            ));
        };
        for (ep, val) in entries {
            if !is_valid_need_id(ep) {
                return Err(DeclarationError::for_need(
                    id,
                    format!("Spawn need \"{id}\" port endpoint \"{ep}\" is invalid."),
                ));
            }
            let Some(port) = parse_u16_port(val) else {
                return Err(DeclarationError::for_need(
                    id,
                    format!(
                        "Spawn need \"{id}\" port \"{ep}\" must be an integer between 1 and 65535."
                    ),
                ));
            };
            ports.insert(ep.clone(), port);
        }
    }
    Ok(NeedSpec::Spawn(SpawnTarget::Program {
        program: program.to_string(),
        args,
        ports,
    }))
}

fn parse_test_api_need(
    id: &str,
    fields: &BTreeMap<&str, &ExactValue>,
) -> Result<NeedSpec, DeclarationError> {
    for &key in fields.keys() {
        if matches!(
            key,
            "must_match" | "key" | "token" | "secret" | "headers" | "approved" | "credentials"
        ) {
            return Err(DeclarationError::for_need(
                id,
                format!(
                    "Invalid test-api need {id}: repo config cannot supply must_match or credentials."
                ),
            ));
        }
        if !matches!(key, "kind" | "hosts" | "limits" | "human") {
            return Err(DeclarationError::for_need(
                id,
                format!("Invalid test-api need {id}."),
            ));
        }
    }

    let Some(raw_hosts) = fields.get("hosts").and_then(|v| v.as_array()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Invalid test-api need {id}."),
        ));
    };
    if raw_hosts.is_empty() {
        return Err(DeclarationError::for_need(
            id,
            format!("Invalid test-api need {id}."),
        ));
    }
    let mut hosts = Vec::new();
    let mut seen = BTreeSet::new();
    for item in raw_hosts {
        let Some(h) = item.as_str() else {
            return Err(DeclarationError::for_need(
                id,
                format!("Invalid test-api need {id}."),
            ));
        };
        if !is_valid_normalized_host(h) || !seen.insert(h.to_string()) {
            return Err(DeclarationError::for_need(
                id,
                format!("Invalid test-api need {id}."),
            ));
        }
        hosts.push(h.to_string());
    }

    let Some(raw_limits) = fields.get("limits").and_then(|v| v.as_object()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Invalid test-api need {id}."),
        ));
    };
    let mut per_run = None;
    let mut per_24h = None;
    for (k, v) in raw_limits {
        match k.as_str() {
            "max_calls_per_run" => per_run = parse_positive_u64(v),
            "max_calls_per_24h" => per_24h = parse_positive_u64(v),
            _ => {
                return Err(DeclarationError::for_need(
                    id,
                    format!("Invalid test-api need {id}."),
                ));
            }
        }
    }
    let (Some(r), Some(d)) = (per_run, per_24h) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Invalid test-api need {id}."),
        ));
    };

    let Some(human) = fields.get("human").and_then(|v| v.as_str()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Invalid test-api need {id}."),
        ));
    };
    if human.trim().is_empty() {
        return Err(DeclarationError::for_need(
            id,
            format!("Invalid test-api need {id}."),
        ));
    }

    Ok(NeedSpec::TestApi {
        hosts,
        limits: TestApiLimits::new(r, d),
        human: human.to_string(),
    })
}

fn parse_real_need(
    id: &str,
    fields: &BTreeMap<&str, &ExactValue>,
) -> Result<NeedSpec, DeclarationError> {
    for &key in fields.keys() {
        if !matches!(key, "kind" | "target" | "limits" | "human") {
            return Err(DeclarationError::for_need(
                id,
                format!("Real need \"{id}\" has disallowed field \"{key}\"."),
            ));
        }
    }
    let Some(target) = fields.get("target").and_then(|v| v.as_str()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Real need \"{id}\" requires nonempty string field \"target\"."),
        ));
    };
    if target.trim().is_empty() {
        return Err(DeclarationError::for_need(
            id,
            format!("Real need \"{id}\" target cannot be blank."),
        ));
    }
    let Some(raw_limits) = fields.get("limits").and_then(|v| v.as_object()) else {
        return Err(DeclarationError::for_need(
            id,
            format!("Real need \"{id}\" requires object field \"limits\"."),
        ));
    };
    let mut per_run = None;
    let mut per_24h = None;
    for (k, v) in raw_limits {
        match k.as_str() {
            "max_calls_per_run" => per_run = parse_positive_u64(v),
            "max_calls_per_24h" => {
                let Some(val) = parse_positive_u64(v) else {
                    return Err(DeclarationError::for_need(
                        id,
                        format!("Real need \"{id}\" max_calls_per_24h must be positive."),
                    ));
                };
                per_24h = Some(val);
            }
            _ => {
                return Err(DeclarationError::for_need(
                    id,
                    format!("Real need \"{id}\" has disallowed limit field \"{k}\"."),
                ));
            }
        }
    }
    let Some(r) = per_run else {
        return Err(DeclarationError::for_need(
            id,
            format!("Real need \"{id}\" requires positive max_calls_per_run."),
        ));
    };
    let human = match fields.get("human") {
        Some(v) => {
            let Some(s) = v.as_str() else {
                return Err(DeclarationError::for_need(
                    id,
                    format!("Real need \"{id}\" field \"human\" must be a string."),
                ));
            };
            if s.trim().is_empty() {
                return Err(DeclarationError::for_need(
                    id,
                    format!("Real need \"{id}\" field \"human\" cannot be blank."),
                ));
            }
            Some(s.to_string())
        }
        None => None,
    };
    Ok(NeedSpec::Real {
        target: target.to_string(),
        limits: RealLimits::new(r, per_24h),
        human,
    })
}

fn parse_unknown_need(
    id: &str,
    unknown_kind: &str,
    fields: &BTreeMap<&str, &ExactValue>,
) -> Result<NeedSpec, DeclarationError> {
    for &key in fields.keys() {
        if FORBIDDEN_SECURITY_KEYS.contains(&key) {
            return Err(DeclarationError::for_need(
                id,
                format!("Need \"{id}\" has disallowed field \"{key}\"."),
            ));
        }
    }
    Ok(NeedSpec::Unknown {
        kind: unknown_kind.to_string(),
    })
}

/// Parse and validate `needs`, `runtime_parts`, and `proof_clauses` from raw
/// `pdd.json` text. Duplicate keys anywhere in `pdd.json` fail closed.
pub fn parse_live_local_declarations(raw_json: &str) -> LiveLocalDeclarations {
    let mut decl = LiveLocalDeclarations::default();
    let root = match parse_strict_exact_json(raw_json) {
        Ok(val) => val,
        Err(err) => {
            decl.declared = true;
            decl.errors.push(DeclarationError::general(format!(
                "Invalid pdd.json: {err}"
            )));
            return decl;
        }
    };
    let Some(root_obj) = root.as_object() else {
        return decl;
    };
    let get_field = |name: &str| -> Option<&ExactValue> {
        root_obj.iter().find(|(k, _)| k == name).map(|(_, v)| v)
    };

    let raw_needs = get_field("needs");
    let raw_parts = get_field("runtime_parts");
    let raw_clauses = get_field("proof_clauses");
    if raw_needs.is_none() && raw_parts.is_none() && raw_clauses.is_none() {
        return decl;
    }
    decl.declared = true;

    let mut invalid_needs = BTreeSet::new();
    if let Some(needs_val) = raw_needs {
        match needs_val.as_object() {
            Some(entries) => {
                for (id, entry_val) in entries {
                    match parse_need_entry(id, entry_val) {
                        Ok(spec) => {
                            decl.needs.insert(id.clone(), spec);
                        }
                        Err(err) => {
                            invalid_needs.insert(id.clone());
                            decl.errors.push(err);
                        }
                    }
                }
            }
            None => decl.errors.push(DeclarationError::general(
                "\"needs\" must be a JSON object.",
            )),
        }
    }

    let mut part_set = BTreeSet::new();
    if let Some(parts_val) = raw_parts {
        match parts_val.as_array() {
            Some(items) => {
                for item in items {
                    let Some(part) = item.as_str() else {
                        decl.errors.push(DeclarationError::general(
                            "\"runtime_parts\" entries must be nonempty strings.",
                        ));
                        continue;
                    };
                    if part.trim().is_empty() || part != part.trim() {
                        decl.errors.push(DeclarationError::general(format!(
                            "Invalid runtime_parts entry \"{part}\"."
                        )));
                        continue;
                    }
                    if !part_set.insert(part.to_string()) {
                        decl.errors.push(DeclarationError::general(format!(
                            "Duplicate runtime_parts entry \"{part}\"."
                        )));
                        continue;
                    }
                    decl.runtime_parts.push(part.to_string());
                }
            }
            None => decl.errors.push(DeclarationError::general(
                "\"runtime_parts\" must be a JSON array.",
            )),
        }
    }

    if let Some(clauses_val) = raw_clauses {
        match clauses_val.as_object() {
            Some(entries) => {
                for (clause_id, clause_val) in entries {
                    if clause_id.trim().is_empty() {
                        decl.errors.push(DeclarationError::general(
                            "proof_clauses keys must be nonempty.",
                        ));
                        continue;
                    }
                    parse_clause_entry(
                        clause_id,
                        clause_val,
                        &part_set,
                        &decl.needs,
                        &invalid_needs,
                        &mut decl.proof_clauses,
                        &mut decl.errors,
                    );
                }
            }
            None => decl.errors.push(DeclarationError::general(
                "\"proof_clauses\" must be a JSON object.",
            )),
        }
    }

    decl
}

fn parse_clause_entry(
    clause_id: &str,
    clause_val: &ExactValue,
    part_set: &BTreeSet<String>,
    valid_needs: &BTreeMap<String, NeedSpec>,
    invalid_needs: &BTreeSet<String>,
    out_clauses: &mut BTreeMap<String, ProofClause>,
    errors: &mut Vec<DeclarationError>,
) {
    let Some(entries) = clause_val.as_object() else {
        errors.push(DeclarationError::general(format!(
            "Clause \"{clause_id}\" must be a JSON object."
        )));
        return;
    };
    let mut fields: BTreeMap<&str, &ExactValue> = BTreeMap::new();
    for (k, v) in entries {
        if !matches!(k.as_str(), "parts" | "level" | "needs") {
            errors.push(DeclarationError::general(format!(
                "Clause \"{clause_id}\" has disallowed field \"{k}\"."
            )));
            return;
        }
        fields.insert(k.as_str(), v);
    }

    let Some(parts_val) = fields.get("parts").and_then(|v| v.as_array()) else {
        errors.push(DeclarationError::general(format!(
            "Clause \"{clause_id}\" requires a nonempty \"parts\" array."
        )));
        return;
    };
    if parts_val.is_empty() {
        errors.push(DeclarationError::general(format!(
            "Clause \"{clause_id}\" must name at least one runtime part."
        )));
        return;
    }
    let mut clause_parts = Vec::new();
    let mut seen_parts = BTreeSet::new();
    for item in parts_val {
        let Some(p) = item.as_str() else {
            errors.push(DeclarationError::general(format!(
                "Clause \"{clause_id}\" parts must be strings."
            )));
            return;
        };
        if !seen_parts.insert(p.to_string()) {
            errors.push(DeclarationError::general(format!(
                "Clause \"{clause_id}\" lists duplicate part \"{p}\"."
            )));
            return;
        }
        if !part_set.contains(p) {
            errors.push(DeclarationError::general(format!(
                "Clause \"{clause_id}\" references undeclared runtime part \"{p}\"."
            )));
            return;
        }
        clause_parts.push(p.to_string());
    }

    let Some(level_raw) = fields.get("level").and_then(|v| v.as_str()) else {
        errors.push(DeclarationError::general(format!(
            "Clause \"{clause_id}\" requires string field \"level\"."
        )));
        return;
    };
    let level = match level_raw {
        "Simulated" => ProofLevel::Simulated,
        "Live-local" => ProofLevel::LiveLocal,
        _ => {
            errors.push(DeclarationError::general(format!(
                "Clause \"{clause_id}\" has invalid level \"{level_raw}\" (expected \"Simulated\" or \"Live-local\")."
            )));
            return;
        }
    };

    let mut clause_needs = Vec::new();
    if let Some(needs_val) = fields.get("needs") {
        let Some(items) = needs_val.as_array() else {
            errors.push(DeclarationError::general(format!(
                "Clause \"{clause_id}\" field \"needs\" must be an array."
            )));
            return;
        };
        let mut seen_needs = BTreeSet::new();
        for item in items {
            let Some(n) = item.as_str() else {
                errors.push(DeclarationError::general(format!(
                    "Clause \"{clause_id}\" needs must be strings."
                )));
                return;
            };
            if !seen_needs.insert(n.to_string()) {
                errors.push(DeclarationError::general(format!(
                    "Clause \"{clause_id}\" lists duplicate need \"{n}\"."
                )));
                return;
            }
            if !valid_needs.contains_key(n) && !invalid_needs.contains(n) {
                errors.push(DeclarationError::general(format!(
                    "Clause \"{clause_id}\" references undeclared need \"{n}\"."
                )));
                return;
            }
            clause_needs.push(n.to_string());
        }
    }

    out_clauses.insert(
        clause_id.to_string(),
        ProofClause::new(clause_parts, level, clause_needs),
    );
}

/// Key-order-independent fingerprint of `needs`, `runtime_parts`, and `proof_clauses`
/// in `pdd.json` (for `pdd prove` merge-base trust checks and receipt staleness).
pub fn raw_live_local_fingerprint(raw_text: Option<&str>) -> Option<Result<Value, ()>> {
    let text = raw_text?;
    match parse_strict_exact_json(text) {
        Ok(exact) => {
            let obj = exact.as_object()?;
            let mut out = serde_json::Map::new();
            for key in ["needs", "runtime_parts", "proof_clauses"] {
                if let Some((_, val)) = obj.iter().find(|(k, _)| k == key) {
                    out.insert(key.to_string(), canonicalize_json(&val.to_serde()));
                }
            }
            if out.is_empty() {
                None
            } else {
                Some(Ok(Value::Object(out)))
            }
        }
        Err(_) => Some(Err(())),
    }
}

fn canonicalize_json(val: &Value) -> Value {
    match val {
        Value::Object(map) => {
            let mut sorted: BTreeMap<&String, Value> = BTreeMap::new();
            for (k, v) in map {
                sorted.insert(k, canonicalize_json(v));
            }
            let mut out = serde_json::Map::new();
            for (k, v) in sorted {
                out.insert(k.clone(), v);
            }
            Value::Object(out)
        }
        Value::Array(items) => json!(items.iter().map(canonicalize_json).collect::<Vec<_>>()),
        other => other.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_spawn_tool_test_api_real_and_unknown_declarations() {
        let raw = r#"{
            "needs": {
                "postgres": {"kind": "spawn", "image": "postgres"},
                "git": {"kind": "tool", "binary": "git"},
                "stripe": {
                    "kind": "test-api",
                    "hosts": ["api.stripe.com"],
                    "limits": {"max_calls_per_run": 10, "max_calls_per_24h": 50},
                    "human": "Create a Stripe test key."
                },
                "android-xr": {
                    "kind": "real",
                    "target": "android-xr:adb-01",
                    "limits": {"max_calls_per_run": 2, "max_calls_per_24h": 10}
                },
                "custom-hw": {"kind": "quantum-rig"}
            },
            "runtime_parts": ["app", "worker"],
            "proof_clauses": {
                "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["postgres", "git", "stripe"]}
            }
        }"#;
        let decl = parse_live_local_declarations(raw);
        assert!(decl.is_declared());
        assert!(decl.is_valid(), "{:?}", decl.errors());
        assert_eq!(decl.needs().len(), 5);
        assert!(matches!(
            decl.needs()["custom-hw"],
            NeedSpec::Unknown { .. }
        ));
        assert_eq!(
            builtin_must_match_pattern("api.stripe.com"),
            Some(r"^(sk|rk)_test_")
        );
        assert_eq!(
            builtin_must_match_pattern("api.github.com"),
            Some(r"^(ghp_|github_pat_)")
        );
    }

    #[test]
    fn rejects_forbidden_fields_bad_hosts_nonpositive_limits_and_duplicate_keys() {
        let bad_cases = [
            r#"{"needs":{"postgres":{"kind":"spawn","image":"postgres","mounts":["/tmp"]}}}"#,
            r#"{"needs":{"stripe":{"kind":"test-api","hosts":["api.stripe.com"],"limits":{"max_calls_per_run":5,"max_calls_per_24h":20},"human":"x","must_match":".*"}}}"#,
            r#"{"needs":{"stripe":{"kind":"test-api","hosts":["https://api.stripe.com"],"limits":{"max_calls_per_run":5,"max_calls_per_24h":20},"human":"x"}}}"#,
            r#"{"needs":{"stripe":{"kind":"test-api","hosts":["*.stripe.com"],"limits":{"max_calls_per_run":5,"max_calls_per_24h":20},"human":"x"}}}"#,
            r#"{"needs":{"stripe":{"kind":"test-api","hosts":["API.Stripe.com"],"limits":{"max_calls_per_run":5,"max_calls_per_24h":20},"human":"x"}}}"#,
            r#"{"needs":{"stripe":{"kind":"test-api","hosts":["api.stripe.com"],"limits":{"max_calls_per_run":0,"max_calls_per_24h":20},"human":"x"}}}"#,
            r#"{"needs":{"stripe":{"kind":"test-api","hosts":["api.stripe.com"],"limits":{"max_calls_per_run":5,"max_calls_per_24h":20},"human":"x","mounts":["/tmp"]}}}"#,
            r#"{"needs":{"xr":{"kind":"real","binary":"adb"}}}"#,
            r#"{"needs":{"xr":{"kind":"real","target":"adb-01","limits":{"max_calls_per_run":0}}}}"#,
            r#"{"needs":{"git":{"kind":"tool","binary":"git"},"git":{"kind":"tool","binary":"git"}}}"#,
        ];
        for raw in bad_cases {
            let decl = parse_live_local_declarations(raw);
            assert!(!decl.is_valid(), "expected invalid: {raw}");
        }
    }

    #[test]
    fn default_live_clause_synthesis_respects_needs_explicit_clauses_real_only_and_errors() {
        // 1. Plain repo: neither needs nor proof_clauses.
        let empty = parse_live_local_declarations("{}");
        assert!(!empty.has_automatic_needs());
        assert!(!empty.requires_default_live_proof());
        assert!(!empty
            .with_default_live_clause_if_needed()
            .has_live_clauses());

        // 2. Needs-only with automatic needs + manual real need (excludes real from default clause).
        let needs_only = parse_live_local_declarations(
            r#"{
                "runtime_parts": ["api", "worker"],
                "needs": {
                    "git": {"kind": "tool", "binary": "git"},
                    "postgres": {"kind": "spawn", "image": "postgres"},
                    "device": {"kind": "real", "target": "adb-01", "limits": {"max_calls_per_run": 1}}
                }
            }"#,
        );
        assert!(needs_only.is_valid(), "{:?}", needs_only.errors());
        assert!(!needs_only.has_live_clauses());
        assert!(needs_only.has_automatic_needs());
        assert!(needs_only.requires_default_live_proof());
        let synth = needs_only.with_default_live_clause_if_needed();
        assert!(synth.has_live_clauses());
        let clause = synth
            .proof_clauses()
            .get("live-local")
            .expect("synthesized");
        assert_eq!(clause.level(), ProofLevel::LiveLocal);
        assert_eq!(clause.parts(), &["api".to_string(), "worker".to_string()]);
        assert_eq!(clause.needs(), &["git".to_string(), "postgres".to_string()]);

        // 3. Needs-only with default runtime_parts omitted -> defaults to ["app"].
        let default_part =
            parse_live_local_declarations(r#"{"needs":{"git":{"kind":"tool","binary":"git"}}}"#);
        let default_synth = default_part.with_default_live_clause_if_needed();
        assert_eq!(default_synth.runtime_parts(), &["app".to_string()]);
        assert_eq!(
            default_synth.proof_clauses()["live-local"].parts(),
            &["app".to_string()]
        );

        // 4. Real-only needs without proof_clauses stay manual opt-in (no automatic default clause).
        let real_only = parse_live_local_declarations(
            r#"{"needs":{"device":{"kind":"real","target":"adb-01","limits":{"max_calls_per_run":1}}}}"#,
        );
        assert!(real_only.is_valid());
        assert!(!real_only.has_automatic_needs());
        assert!(!real_only.requires_default_live_proof());
        assert!(!real_only
            .with_default_live_clause_if_needed()
            .has_live_clauses());

        // 5. Explicit Simulated-only proof_clauses with needs stay Simulated (never overridden).
        let explicit_sim = parse_live_local_declarations(
            r#"{
                "runtime_parts": ["app"],
                "needs": {"git": {"kind": "tool", "binary": "git"}},
                "proof_clauses": {"unit": {"parts": ["app"], "level": "Simulated", "needs": []}}
            }"#,
        );
        assert!(explicit_sim.is_valid());
        assert!(!explicit_sim.requires_default_live_proof());
        let sim_after = explicit_sim.with_default_live_clause_if_needed();
        assert!(!sim_after.has_live_clauses());
        assert!(sim_after.proof_clauses().contains_key("unit"));
        assert!(!sim_after.proof_clauses().contains_key("live-local"));

        // 6. Invalid declarations preserve validation errors unchanged.
        let invalid = parse_live_local_declarations(
            r#"{"needs":{"pg":{"kind":"spawn","image":"postgres","mounts":["/tmp"]}}}"#,
        );
        assert!(!invalid.is_valid());
        let invalid_after = invalid.with_default_live_clause_if_needed();
        assert!(!invalid_after.is_valid());
        assert_eq!(invalid_after.errors(), invalid.errors());
    }
}

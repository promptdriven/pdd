// Prompt: prompts/cli/blind-audit.prompt.md

//! Mechanically isolated blind-consumer oracle (`pdd audit --blind`):
//! allowlist/denylist isolation, deterministic surface manifest hashing,
//! black-box discovery scanning, executable reproducer gating, and
//! anti-tamper receipt verification for `pdd prove`.

pub mod probes;
pub mod sandbox;

use pdd_infra::glob_regex::sha256_hex;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

pub const BLIND_SURFACE_MANIFEST_SCHEMA: &str = "pdd.blind-surface-manifest.v1";
pub const BLIND_AUDIT_REPORT_SCHEMA: &str = "pdd.blind-audit.v1";
pub const DEFAULT_COLD_START_SLA_MS: u64 = 5_000;
pub const MIN_COLD_START_SLA_MS: u64 = 1;
pub const MAX_COLD_START_SLA_MS: u64 = 300_000;
pub const BLIND_AUDIT_CACHE_REL_PATH: &str = ".pdd/cache/blind-audit.json";

const SECRET_EXACT_NAMES: &[&str] = &["credentials.json", "auth.json"];
const SECRET_EXTS: &[&str] = &[".pem", ".key", ".p12"];

const PRIVATE_TEST_DIRS: &[&str] = &["tests", "test", "__tests__", "spec", "fixtures"];
const INTERNAL_CODE_DIRS: &[&str] = &[
    "src",
    "crates",
    "lib",
    "app",
    "pkg",
    "internal",
    "bin",
    "scripts",
    "runtime-jit",
    "python",
    "skills",
];
const BUILD_ARTIFACT_DIRS: &[&str] = &[
    "node_modules",
    "target",
    ".venv",
    "venv",
    "vendor",
    "dist",
    "build",
    ".worktrees",
    "__pycache__",
    ".next",
];
const CODE_EXTENSIONS: &[&str] = &[
    ".rs", ".py", ".js", ".mjs", ".cjs", ".ts", ".tsx", ".jsx", ".go", ".java", ".kt", ".kts",
    ".cs", ".c", ".cc", ".cpp", ".h", ".hpp", ".rb", ".php", ".sh", ".ps1", ".bat", ".exe", ".dll",
    ".so", ".dylib", ".wasm", ".sqlite", ".db",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindSurfaceEntry {
    pub path: String,
    #[serde(default)]
    pub is_symlink: bool,
    #[serde(default)]
    pub size_bytes: u64,
    #[serde(default)]
    pub sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindSurfaceFile {
    pub path: String,
    pub sha256: String,
    pub size_bytes: u64,
    pub surface: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExcludedCounts {
    pub internal_code: usize,
    pub private_tests: usize,
    pub prompts: usize,
    pub user_stories: usize,
    pub git_metadata: usize,
    pub internal_state: usize,
    pub build_artifact: usize,
    pub secrets: usize,
    pub symlinks: usize,
    pub unsafe_paths: usize,
    pub non_public: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindSurfaceManifest {
    pub schema_version: String,
    pub sha256: String,
    pub file_count: usize,
    pub total_bytes: u64,
    pub files: Vec<BlindSurfaceFile>,
    pub excluded_counts: ExcludedCounts,
    pub excluded_symlinks: Vec<String>,
    pub isolated_ok: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExcludedPathEntry {
    pub path: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindSurfaceSelection {
    pub manifest: BlindSurfaceManifest,
    pub included_paths: Vec<String>,
    pub excluded_paths: Vec<ExcludedPathEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublicDocInput {
    pub path: String,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlackboxProbeInput {
    pub surface: String,
    pub target: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub status_code: Option<u16>,
    pub elapsed_ms: u64,
    pub body: String,
    #[serde(default)]
    pub headers_text: String,
    #[serde(default)]
    pub ok: Option<bool>,
}

#[derive(Debug, Clone, Default)]
pub struct ScanBlackboxRequest {
    pub public_docs: Vec<PublicDocInput>,
    pub probes: Vec<BlackboxProbeInput>,
    pub canaries: Vec<String>,
    pub cold_start_sla_ms: Option<u64>,
    pub cli_help_text: Option<String>,
    pub cli_bin_name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindAuditEvidence {
    pub source: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindAuditRepro {
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub script_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exit_code: Option<i32>,
}

impl BlindAuditRepro {
    pub fn not_required() -> Self {
        Self {
            status: "not-required".to_string(),
            command: None,
            script_path: None,
            exit_code: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindAuditFinding {
    pub id: String,
    pub severity: String,
    pub category: String,
    pub title: String,
    pub summary: String,
    pub evidence: Vec<BlindAuditEvidence>,
    pub repro: BlindAuditRepro,
    pub recommendation: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindAuditSummary {
    pub outcome: String,
    pub exit_code: i32,
    pub critical: usize,
    pub high: usize,
    pub medium: usize,
    pub low: usize,
    pub info: usize,
    pub total_findings: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScanBlackboxResponse {
    pub findings: Vec<BlindAuditFinding>,
    pub summary: BlindAuditSummary,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReproResultInput {
    pub finding_id: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub script_path: Option<String>,
    pub exit_code: i32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReproGateResponse {
    pub findings: Vec<BlindAuditFinding>,
    pub admitted: usize,
    pub rejected_unreproduced: usize,
    pub summary: BlindAuditSummary,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiscoveredProbeMeta {
    pub surface: String,
    pub target: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub status_code: Option<u16>,
    pub elapsed_ms: u64,
    pub ok: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiscoveredSurfaces {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub endpoint: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mcp_url: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cli_bin: Option<String>,
    pub cold_start_sla_ms: u64,
    pub probes: Vec<DiscoveredProbeMeta>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindAuditOracleInfo {
    pub mode: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub provider: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effort: Option<String>,
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub warning: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindAuditReproGate {
    pub required: bool,
    pub admitted: usize,
    pub rejected_unreproduced: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindAuditReport {
    pub schema_version: String,
    pub mode: String,
    pub dry_run: bool,
    #[serde(default)]
    pub include_stories: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub head_sha: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base_ref: Option<String>,
    pub blind_surface_manifest: BlindSurfaceManifest,
    pub discovered_surfaces: DiscoveredSurfaces,
    pub oracle: BlindAuditOracleInfo,
    pub repro_gate: BlindAuditReproGate,
    pub summary: BlindAuditSummary,
    pub findings: Vec<BlindAuditFinding>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub export_path: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReceiptVerification {
    pub valid: bool,
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub manifest_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

fn has_windows_drive_prefix(path: &str) -> bool {
    let bytes = path.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':'
}

/// Validates a canonical relative path inside the repository (no leading `/`, `\`,
/// control chars, drive prefixes, empty segments, `.` or `..`).
pub fn is_safe_blind_rel_path(path: &str) -> bool {
    if path.is_empty()
        || path.starts_with('/')
        || path.contains('\\')
        || path
            .chars()
            .any(|c| (c as u32) <= 0x1f || (c as u32) == 0x7f)
        || has_windows_drive_prefix(path)
    {
        return false;
    }
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return false;
        }
    }
    true
}

fn is_secret_path(segments: &[&str]) -> bool {
    for seg in segments {
        let low = seg.to_ascii_lowercase();
        if low == ".env" || low.starts_with(".env.") || low.starts_with(".env_") {
            return true;
        }
    }
    if let Some(base) = segments.last() {
        let low = base.to_ascii_lowercase();
        if SECRET_EXACT_NAMES.contains(&low.as_str())
            || low.starts_with("id_rsa")
            || SECRET_EXTS.iter().any(|ext| low.ends_with(ext))
        {
            return true;
        }
    }
    false
}

fn has_code_extension(basename: &str) -> bool {
    let low = basename.to_ascii_lowercase();
    CODE_EXTENSIONS.iter().any(|ext| low.ends_with(ext))
}

fn classify_public_surface(
    path: &str,
    segments: &[&str],
    include_stories: bool,
) -> Option<&'static str> {
    let low = path.to_ascii_lowercase();
    let base_low = segments
        .last()
        .map(|s| s.to_ascii_lowercase())
        .unwrap_or_default();
    if segments.len() == 1 {
        if base_low == "readme.md" {
            return Some("readme");
        }
        if base_low == "prd.md" {
            return Some("prd");
        }
        if matches!(
            base_low.as_str(),
            "openapi.json" | "openapi.yaml" | "openapi.yml"
        ) {
            return Some("openapi");
        }
        return None;
    }
    if low == "docs/prd.md" {
        return Some("prd");
    }
    if low == "product/map.md" {
        return Some("product-map");
    }
    let first = segments[0];
    if first == "contracts" {
        if base_low.ends_with(".md") {
            return Some("contract");
        }
        if matches!(
            base_low.as_str(),
            "openapi.json" | "openapi.yaml" | "openapi.yml"
        ) {
            return Some("openapi");
        }
        return None;
    }
    if first == "docs" {
        if base_low.ends_with(".md") {
            return Some("docs");
        }
        if matches!(
            base_low.as_str(),
            "openapi.json" | "openapi.yaml" | "openapi.yml"
        ) {
            return Some("openapi");
        }
        return None;
    }
    if first == "landing" {
        if base_low.ends_with(".md") || base_low.ends_with(".html") {
            return Some("landing");
        }
        return None;
    }
    if include_stories && first == "user_stories" && base_low.ends_with(".md") {
        return Some("story");
    }
    None
}

/// Pure classifier implementing `select_blind_surface` from `prompts/cli/blind-audit.prompt.md`.
pub fn select_blind_surface(
    entries: &[BlindSurfaceEntry],
    include_stories: bool,
) -> BlindSurfaceSelection {
    let mut admitted_by_path: BTreeMap<String, BlindSurfaceFile> = BTreeMap::new();
    let mut excluded_paths: Vec<ExcludedPathEntry> = Vec::new();
    let mut excluded_symlinks: BTreeSet<String> = BTreeSet::new();
    let mut counts = ExcludedCounts::default();

    for entry in entries {
        if !is_safe_blind_rel_path(&entry.path) {
            counts.unsafe_paths += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "unsafe-path".to_string(),
            });
            continue;
        }
        if entry.is_symlink {
            counts.symlinks += 1;
            excluded_symlinks.insert(entry.path.clone());
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "symlink".to_string(),
            });
            continue;
        }

        let segments: Vec<&str> = entry.path.split('/').collect();
        let first = segments[0];
        let dir_segments = &segments[..segments.len().saturating_sub(1)];
        let base = *segments.last().unwrap_or(&"");

        if segments.iter().any(|s| s.eq_ignore_ascii_case(".git")) {
            counts.git_metadata += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "git-metadata".to_string(),
            });
            continue;
        }
        if segments.iter().any(|s| s.eq_ignore_ascii_case(".pdd")) {
            counts.internal_state += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "internal-state".to_string(),
            });
            continue;
        }
        if is_secret_path(&segments) {
            counts.secrets += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "secret".to_string(),
            });
            continue;
        }
        if first.eq_ignore_ascii_case("prompts")
            || dir_segments
                .iter()
                .any(|s| s.eq_ignore_ascii_case("prompts"))
        {
            counts.prompts += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "prompts".to_string(),
            });
            continue;
        }
        if first == "user_stories" && !include_stories {
            counts.user_stories += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "user-stories".to_string(),
            });
            continue;
        }
        if PRIVATE_TEST_DIRS.contains(&first) {
            counts.private_tests += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "private-tests".to_string(),
            });
            continue;
        }
        if INTERNAL_CODE_DIRS.contains(&first)
            || dir_segments.iter().any(|s| s.eq_ignore_ascii_case("src"))
        {
            counts.internal_code += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "internal-code".to_string(),
            });
            continue;
        }
        if BUILD_ARTIFACT_DIRS.contains(&first)
            || dir_segments.iter().any(|seg| {
                BUILD_ARTIFACT_DIRS
                    .iter()
                    .any(|b| seg.eq_ignore_ascii_case(b))
            })
        {
            counts.build_artifact += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "build-artifact".to_string(),
            });
            continue;
        }
        if has_code_extension(base) {
            counts.internal_code += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "internal-code".to_string(),
            });
            continue;
        }

        if let Some(surface) = classify_public_surface(&entry.path, &segments, include_stories) {
            admitted_by_path
                .entry(entry.path.clone())
                .or_insert_with(|| BlindSurfaceFile {
                    path: entry.path.clone(),
                    sha256: entry.sha256.clone(),
                    size_bytes: entry.size_bytes,
                    surface: surface.to_string(),
                });
        } else {
            counts.non_public += 1;
            excluded_paths.push(ExcludedPathEntry {
                path: entry.path.clone(),
                reason: "non-public".to_string(),
            });
        }
    }

    let files: Vec<BlindSurfaceFile> = admitted_by_path.into_values().collect();
    let included_paths: Vec<String> = files.iter().map(|f| f.path.clone()).collect();
    let total_bytes: u64 = files.iter().map(|f| f.size_bytes).sum();
    let mut canonical = String::new();
    for f in &files {
        canonical.push_str(&f.path);
        canonical.push('\t');
        canonical.push_str(&f.sha256);
        canonical.push('\t');
        canonical.push_str(&f.size_bytes.to_string());
        canonical.push('\n');
    }
    let manifest_sha = sha256_hex(canonical.as_bytes());
    excluded_paths.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.reason.cmp(&b.reason)));

    BlindSurfaceSelection {
        manifest: BlindSurfaceManifest {
            schema_version: BLIND_SURFACE_MANIFEST_SCHEMA.to_string(),
            sha256: manifest_sha,
            file_count: files.len(),
            total_bytes,
            files,
            excluded_counts: counts,
            excluded_symlinks: excluded_symlinks.into_iter().collect(),
            isolated_ok: true,
        },
        included_paths,
        excluded_paths,
    }
}

pub fn redact_canary(canary: &str) -> String {
    let digest = sha256_hex(canary.as_bytes());
    format!("sha256:{}", &digest[..12])
}

fn severity_rank(sev: &str) -> u8 {
    match sev {
        "critical" => 0,
        "high" => 1,
        "medium" => 2,
        "low" => 3,
        "info" => 4,
        _ => 5,
    }
}

pub fn summarize_findings(findings: &[BlindAuditFinding]) -> BlindAuditSummary {
    let mut critical = 0usize;
    let mut high = 0usize;
    let mut medium = 0usize;
    let mut low = 0usize;
    let mut info = 0usize;
    for f in findings {
        if matches!(
            f.repro.status.as_str(),
            "rejected-no-repro" | "rejected-did-not-fail"
        ) {
            continue;
        }
        match f.severity.as_str() {
            "critical" => critical += 1,
            "high" => high += 1,
            "medium" => medium += 1,
            "low" => low += 1,
            "info" => info += 1,
            _ => info += 1,
        }
    }
    let total_findings = critical + high + medium + low + info;
    let (outcome, exit_code) = if critical + high > 0 {
        ("Failed".to_string(), 1)
    } else {
        ("Proved".to_string(), 0)
    };
    BlindAuditSummary {
        outcome,
        exit_code,
        critical,
        high,
        medium,
        low,
        info,
        total_findings,
    }
}

pub fn sort_and_number_findings(findings: &mut [BlindAuditFinding]) {
    findings.sort_by(|a, b| {
        severity_rank(&a.severity)
            .cmp(&severity_rank(&b.severity))
            .then_with(|| a.category.cmp(&b.category))
            .then_with(|| {
                let sa = a.evidence.first().map(|e| e.source.as_str()).unwrap_or("");
                let sb = b.evidence.first().map(|e| e.source.as_str()).unwrap_or("");
                sa.cmp(sb)
            })
            .then_with(|| a.title.cmp(&b.title))
    });
    for (idx, f) in findings.iter_mut().enumerate() {
        f.id = format!("BA-{:03}", idx + 1);
    }
}

fn template_token_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\{\{[A-Za-z0-9_.\- ]+\}\}|\$\{[A-Za-z0-9_.\-]+\}|<TODO>|TODO_PLACEHOLDER")
            .expect("template regex")
    })
}

fn fixture_leak_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)lorem ipsum|demo-fixture|hardcoded-preview|mock-secret|example-demo-token")
            .expect("fixture regex")
    })
}

fn backtick_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"`([^`\n]+)`").expect("backtick regex"))
}

fn help_contains_subcommand(help_text: &str, subcmd: &str) -> bool {
    let escaped = regex::escape(subcmd);
    Regex::new(&format!(
        r"(?i)(?:^|[^A-Za-z0-9_\-]){escaped}(?:$|[^A-Za-z0-9_\-])"
    ))
    .map(|re| re.is_match(help_text))
    .unwrap_or(false)
}

/// Pure deterministic black-box scanner implementing `scan_blackbox_surface`.
pub fn scan_blackbox_surface(req: &ScanBlackboxRequest) -> Result<ScanBlackboxResponse, String> {
    let sla_ms = req.cold_start_sla_ms.unwrap_or(DEFAULT_COLD_START_SLA_MS);
    if !(MIN_COLD_START_SLA_MS..=MAX_COLD_START_SLA_MS).contains(&sla_ms) {
        return Err(format!(
            "cold_start_sla_ms must be between {MIN_COLD_START_SLA_MS} and {MAX_COLD_START_SLA_MS} (got {sla_ms})."
        ));
    }

    let mut findings: Vec<BlindAuditFinding> = Vec::new();
    let mut canary_seen: BTreeSet<(String, String)> = BTreeSet::new();

    // 1. Canary leakage scanner (NEVER echoes raw canary string).
    for raw_canary in &req.canaries {
        if raw_canary.is_empty() {
            continue;
        }
        let redacted = redact_canary(raw_canary);
        for probe in &req.probes {
            if probe.body.contains(raw_canary) || probe.headers_text.contains(raw_canary) {
                let key = (probe.target.clone(), redacted.clone());
                if canary_seen.insert(key) {
                    findings.push(BlindAuditFinding {
                        id: String::new(),
                        severity: "critical".to_string(),
                        category: "canary-leak".to_string(),
                        title: format!("Confidential canary leaked in {}", probe.target),
                        summary: format!(
                            "Confidential canary {redacted} was echoed in live {} probe output for {}.",
                            probe.surface, probe.target
                        ),
                        evidence: vec![BlindAuditEvidence {
                            source: probe.target.clone(),
                            line: None,
                            excerpt: format!("Matched confidential canary {redacted}"),
                        }],
                        repro: BlindAuditRepro::not_required(),
                        recommendation:
                            "Remove confidential secrets and environment values from public responses and headers."
                                .to_string(),
                    });
                }
            }
        }
        if let Some(help) = req.cli_help_text.as_deref() {
            if help.contains(raw_canary) {
                let src = req
                    .cli_bin_name
                    .as_deref()
                    .map(|b| format!("{b} --help"))
                    .unwrap_or_else(|| "cli --help".to_string());
                let key = (src.clone(), redacted.clone());
                if canary_seen.insert(key) {
                    findings.push(BlindAuditFinding {
                        id: String::new(),
                        severity: "critical".to_string(),
                        category: "canary-leak".to_string(),
                        title: format!("Confidential canary leaked in {src}"),
                        summary: format!("Confidential canary {redacted} appeared in CLI help output."),
                        evidence: vec![BlindAuditEvidence {
                            source: src,
                            line: None,
                            excerpt: format!("Matched confidential canary {redacted}"),
                        }],
                        repro: BlindAuditRepro::not_required(),
                        recommendation: "Scrub environment secrets before printing CLI help output."
                            .to_string(),
                    });
                }
            }
        }
        for doc in &req.public_docs {
            if doc.text.contains(raw_canary) {
                let key = (doc.path.clone(), redacted.clone());
                if canary_seen.insert(key) {
                    findings.push(BlindAuditFinding {
                        id: String::new(),
                        severity: "critical".to_string(),
                        category: "canary-leak".to_string(),
                        title: format!("Confidential canary leaked in {}", doc.path),
                        summary: format!(
                            "Confidential canary {redacted} appeared in public deliverable {}.",
                            doc.path
                        ),
                        evidence: vec![BlindAuditEvidence {
                            source: doc.path.clone(),
                            line: None,
                            excerpt: format!("Matched confidential canary {redacted}"),
                        }],
                        repro: BlindAuditRepro::not_required(),
                        recommendation: "Remove confidential tokens from public documentation."
                            .to_string(),
                    });
                }
            }
        }
    }

    // 2-5. Live probe checks (cold-start SLA, failing/missing surfaces, template leaks, fixture leaks).
    for probe in &req.probes {
        if probe.elapsed_ms > sla_ms {
            findings.push(BlindAuditFinding {
                id: String::new(),
                severity: "high".to_string(),
                category: "cold-start-sla".to_string(),
                title: format!("{} exceeded cold-start SLA", probe.target),
                summary: format!(
                    "{} responded in {} ms, exceeding the {} ms cold-start SLA.",
                    probe.target, probe.elapsed_ms, sla_ms
                ),
                evidence: vec![BlindAuditEvidence {
                    source: probe.target.clone(),
                    line: None,
                    excerpt: format!("elapsed_ms={} > cold_start_sla_ms={sla_ms}", probe.elapsed_ms),
                }],
                repro: BlindAuditRepro::not_required(),
                recommendation:
                    "Reduce cold-start schema/discovery initialization latency below the configured SLA."
                        .to_string(),
            });
        }

        let status_fail = probe.status_code.is_some_and(|c| c >= 400);
        let explicit_fail = probe.ok == Some(false);
        if status_fail || explicit_fail {
            let is_missing = probe.status_code == Some(404) || probe.status_code.is_none();
            let category = if is_missing {
                "surface-missing"
            } else {
                "protocol-conformance"
            };
            let detail = match probe.status_code {
                Some(code) => format!("HTTP/status {code}"),
                None => "unreachable or failed probe".to_string(),
            };
            findings.push(BlindAuditFinding {
                id: String::new(),
                severity: "high".to_string(),
                category: category.to_string(),
                title: format!("{} failed live black-box probe ({detail})", probe.target),
                summary: format!(
                    "Declared {} surface {} failed black-box probe ({detail}).",
                    probe.surface, probe.target
                ),
                evidence: vec![BlindAuditEvidence {
                    source: probe.target.clone(),
                    line: None,
                    excerpt: detail,
                }],
                repro: BlindAuditRepro::not_required(),
                recommendation:
                    "Implement and wire the advertised surface so live black-box consumers receive a valid response."
                        .to_string(),
            });
        }

        if let Some(m) = template_token_re().find(&probe.body) {
            let tok = m.as_str().to_string();
            findings.push(BlindAuditFinding {
                id: String::new(),
                severity: "high".to_string(),
                category: "template-leak".to_string(),
                title: format!("Unresolved template token in {}", probe.target),
                summary: format!(
                    "Live response from {} contains unresolved template literal `{tok}`.",
                    probe.target
                ),
                evidence: vec![BlindAuditEvidence {
                    source: probe.target.clone(),
                    line: None,
                    excerpt: tok,
                }],
                repro: BlindAuditRepro::not_required(),
                recommendation:
                    "Render or reject unresolved template placeholders before returning output."
                        .to_string(),
            });
        }

        if let Some(m) = fixture_leak_re().find(&probe.body) {
            let sig = m.as_str().to_string();
            findings.push(BlindAuditFinding {
                id: String::new(),
                severity: "medium".to_string(),
                category: "fixture-leak".to_string(),
                title: format!("Hardcoded demo fixture signature in {}", probe.target),
                summary: format!(
                    "Live response from {} contains hardcoded demo/preview fixture marker `{sig}`.",
                    probe.target
                ),
                evidence: vec![BlindAuditEvidence {
                    source: probe.target.clone(),
                    line: None,
                    excerpt: sig,
                }],
                repro: BlindAuditRepro::not_required(),
                recommendation: "Replace hardcoded preview fixtures with real runtime data."
                    .to_string(),
            });
        }
    }

    if let Some(help) = req.cli_help_text.as_deref() {
        let cli_src = req
            .cli_bin_name
            .as_deref()
            .map(|b| format!("{b} --help"))
            .unwrap_or_else(|| "cli --help".to_string());
        if let Some(m) = template_token_re().find(help) {
            let tok = m.as_str().to_string();
            findings.push(BlindAuditFinding {
                id: String::new(),
                severity: "high".to_string(),
                category: "template-leak".to_string(),
                title: format!("Unresolved template token in {cli_src}"),
                summary: format!("CLI help output contains unresolved template literal `{tok}`."),
                evidence: vec![BlindAuditEvidence {
                    source: cli_src,
                    line: None,
                    excerpt: tok,
                }],
                repro: BlindAuditRepro::not_required(),
                recommendation: "Substitute or remove template placeholders in CLI help output."
                    .to_string(),
            });
        }
    }

    // 6. Doc-to-CLI parity check.
    if let (Some(help), Some(bin_name)) = (
        req.cli_help_text
            .as_deref()
            .filter(|s| !s.trim().is_empty()),
        req.cli_bin_name.as_deref().filter(|s| !s.trim().is_empty()),
    ) {
        let mut reported_subcmds: BTreeSet<String> = BTreeSet::new();
        for doc in &req.public_docs {
            for (line_idx, line) in doc.text.lines().enumerate() {
                for cap in backtick_re().captures_iter(line) {
                    let snippet = cap[1].trim();
                    let parts: Vec<&str> = snippet.split_whitespace().collect();
                    if parts.len() >= 2 && parts[0] == bin_name {
                        let subcmd = parts[1];
                        let valid_subcmd = !subcmd.starts_with('-')
                            && !subcmd.starts_with('<')
                            && !subcmd.starts_with('[')
                            && subcmd
                                .chars()
                                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-');
                        if valid_subcmd
                            && !help_contains_subcommand(help, subcmd)
                            && reported_subcmds.insert(subcmd.to_string())
                        {
                            findings.push(BlindAuditFinding {
                                id: String::new(),
                                severity: "high".to_string(),
                                category: "doc-cli-parity".to_string(),
                                title: format!(
                                    "Documented command `{bin_name} {subcmd}` missing from --help"
                                ),
                                summary: format!(
                                    "{} advertises `{bin_name} {subcmd}`, but `{subcmd}` was not found in live `{bin_name} --help` output.",
                                    doc.path
                                ),
                                evidence: vec![BlindAuditEvidence {
                                    source: doc.path.clone(),
                                    line: Some(line_idx + 1),
                                    excerpt: format!("`{snippet}`"),
                                }],
                                repro: BlindAuditRepro::not_required(),
                                recommendation: format!(
                                    "Implement `{bin_name} {subcmd}` in the shipped CLI or remove the dead command from {}.",
                                    doc.path
                                ),
                            });
                        }
                    }
                }
            }
        }
    }

    sort_and_number_findings(&mut findings);
    let summary = summarize_findings(&findings);
    Ok(ScanBlackboxResponse { findings, summary })
}

/// Evaluates the optional `--require-repro` admission gate (`evaluate_repro_gate`).
pub fn evaluate_repro_gate(
    findings: &[BlindAuditFinding],
    require_repro: bool,
    repro_results: &[ReproResultInput],
) -> ReproGateResponse {
    let mut by_id: BTreeMap<&str, &ReproResultInput> = BTreeMap::new();
    for rr in repro_results {
        by_id.insert(rr.finding_id.as_str(), rr);
    }

    let mut out = Vec::with_capacity(findings.len());
    let mut admitted = 0usize;
    let mut rejected_unreproduced = 0usize;

    for orig in findings {
        let mut f = orig.clone();
        if !require_repro {
            f.repro = BlindAuditRepro::not_required();
            admitted += 1;
        } else if matches!(f.severity.as_str(), "critical" | "high") {
            match by_id.get(f.id.as_str()) {
                Some(rr) if rr.exit_code != 0 => {
                    f.repro = BlindAuditRepro {
                        status: "verified-fails-head".to_string(),
                        command: rr.command.clone(),
                        script_path: rr.script_path.clone(),
                        exit_code: Some(rr.exit_code),
                    };
                    admitted += 1;
                }
                Some(rr) => {
                    f.repro = BlindAuditRepro {
                        status: "rejected-did-not-fail".to_string(),
                        command: rr.command.clone(),
                        script_path: rr.script_path.clone(),
                        exit_code: Some(0),
                    };
                    rejected_unreproduced += 1;
                }
                None => {
                    f.repro = BlindAuditRepro {
                        status: "rejected-no-repro".to_string(),
                        command: None,
                        script_path: None,
                        exit_code: None,
                    };
                    rejected_unreproduced += 1;
                }
            }
        } else {
            f.repro = BlindAuditRepro::not_required();
            admitted += 1;
        }
        out.push(f);
    }

    let summary = summarize_findings(&out);
    ReproGateResponse {
        findings: out,
        admitted,
        rejected_unreproduced,
        summary,
    }
}

fn is_lower_hex_64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Validates a cached `.pdd/cache/blind-audit.json` receipt against live `HEAD` and manifest SHA-256.
pub fn verify_blind_audit_receipt(
    receipt: Option<&Value>,
    current_head_sha: &str,
    current_manifest_sha256: &str,
) -> ReceiptVerification {
    let Some(obj) = receipt.and_then(Value::as_object) else {
        return ReceiptVerification {
            valid: false,
            status: "Invalid".to_string(),
            manifest_sha256: None,
            reason: Some("invalid-schema".to_string()),
        };
    };
    if obj.get("schema_version").and_then(Value::as_str) != Some(BLIND_AUDIT_REPORT_SCHEMA) {
        return ReceiptVerification {
            valid: false,
            status: "Invalid".to_string(),
            manifest_sha256: None,
            reason: Some("invalid-schema".to_string()),
        };
    }
    if obj.get("dry_run").and_then(Value::as_bool) == Some(true) {
        return ReceiptVerification {
            valid: false,
            status: "DryRun".to_string(),
            manifest_sha256: None,
            reason: Some("dry-run-cannot-prove".to_string()),
        };
    }
    let Some(manifest) = obj.get("blind_surface_manifest").and_then(Value::as_object) else {
        return ReceiptVerification {
            valid: false,
            status: "Invalid".to_string(),
            manifest_sha256: None,
            reason: Some("isolation-unverified".to_string()),
        };
    };
    let isolated_ok = manifest
        .get("isolated_ok")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let manifest_sha = manifest.get("sha256").and_then(Value::as_str).unwrap_or("");
    if !isolated_ok || !is_lower_hex_64(manifest_sha) {
        return ReceiptVerification {
            valid: false,
            status: "Invalid".to_string(),
            manifest_sha256: None,
            reason: Some("isolation-unverified".to_string()),
        };
    }
    let head_sha = obj.get("head_sha").and_then(Value::as_str).unwrap_or("");
    if head_sha.is_empty() || head_sha != current_head_sha {
        return ReceiptVerification {
            valid: false,
            status: "Stale".to_string(),
            manifest_sha256: Some(manifest_sha.to_string()),
            reason: Some("head-sha-mismatch".to_string()),
        };
    }
    if manifest_sha != current_manifest_sha256 {
        return ReceiptVerification {
            valid: false,
            status: "Stale".to_string(),
            manifest_sha256: Some(manifest_sha.to_string()),
            reason: Some("manifest-sha-mismatch".to_string()),
        };
    }
    let summary = obj.get("summary").and_then(Value::as_object);
    let outcome = summary
        .and_then(|s| s.get("outcome"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let critical = summary
        .and_then(|s| s.get("critical"))
        .and_then(Value::as_u64)
        .unwrap_or(1);
    let high = summary
        .and_then(|s| s.get("high"))
        .and_then(Value::as_u64)
        .unwrap_or(1);
    if outcome != "Proved" || critical > 0 || high > 0 {
        return ReceiptVerification {
            valid: false,
            status: "Failed".to_string(),
            manifest_sha256: Some(manifest_sha.to_string()),
            reason: Some("blocking-findings".to_string()),
        };
    }
    ReceiptVerification {
        valid: true,
        status: "Proved".to_string(),
        manifest_sha256: Some(manifest_sha.to_string()),
        reason: None,
    }
}

/// Formats a concise human-readable report for terminal output.
pub fn format_human_report(report: &BlindAuditReport) -> String {
    let m = &report.blind_surface_manifest;
    let s = &report.summary;
    let mut out = String::new();
    let mode_tag = if report.dry_run {
        "blind-consumer (dry-run)"
    } else {
        "blind-consumer"
    };
    out.push_str(&format!(
        "Blind-consumer audit [{mode_tag}]: {} (exit {})\n",
        s.outcome, s.exit_code
    ));
    out.push_str(&format!(
        "Surface manifest: sha256:{} ({} public files, {} bytes, isolated={})\n",
        m.sha256, m.file_count, m.total_bytes, m.isolated_ok
    ));
    let ex = &m.excluded_counts;
    out.push_str(&format!(
        "Mechanically excluded: code={}, tests={}, prompts={}, stories={}, git={}, state={}, secrets={}, symlinks={}, other={}\n",
        ex.internal_code,
        ex.private_tests,
        ex.prompts,
        ex.user_stories,
        ex.git_metadata,
        ex.internal_state,
        ex.secrets,
        ex.symlinks,
        ex.build_artifact + ex.unsafe_paths + ex.non_public
    ));
    if let Some(ref exp) = report.export_path {
        out.push_str(&format!("Exported bundle: {exp}\n"));
    }
    out.push_str(&format!(
        "Oracle: {} (status={}{})\n",
        report.oracle.mode,
        report.oracle.status,
        report
            .oracle
            .provider
            .as_deref()
            .map(|p| format!(", provider={p}"))
            .unwrap_or_default()
    ));
    out.push_str(&format!(
        "Findings: {} total ({}C/{}H/{}M/{}L/{}I)\n",
        s.total_findings, s.critical, s.high, s.medium, s.low, s.info
    ));
    for f in &report.findings {
        let cite = f
            .evidence
            .first()
            .map(|e| match e.line {
                Some(ln) => format!("{}:{ln}", e.source),
                None => e.source.clone(),
            })
            .unwrap_or_else(|| "blind-surface".to_string());
        let repro_tag = if f.repro.status == "not-required" {
            String::new()
        } else {
            format!(" [repro: {}]", f.repro.status)
        };
        out.push_str(&format!(
            "  {} [{}] ({}) {} — {}{repro_tag}\n",
            f.id,
            f.severity.to_ascii_uppercase(),
            f.category,
            f.title,
            cite
        ));
    }
    out
}

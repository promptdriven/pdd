// Prompt: prompts/cli/ai-lint.prompt.md

use crate::rules::scope::{is_contract_doc_path, is_custom_rule_test_file};
use crate::story::is_lintable_story_path;
use pdd_core::graph::product::ArchBoundary;
use pdd_core::prompt_meta::scan_markdown_lines_and_fences;
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::test_paths::is_test_scenario_json_path;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::OnceLock;

pub const AI_LINT_MODES: &[&str] = &["adaptive", "single", "single-verify"];
pub const REVIEW_CHECKLISTS: &[&str] = &["contracts", "coverage", "security"];
pub const MAX_AI_LINT_FINDINGS: usize = 7;

pub const CHECKLIST_CONTRACTS_MD: &str = r####"# Contracts review checklist (`contracts`)

Check target prompts, shared contracts, boundaries, and `kind: native-only` adapters for internal soundness and cross-file contract parity. Inspect linked files (from the inline linked-file excerpts below, or on disk when read-only tools are available) before reporting any cross-file conflict; never guess.

## What to flag

1. **Internal contradictions & schema drift:** Prose, tables, diagrams, or examples disagree on defaults, limits, status codes, field names, types, units, required flags, or rollback vs. durable side effects.
2. **Underspecified I/O or missing outcomes:** Operations accept or return untyped `object`/`any`, omit units/rounding/error codes, or leave external port errors, null/empty/oversized inputs, or authorization refusals undefined.
3. **Cross-file interface & boundary mismatch:** Caller and callee, prompt and shared contract, `native-only` adapter and checkable prompt, or two sides of a `## Boundaries` crossing disagree on route, `<port>.<op>` signature, direction (dialer vs. listener, e.g. NAT or adb reverse), payload shape, error code, or duplicate policy ownership.
4. **Unbacked world key or leaked code:** Prompts save a state key without a clear writer, paste imperative implementation code, or keep change history inside contracts.
5. **Service kind collision or stale prose ownership:** One service/port name is used for two incompatible kinds of service, or the prompt text names an owned file that does not exist on disk.

## Reporting rules

- Use `"checklist": "contracts"`. Quote exact verbatim text (`file`, `line`, `quote`).
- When reporting a conflict between two files, include verified `cross_file`, `cross_file_line`, and `cross_file_quote`.
- Report only concrete, high-impact defects that cause wrong behavior or broken builds. Ignore style taste.
- Return an empty `findings` array when contracts are sound."####;

pub const CHECKLIST_COVERAGE_MD: &str = r####"# Coverage review checklist (`coverage`)

Check alignment across requirements/product docs, Stories, prompts, and scenarios or native tests. Inspect paired Stories, `tests/*.json`, product docs, and owned code files (including inline Rust `#[cfg(test)]` or doctests) from the inline linked-file excerpts below (or on disk when read-only tools are available) before reporting a gap.

## What to flag

1. **Story or test contradicting prompt:** A Story acceptance criterion or scenario check expects a different status, field, error code, or state transition than the owning prompt or contract specifies.
2. **Untested required rules & negative paths:** A prompt rule, guard, role restriction, disabled toggle, rate/budget limit, or error path has no deterministic scenario or test verifying refusal and zero downstream side effects (`calls = 0`, unchanged world).
3. **Missing secondary UI or round-trip checks:** Scenarios stop after opening a screen or saving a setting without checking declared UI states/controls, error banners, Cancel/Revert, replays, or pause->resume cycles.
4. **Weak or tautological assertions:** Checks accept stubs, assert only `"truthy"`/`!= null`, or copy values from a buggy prompt instead of the PRD or contract.
5. **Scenario simulation & UI reachability judgment:** Flag when a test loads sample data it seems to need but never uses (note: data from a shared sample file is NOT a problem merely because one test uses only a part of it), expects a world change nothing in the test can make, uses a control the screen prompt does not describe, passes a simulated service an input name its prompt does not know, leaves a UI screen unreachable or without a way back when needed, or tests a first screen only with prepared data and never empty.

## Reporting rules

- Use `"checklist": "coverage"`. Quote exact verbatim text (`file`, `line`, `quote`) from the uncovered rule, Story, or scenario.
- Cite paired files only from the inline excerpts below or after reading them on disk.
- Report concrete coverage and alignment gaps only; return empty `findings` when coverage is strong."####;

pub const CHECKLIST_SECURITY_MD: &str = r####"# Security review checklist (`security`)

Review security, authorization, privacy, billing/quota integrity, and `base -> head` prompt-amendment posture.

## What to flag

1. **Prompt-amendment security laundering (`base -> head`):** Edits that weaken authentication, broaden trust boundaries, drop authorization or refusal checks, or add fallbacks emitting synthetic delivery or verification receipts.
2. **Confused-deputy and IPC privilege separation:** Proxy RPCs or shared dispatchers spanning differing trust levels (e.g. an unauthenticated local socket proxying privileged ops), shared bearer tokens reused across trust domains without domain separation, or untrusted-caller target-echo / forged receipt paths.
3. **Fail-open security scanners & validators:** Catch-all error recovery, exception swallowing, or permissive fallbacks that let security scanners, policy guards, or validators pass open on error.
4. **Authz, injection, secret leaks & lifecycle races:** Missing tenant/owner checks, cross-tenant reads, unmasked credentials or private data in logs/world/outward responses, race/replay/splitting arbitrage on quotas or billing, or teardown/revocation paths leaving queued writes or sessions active.
5. **Mocked-away verification or erased negative probes:** Scenarios or harnesses that mock out authentication/signature verifiers or drop baseline security negative probes.

## Reporting rules

- Use `"checklist": "security"`. Every `security` finding MUST include exact `file`, `line`, `quote`, and a concrete `test_idea` proving the exploit or guard.
- Report concrete, exploitable defects only; return empty `findings` when security posture is sound."####;

pub fn pass1_json_schema() -> Value {
    json!({
        "type": "object",
        "required": ["findings"],
        "properties": {
            "findings": {
                "type": "array",
                "items": {
                    "type": "object",
                    "required": ["checklist", "severity", "file", "line", "quote", "message", "suggestion"],
                    "properties": {
                        "checklist": { "enum": ["contracts", "coverage", "security"] },
                        "severity": { "enum": ["high", "medium", "low"] },
                        "file": { "type": "string", "minLength": 1 },
                        "line": { "type": "integer", "minimum": 1 },
                        "quote": { "type": "string", "minLength": 1 },
                        "cross_file": { "anyOf": [{ "type": "string" }, { "type": "null" }] },
                        "cross_file_line": { "anyOf": [{ "type": "integer", "minimum": 1 }, { "type": "null" }] },
                        "cross_file_quote": { "anyOf": [{ "type": "string" }, { "type": "null" }] },
                        "message": { "type": "string", "minLength": 1 },
                        "suggestion": { "type": "string", "minLength": 1 },
                        "test_idea": { "anyOf": [{ "type": "string" }, { "type": "null" }] }
                    },
                    "additionalProperties": false
                }
            }
        },
        "additionalProperties": false
    })
}

pub fn verifier_json_schema() -> Value {
    json!({
        "type": "object",
        "required": ["decisions"],
        "properties": {
            "decisions": {
                "type": "array",
                "items": {
                    "type": "object",
                    "required": ["id", "verdict", "reason"],
                    "properties": {
                        "id": { "type": "string", "minLength": 1 },
                        "verdict": { "enum": ["keep", "drop"] },
                        "reason": { "type": "string", "minLength": 1 }
                    },
                    "additionalProperties": false
                }
            }
        },
        "additionalProperties": false
    })
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChecklistDoc {
    name: String,
    text: String,
    sha256: String,
}

impl ChecklistDoc {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn sha256(&self) -> &str {
        &self.sha256
    }
}

pub fn builtin_checklist_text(name: &str) -> Option<&'static str> {
    match name {
        "contracts" => Some(CHECKLIST_CONTRACTS_MD),
        "coverage" => Some(CHECKLIST_COVERAGE_MD),
        "security" => Some(CHECKLIST_SECURITY_MD),
        _ => None,
    }
}

pub fn load_checklist_docs(checklists: &[String], _repo_root: Option<&Path>) -> Vec<ChecklistDoc> {
    let mut docs = Vec::new();
    for name in checklists {
        let Some(raw) = builtin_checklist_text(name) else {
            continue;
        };
        let text = raw.to_string();
        let sha256 = sha256_hex(text.as_bytes());
        docs.push(ChecklistDoc {
            name: name.clone(),
            text,
            sha256,
        });
    }
    docs
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct AiLintTarget {
    pub path: String,
    pub kind: String,
    pub raw: String,
    pub lines: usize,
    pub is_new: bool,
    pub native_only: bool,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LinkedManifest {
    pub outgoing_links: Vec<String>,
    pub incoming_links: Vec<String>,
    pub contracts: Vec<String>,
    pub paired_stories: Vec<String>,
    pub paired_scenarios: Vec<String>,
    pub paired_tests: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub svg_drawings: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub owned_code: Vec<String>,
    pub all_linked: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclaredLink {
    pub from: String,
    pub kind: String,
    pub to: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub anchors: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct GraphFacts {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub declared_links: Vec<DeclaredLink>,
    pub cycles: Vec<Vec<String>>,
    pub layering_violations: Vec<String>,
    pub native_only_targets: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub boundaries: Vec<ArchBoundary>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub architecture_docs: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub architecture: Option<Value>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SelectedChecklists {
    checklists: Vec<String>,
    reasons: BTreeMap<String, Vec<String>>,
}

impl SelectedChecklists {
    pub fn checklists(&self) -> &[String] {
        &self.checklists
    }

    pub fn reasons(&self) -> &BTreeMap<String, Vec<String>> {
        &self.reasons
    }
}

fn product_doc_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^product/(?:map|plan|design|architecture)\.md$").expect("re")
    })
}

fn auth_trust_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:auth|authn|authz|oauth|oidc|jwt|bearer|session|token|cookie|rbac|permission|role|tenant|owner|trust|signature|hmac|webhook|login|signin|sign-in|password|secret|credential|keychain|vault|privilege|admin)\b").expect("re")
    })
}

fn money_pricing_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:price|pricing|billing|invoice|payment|charge|refund|credit|credits|wallet|balance|escrow|quota|budget|ledger|settlement|payout|subscription|tier|spend|cap)\b").expect("re")
    })
}

fn security_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:security|sandbox|symlink|traversal|redact|mask|masking|sanitize|escape|csp|cors|ssrf|csrf|xss|sqli|injection|ipc|socket|localhost|loopback|tls|https|encrypt|decrypt|revoke|revocation)\b").expect("re")
    })
}

fn security_delta_terms_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:socket|ipc|receipt|fallback|fail-open|confused|deputy|proxy|bypass|override|skip|disable|allowlist|blocklist|deny)\b").expect("re")
    })
}

pub fn select_review_checklists(
    mode: &str,
    targets: &[AiLintTarget],
    manifest: &LinkedManifest,
    graph_facts: &GraphFacts,
    changed_support_files: &[String],
) -> SelectedChecklists {
    select_review_checklists_with_delta(
        mode,
        targets,
        manifest,
        graph_facts,
        changed_support_files,
        None,
    )
}

pub fn select_review_checklists_with_delta(
    _mode: &str,
    targets: &[AiLintTarget],
    manifest: &LinkedManifest,
    graph_facts: &GraphFacts,
    changed_support_files: &[String],
    security_delta: Option<&str>,
) -> SelectedChecklists {
    let mut selected: Vec<String> = Vec::new();
    let mut reasons: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut add = |name: &str, reason: String| {
        if !selected.iter().any(|s| s == name) {
            selected.push(name.to_string());
        }
        let entry = reasons.entry(name.to_string()).or_default();
        if !entry.contains(&reason) {
            entry.push(reason);
        }
    };

    // `contracts` always runs (covers internal contracts + cross-file interfaces + architecture boundaries).
    add("contracts", "always".to_string());
    if !manifest.outgoing_links.is_empty() {
        add(
            "contracts",
            format!("outgoing_links({})", manifest.outgoing_links.len()),
        );
    }
    if !manifest.contracts.is_empty() {
        add(
            "contracts",
            format!("contracts({})", manifest.contracts.len()),
        );
    }
    if graph_facts.architecture.is_some() {
        add("contracts", "architecture_boundaries".to_string());
    }

    // `coverage` runs whenever Stories, scenarios, tests, or product docs are present.
    if targets
        .iter()
        .any(|t| matches!(t.kind.as_str(), "story" | "scenario" | "test"))
    {
        add("coverage", "target_story_or_test".to_string());
    }
    if targets.iter().any(|t| product_doc_re().is_match(&t.path)) {
        add("coverage", "product_doc".to_string());
    }
    if !manifest.paired_stories.is_empty() {
        add(
            "coverage",
            format!("paired_stories({})", manifest.paired_stories.len()),
        );
    }
    if !manifest.paired_scenarios.is_empty() {
        add(
            "coverage",
            format!("paired_scenarios({})", manifest.paired_scenarios.len()),
        );
    }
    if !manifest.paired_tests.is_empty() {
        add(
            "coverage",
            format!("paired_tests({})", manifest.paired_tests.len()),
        );
    }
    for cf in changed_support_files {
        if is_lintable_story_path(cf)
            || is_test_scenario_json_path(cf)
            || product_doc_re().is_match(cf)
            || is_custom_rule_test_file(cf)
        {
            add("coverage", "changed_coverage_artifact".to_string());
            break;
        }
    }

    // `security` runs on auth, trust, money/pricing, security, native-only, or security-delta edits.
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();
    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##\s+(.+)$").expect("re"));
    let deps_re = DEPS_RE.get_or_init(|| Regex::new(r"(?i)^dependencies\b").expect("re"));

    let mut security_eligible = false;
    for t in targets {
        if t.kind != "prompt" && t.kind != "code" {
            continue;
        }
        if t.native_only {
            add("security", "native_only".to_string());
            security_eligible = true;
        }
        let scan_text = if t.kind == "prompt" {
            let scan = scan_markdown_lines_and_fences(&t.raw);
            let mut in_deps = false;
            let mut kept = Vec::new();
            for item in scan.prose_lines() {
                if let Some(cap) = h2_re.captures(item.text()) {
                    in_deps = deps_re.is_match(cap[1].trim());
                    continue;
                }
                if !in_deps {
                    kept.push(item.text());
                }
            }
            kept.join("\n")
        } else {
            t.raw.clone()
        };
        let combined = format!("{}\n{scan_text}", t.path);
        if auth_trust_re().is_match(&combined) {
            add("security", "auth_trust".to_string());
            security_eligible = true;
        }
        if money_pricing_re().is_match(&combined) {
            add("security", "money_pricing".to_string());
            security_eligible = true;
        }
        if security_re().is_match(&combined) {
            add("security", "security".to_string());
            security_eligible = true;
        }
    }

    if let Some(delta) = security_delta.map(str::trim).filter(|s| !s.is_empty()) {
        if auth_trust_re().is_match(delta)
            || security_re().is_match(delta)
            || security_delta_terms_re().is_match(delta)
        {
            add("security", "security_delta_terms".to_string());
        } else if security_eligible
            && targets
                .iter()
                .any(|t| t.kind == "prompt" || is_contract_doc_path(&t.path))
        {
            add("security", "security_delta".to_string());
        }
    }

    SelectedChecklists {
        checklists: selected,
        reasons,
    }
}

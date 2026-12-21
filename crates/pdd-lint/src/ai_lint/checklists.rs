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
pub const REVIEW_CHECKLISTS: &[&str] = &[
    "contract",
    "interfaces",
    "trace",
    "abuse",
    "design",
    "architecture",
];
pub const MAX_AI_LINT_FINDINGS: usize = 7;
pub const DESIGN_HUGE_LINES: usize = 350;

pub const CHECKLIST_CONTRACT_MD: &str = r####"# Contract review checklist (`contract`)

Check every target prompt and Story for internal soundness and clear, testable rules.

## What to flag

1. **Internal contradictions:** Prose, tables, diagrams, or examples inside the same file disagree on defaults, limits, status codes, ordering, or precedence.
2. **Prose vs. table or schema mismatch:** A table, JSON schema, or example uses a different field name, type, unit, required flag, or value range than the surrounding rules.
3. **Rollback vs. durable side effects:** An operation rolls back a transaction while also claiming an audit entry, counter, or event survives (or vice versa) without stating a separate durability boundary.
4. **Missing boundary, null, or error outcomes:** An external port call, authorization check, write failure, or boundary input (`null`, missing, empty, `0`, negative, oversized) has no stated refusal code, output shape, or surviving state.
5. **Underspecified I/O:** An operation accepts or returns bare untyped `"object"` / `dict` / `any`, omits units, timezones, or rounding rules, or leaves error codes unnamed.
6. **Leaked code or private internals:** A prompt pastes imperative implementation code or mandates private helper names or internal-only flags. A Story leaks internal file paths, SQL tables, private struct fields, or vague criteria ("works cleanly", "handles errors properly").

## Reporting rules

- Report only concrete, high-impact defects that can cause wrong behavior or broken builds.
- Quote exact verbatim text from the target file and give its 1-based line number.
- Ignore style preferences, naming taste, and harmless wording variations.
- Return an empty `findings` array when the file is sound."####;
pub const CHECKLIST_INTERFACES_MD: &str = r####"# Interfaces review checklist (`interfaces`)

Check cross-file contracts between target files and their linked neighbors, shared contracts, and `kind: native-only` adapters.

Read the linked files on disk before reporting any mismatch. Never guess what an unread neighbor says.

## What to flag

1. **Route, field, port, or error-code mismatch:** Caller and callee, prompt and shared contract, or `kind: native-only` adapter and checkable prompt disagree on operation name, `<port>.<op>` signature, HTTP route, field name, type, unit, or error code.
2. **Sibling rule contradictions:** Two linked files disagree on boundary comparisons (`<` vs `<=`), default values, fail-open vs. fail-closed behavior, retry/timeout bounds, or state transitions.
3. **Duplicate policy owners:** Two sibling prompts each define independent copies of the same rule table, classification, or invariant instead of calling one canonical owning prompt.
4. **Adapter-to-prompt drift:** A `kind: native-only` prompt omits a required port error path, reverses argument order, adds an undocumented side effect, or contradicts the checkable prompt it binds.

## Reporting rules

- **Both-file quote rule:** Every `interfaces` finding MUST cite exact verbatim quotes from BOTH files: `file`, `line`, `quote` AND `cross_file`, `cross_file_line`, `cross_file_quote`.
- Any finding missing either quote, pointing both quotes to the same file, or failing disk quote verification is dropped automatically.
- Flag only real contract or behavior conflicts. Skip harmless prose differences."####;
pub const CHECKLIST_TRACE_MD: &str = r####"# Traceability review checklist (`trace`)

Check alignment across Stories, paired prompts, product maps or plans, and paired scenarios or tests.

Read paired Stories, scenarios (`tests/*.json`), product docs, and native tests on disk before reporting a gap. Note that tests may also live inline inside owned source files (for example Rust `#[cfg(test)]`, Zig `test` blocks, or doctests) — read the owned code file before reporting a missing test.

## What to flag

1. **Story contradicting prompt:** A Story acceptance criterion or invariant (for example under `## Rules to check`) conflicts with the paired prompt's rules, defaults, error codes, or refusal cases in the plain-prose body.
2. **Dropped requirements:** A Story acceptance criterion, `product/map.md` or `product/plan.md` obligation, or explicit contract promise has no supporting rule in the owning prompt.
3. **Prompt rules with no test:** A material prompt rule, failure branch, or negative invariant has no check in paired scenarios or tests — especially refusal paths that lack an unchanged-state check.
4. **Silent scope drift:** A Story or scenario depends on outputs, flags, or error codes that the owning prompt never defines, or silently weakens a required check.

## Reporting rules

- Quote exact verbatim text from the target file (`file`, `line`, `quote`).
- When reporting a cross-file contradiction between a Story, prompt, scenario, or product doc, also include `cross_file`, `cross_file_line`, and `cross_file_quote` from the other file.
- Focus on real missing coverage or behavior conflicts. Ignore minor phrasing differences that mean the same thing."####;
pub const CHECKLIST_ABUSE_MD: &str = r####"# Abuse and adversary review checklist (`abuse`)

Check prompts that touch ports, auth/trust, money/pricing, security, or `kind: native-only` boundaries for exploitable loopholes.

## What to flag

1. **Arbitrage and relabeling loopholes:** Splitting, reordering, replaying, rounding, negative or zero amounts, currency or unit confusion, or relabeling inputs to evade caps, fees, quotas, discounts, or idempotency.
2. **Caller-trusted auth, identity, or clocks:** Accepting caller-supplied roles, tenant IDs, timestamps, signatures, or override flags without trusted port verification, or failing open when credentials expire or are missing.
3. **Injection, coercion, and path or encoding tricks:** Symlink traversal, `.git` or case-sensitivity bypasses, command, SQL, header, or template injection, control characters, or type coercion (`"0"`, `null`, `NaN`, arrays) defeating a guard.
4. **Cross-tenant or secret leaks:** Exposing another tenant data, leaking tokens or credentials in errors or logs, or mutating shared state before rejecting an unauthorized call.
5. **Caller-chosen randomness:** Draws, shuffles, tokens, or generated IDs come from a caller-supplied seed or nonce instead of an injected `rng.*` port, or a caller nonce changes the outcome instead of only deduplicating a retry.
6. **Unbounded binary, stream, or variant payloads:** A binary or streamed field has no declared media type, encoding, and byte or chunk cap, or a discriminated `oneOf` lets a caller pick a variant by its tag without that variant's own checks.
7. **Prompt-amendment security laundering (`base -> head`):** Flag any `base -> head` diff in a prompt or contract that weakens authentication, broadens trust boundaries, drops an authorization or refusal requirement, or introduces fallback paths emitting synthetic delivery or verification receipts.
8. **Confused-deputy and IPC privilege separation:** Flag proxy RPCs or shared dispatchers exposed across listeners of differing trust levels (for example, an unauthenticated local socket proxying privileged control-socket operations) or untrusted-caller target-echo and forged receipt paths.
9. **Fail-open security scanners:** Flag exception swallowing, catch-all error recovery, or fallback defaults that let security scanners, policy checks, or validators pass open on error.

## Reporting rules

- Report only concrete, exploitable flaws grounded in an exact verbatim quote from the target file.
- **Executable test idea required:** Every `abuse` finding MUST include a concrete `test_idea` naming the exact adversarial input or call sequence and the expected refusal or invariant so `pdd prove` or a regression test can run it directly.
- Skip generic security advice that does not expose a concrete bug in the quoted rule."####;
pub const CHECKLIST_DESIGN_MD: &str = r####"# Design and readability review checklist (`design`)

Run only on brand-new prompts or oversized prompts (`> 350` lines). Flag only major structural problems that hurt first-read comprehension or module boundaries.

## What to flag

1. **Unreadable walls of prose:** Four or more sequential guards, permission branches, or state transitions packed into dense narrative paragraphs instead of a compact Markdown table or `flowchart TD` Mermaid diagram.
2. **Verbatim duplicated rule blocks:** Repeated rule paragraphs, guard lists, or tables copy-pasted across sections of the same prompt instead of stated once and referenced.
3. **Empty pass-through wrappers:** A shallow prompt whose sole job is forwarding identical inputs to one downstream prompt with no meaningful domain decisions of its own.
4. **Overstuffed multi-domain prompt:** One oversized prompt mixing unrelated domain responsibilities that belong split along a clear seam.

## Reporting rules

- Quote the exact offending heading or duplicated text with its 1-based line number.
- Report only high-impact structural issues. Never nag normal edits, formatting style, or minor wording choices."####;

pub const CHECKLIST_ARCHITECTURE_MD: &str = r####"# Architecture review checklist (`architecture`)

Active when `product/plan.md ## Boundaries` has rows or an architecture doc (`product/architecture.md`, `<part>/architecture.md`) exists. Compare `graph_facts.architecture` (derived by PDD from the files) with the `## Boundaries` table and the human design rules in the architecture docs. Read those files and the linked contracts on disk before you report; never guess.

## What to flag

1. **Cross-part link with no boundary:** a `cross_part_links` entry or a contract in `part_contracts` that no `boundaries` row between the two parts allows, or that a written design rule forbids.
2. **One-sided contract:** a boundary row names a contract, but `part_contracts` shows that only one side links it, so the other side builds against a shape it never reads.
3. **Transport that cannot connect:** one side is a client that dials out (a phone, an XR headset, a browser, a device behind NAT or reached only over `adb reverse`), yet the other side expects to dial it, or neither side listens. Name who listens, who dials, and the address or port each side states.
4. **Producer and consumer disagree:** the two sides of a boundary describe a different socket, HTTP method or path, SSE stream, message name, field or flag for the same crossing (for example `--control-secret-file` on one side and `--companion-control-secret-file` on the other).
5. **World key with no writer:** prompts or contracts save a key that no `world_writers` row owns, or two parts claim to write one key.
6. **Change history inside contracts:** a contract keeps old versions, "changed on" notes, migration logs or removed fields. History belongs in Git and release notes.
7. **Design rule contradicted:** a written design rule that the graph facts clearly break.

## Reporting rules

- Use `"checklist": "architecture"`. Quote exact verbatim text from the primary file (`file`, `line`, `quote`): the prompt, contract, plan row or design rule where the gap shows. A missing link or an unmodeled prompt is still a finding: quote the side that exists.
- `cross_file`, `cross_file_line` and `cross_file_quote` are optional. Add them when another file shows the other side of the gap.
- Name the graph fact you used (for example the `from` and `to` of a cross-part link).
- Report real gaps a person must decide, not style. Use severity `high` only for a transport or shape mismatch that breaks the running product.
- Return an empty `findings` array when the architecture is sound."####;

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
                        "checklist": { "enum": ["contract", "interfaces", "trace", "abuse", "design", "architecture"] },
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
        "contract" => Some(CHECKLIST_CONTRACT_MD),
        "interfaces" => Some(CHECKLIST_INTERFACES_MD),
        "trace" => Some(CHECKLIST_TRACE_MD),
        "abuse" => Some(CHECKLIST_ABUSE_MD),
        "design" => Some(CHECKLIST_DESIGN_MD),
        "architecture" => Some(CHECKLIST_ARCHITECTURE_MD),
        _ => None,
    }
}

pub fn load_checklist_docs(
    checklists: &[String],
    _package_root: Option<&Path>,
) -> Vec<ChecklistDoc> {
    let mut docs = Vec::new();
    for name in checklists {
        let Some(text) = builtin_checklist_text(name) else {
            continue;
        };
        let text = text.to_string();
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

/// One target prompt's `## Dependencies`: the linked prompts and contracts, plus each
/// `#anchor` kept as `path#anchor`.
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
    /// `product/architecture.md` and each `<part folder>/architecture.md` that exists.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub architecture_docs: Vec<String>,
    /// Short summary of `pdd.arch-graph.v1`, present when `## Boundaries` has rows or an
    /// architecture doc exists. It turns on the `architecture` checklist.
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
    RE.get_or_init(|| Regex::new(r"(?i)^product/(?:map|plan|architecture)\.md$").expect("re"))
}

fn auth_trust_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:auth(?:enticat[a-z]*|oriz[a-z]*)?|oauth|jwt|identity|identities|credential|credentials|password|passwd|rbac|acl|permission|permissions|caller[-_ ]?role|role[-_ ]?(?:based|check|guard|grant)|tenant|multi[-_ ]?tenant|trust[-_ ]?boundary|hmac|verify[-_ ]?token|bearer|api[-_ ]?key|csrf|cors)\b").expect("re")
    })
}

fn money_pricing_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:money|price|pricing|billing|invoice|payment|payments|ledger|balance|balances|refund|refunds|payout|escrow|wallet|subscription|currency|cents|minor[-_ ]?units|arbitrage|exercise[-_ ]?price|strike[-_ ]?price)\b").expect("re")
    })
}

fn security_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:security|crypto(?:graph[a-z]*)?|secret|secrets|sandbox|path[-_ ]?traversal|symlink[-_ ]?(?:attack|escape|traversal)|injection|sql[-_ ]?injection|xss|ssrf|rce|csp|content[-_ ]?security[-_ ]?policy|encrypt(?:ion|ed)?|decrypt(?:ion|ed)?|tls|ssl|certificate|privilege|cross[-_ ]?tenant)\b").expect("re")
    })
}

fn security_delta_terms_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:\b(?:socket|sockets|sock|ipc|rpc|receipt|receipts|delivery[-_ ]?receipt|verification[-_ ]?receipt|fail[-_ ]?open|confused[-_ ]?deputy|unauthenticated|standalone[-_ ]?fallback|synthetic)\b|\.sock\b)").expect("re")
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
    mode: &str,
    targets: &[AiLintTarget],
    manifest: &LinkedManifest,
    graph_facts: &GraphFacts,
    changed_support_files: &[String],
    security_delta: Option<&str>,
) -> SelectedChecklists {
    let mut reasons: BTreeMap<String, Vec<String>> = BTreeMap::new();
    reasons.insert("contract".to_string(), vec!["always".to_string()]);
    if mode != "adaptive" {
        return SelectedChecklists {
            checklists: vec!["contract".to_string()],
            reasons,
        };
    }

    let mut selected = vec!["contract".to_string()];
    let mut add = |name: &str, why: String| {
        let entry = reasons.entry(name.to_string()).or_insert_with(|| {
            selected.push(name.to_string());
            Vec::new()
        });
        if !entry.contains(&why) {
            entry.push(why);
        }
    };

    if !manifest.outgoing_links.is_empty() {
        add(
            "interfaces",
            format!("outgoing_links({})", manifest.outgoing_links.len()),
        );
    }
    if !manifest.incoming_links.is_empty() {
        add(
            "interfaces",
            format!("incoming_links({})", manifest.incoming_links.len()),
        );
    }
    if !manifest.contracts.is_empty() || targets.iter().any(|t| is_contract_doc_path(&t.path)) {
        add("interfaces", "contracts".to_string());
    }
    if !graph_facts.native_only_targets.is_empty() || targets.iter().any(|t| t.native_only) {
        add("interfaces", "native_only".to_string());
    }
    if targets.iter().any(|t| t.kind == "svg") {
        add("interfaces", "target_svg".to_string());
    }
    if targets.iter().any(|t| t.kind == "code") {
        add("interfaces", "target_code".to_string());
    }

    if targets.iter().any(|t| t.kind == "story") {
        add("trace", "target_story".to_string());
    }
    if targets.iter().any(|t| t.kind == "scenario") {
        add("trace", "target_scenario".to_string());
    }
    if targets.iter().any(|t| t.kind == "test") {
        add("trace", "target_test".to_string());
    }
    if targets.iter().any(|t| product_doc_re().is_match(&t.path)) {
        add("trace", "product_doc".to_string());
    }
    if !manifest.paired_stories.is_empty() {
        add(
            "trace",
            format!("paired_stories({})", manifest.paired_stories.len()),
        );
    }
    if !manifest.paired_scenarios.is_empty() {
        add(
            "trace",
            format!("paired_scenarios({})", manifest.paired_scenarios.len()),
        );
    }
    if !manifest.paired_tests.is_empty() {
        add(
            "trace",
            format!("paired_tests({})", manifest.paired_tests.len()),
        );
    }
    for cf in changed_support_files {
        if is_lintable_story_path(cf) {
            add("trace", "changed_story".to_string());
        } else if is_test_scenario_json_path(cf) {
            add("trace", "changed_scenario".to_string());
        } else if product_doc_re().is_match(cf) {
            add("trace", "changed_product_doc".to_string());
        } else if is_custom_rule_test_file(cf) {
            add("trace", "changed_test".to_string());
        }
    }

    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();
    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##\s+(.+)$").expect("re"));
    let deps_re = DEPS_RE.get_or_init(|| Regex::new(r"(?i)^dependencies\b").expect("re"));

    let mut abuse_eligible = false;
    for t in targets {
        if t.kind != "prompt" && t.kind != "code" {
            continue;
        }
        if t.native_only {
            add("abuse", "native_only".to_string());
            abuse_eligible = true;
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
            add("abuse", "auth_trust".to_string());
            abuse_eligible = true;
        }
        if money_pricing_re().is_match(&combined) {
            add("abuse", "money_pricing".to_string());
            abuse_eligible = true;
        }
        if security_re().is_match(&combined) {
            add("abuse", "security".to_string());
            abuse_eligible = true;
        }
    }

    if let Some(delta) = security_delta.map(str::trim).filter(|s| !s.is_empty()) {
        if auth_trust_re().is_match(delta)
            || security_re().is_match(delta)
            || security_delta_terms_re().is_match(delta)
        {
            add("abuse", "security_delta_terms".to_string());
        } else if abuse_eligible
            && targets
                .iter()
                .any(|t| t.kind == "prompt" || is_contract_doc_path(&t.path))
        {
            add("abuse", "security_delta".to_string());
        }
    }

    for t in targets {
        if t.kind != "prompt" {
            continue;
        }
        if t.is_new {
            add("design", format!("new_prompt({})", t.path));
        }
        if t.lines > DESIGN_HUGE_LINES {
            add("design", format!("huge_prompt({}:{})", t.path, t.lines));
        }
    }

    if graph_facts.architecture.is_some() {
        if !graph_facts.architecture_docs.is_empty() {
            add("architecture", "architecture_doc".to_string());
        }
        if graph_facts
            .architecture
            .as_ref()
            .and_then(|a| a.get("boundaries"))
            .and_then(Value::as_array)
            .is_some_and(|rows| !rows.is_empty())
        {
            add("architecture", "boundaries".to_string());
        }
    }

    SelectedChecklists {
        checklists: selected,
        reasons,
    }
}

// Prompt: prompts/cli/autopilot-decision.prompt.md

//! Code-verified North-Star PRD issue triage validation (`pdd.autopilot.triage.v2`)
//! and sanitized `[DECIDE]` three-option choice card rendering.

use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

pub const TRIAGE_SCHEMA_V2: &str = "pdd.autopilot.triage.v2";

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DecisionCitation {
    #[serde(default)]
    pub file: String,
    #[serde(default)]
    pub clause: String,
    #[serde(default)]
    pub quote: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DecisionEvidence {
    pub path: String,
    pub finding: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
pub struct DecisionAskOptions {
    #[serde(rename = "A", default)]
    pub a: String,
    #[serde(rename = "B", default)]
    pub b: String,
    #[serde(rename = "C", default)]
    pub c: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DecisionAsk {
    #[serde(default)]
    pub wants: String,
    #[serde(default)]
    pub conflict: String,
    #[serde(default)]
    pub options: DecisionAskOptions,
    #[serde(default)]
    pub recommended: String,
    #[serde(default)]
    pub rationale: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct DecisionRecord {
    pub schema: String,
    pub issue: u64,
    pub decision_key: String,
    pub verdict: String,
    #[serde(default)]
    pub kind: Option<String>,
    #[serde(default)]
    pub adapted: bool,
    #[serde(default)]
    pub contract_unchanged: bool,
    #[serde(default)]
    pub cites: Vec<DecisionCitation>,
    #[serde(default)]
    pub evidence: Vec<DecisionEvidence>,
    #[serde(default)]
    pub repro: Option<String>,
    #[serde(default)]
    pub goal: String,
    #[serde(default)]
    pub plan: String,
    #[serde(default)]
    pub surface_delta: Vec<String>,
    #[serde(default)]
    pub wait_on: Vec<String>,
    #[serde(default)]
    pub target: Option<String>,
    #[serde(default)]
    pub parts: Vec<Value>,
    #[serde(default)]
    pub ask: Option<DecisionAsk>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DecisionViolation {
    pub code: String,
    pub message: String,
}

impl DecisionViolation {
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DecisionValidation {
    pub ok: bool,
    pub violations: Vec<DecisionViolation>,
    pub retry_other_family: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct CardResult {
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub card: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

fn is_valid_ask(ask: &DecisionAsk) -> bool {
    !ask.wants.trim().is_empty()
        && !ask.conflict.trim().is_empty()
        && !ask.options.a.trim().is_empty()
        && !ask.options.b.trim().is_empty()
        && !ask.options.c.trim().is_empty()
        && !ask.rationale.trim().is_empty()
        && matches!(ask.recommended.trim(), "A" | "B" | "C")
}

fn contains_private_name(text: &str, private_aliases: &BTreeMap<String, String>) -> Option<String> {
    let lower = text.to_ascii_lowercase();
    for private_repo in private_aliases.values() {
        let full = private_repo.trim().to_ascii_lowercase();
        if full.is_empty() {
            continue;
        }
        if lower.contains(&full) {
            return Some(private_repo.clone());
        }
        if let Some((_, basename)) = full.split_once('/') {
            if !basename.is_empty() && lower.contains(basename) {
                return Some(private_repo.clone());
            }
        }
    }
    None
}

fn decision_contains_private_leak(
    decision: &DecisionRecord,
    private_aliases: &BTreeMap<String, String>,
) -> Option<String> {
    if private_aliases.is_empty() {
        return None;
    }
    let mut fields: Vec<&str> = vec![decision.goal.as_str(), decision.plan.as_str()];
    if let Some(target) = decision.target.as_deref() {
        fields.push(target);
    }
    if let Some(repro) = decision.repro.as_deref() {
        fields.push(repro);
    }
    for cite in &decision.cites {
        fields.push(&cite.file);
        fields.push(&cite.clause);
        fields.push(&cite.quote);
    }
    for ev in &decision.evidence {
        fields.push(&ev.path);
        fields.push(&ev.finding);
    }
    if let Some(ask) = &decision.ask {
        fields.push(&ask.wants);
        fields.push(&ask.conflict);
        fields.push(&ask.options.a);
        fields.push(&ask.options.b);
        fields.push(&ask.options.c);
        fields.push(&ask.rationale);
    }
    for field in fields {
        if let Some(leaked) = contains_private_name(field, private_aliases) {
            return Some(leaked);
        }
    }
    None
}

pub fn validate_decision(
    decision: &DecisionRecord,
    prd_md: Option<&str>,
    triage_md: Option<&str>,
    private_aliases: &BTreeMap<String, String>,
    is_public_repo: bool,
) -> DecisionValidation {
    let mut violations = Vec::new();

    if decision.schema != TRIAGE_SCHEMA_V2 {
        violations.push(DecisionViolation::new(
            "invalid_schema",
            format!(
                "Decision schema must be \"{TRIAGE_SCHEMA_V2}\", got \"{}\".",
                decision.schema
            ),
        ));
    }

    let valid_verdict = matches!(
        decision.verdict.as_str(),
        "waiting" | "settled" | "cross-repo" | "ready" | "needs-person"
    );
    if !valid_verdict {
        violations.push(DecisionViolation::new(
            "invalid_verdict",
            format!(
                "Decision verdict \"{}\" is not allowed; use waiting, settled, cross-repo, ready, or needs-person.",
                decision.verdict
            ),
        ));
    }

    let valid_kind = match decision.kind.as_deref() {
        None => decision.verdict != "ready",
        Some("bug" | "enhancement") => true,
        Some("ops") => decision.verdict != "ready",
        Some(_) => false,
    };
    if !valid_kind {
        violations.push(DecisionViolation::new(
            "invalid_kind",
            format!(
                "Decision kind {:?} is invalid for verdict \"{}\".",
                decision.kind, decision.verdict
            ),
        ));
    }

    let mut has_valid_prd_quote = false;
    for cite in &decision.cites {
        let quote_trimmed = cite.quote.trim();
        if cite.file == "PRD.md" {
            let valid = !quote_trimmed.is_empty()
                && prd_md.is_some_and(|doc| doc.contains(cite.quote.as_str()));
            if valid {
                has_valid_prd_quote = true;
            } else {
                violations.push(DecisionViolation::new(
                    "invalid_prd_quote",
                    format!(
                        "PRD.md quote for clause \"{}\" is not an exact substring of origin/<base>:PRD.md.",
                        cite.clause
                    ),
                ));
            }
        } else if cite.file == ".pdd/autopilot/triage.md" {
            let valid = !quote_trimmed.is_empty()
                && triage_md.is_some_and(|doc| doc.contains(cite.quote.as_str()));
            if !valid {
                violations.push(DecisionViolation::new(
                    "invalid_triage_quote",
                    format!(
                        "triage.md quote for clause \"{}\" is not an exact substring of origin/<base>:.pdd/autopilot/triage.md.",
                        cite.clause
                    ),
                ));
            }
        }
    }

    if decision.verdict == "needs-person" && decision.kind.as_deref() != Some("ops") {
        if !has_valid_prd_quote {
            violations.push(DecisionViolation::new(
                "missing_conflict_quote",
                "needs-person decisions must cite an exact conflicting clause from origin/<base>:PRD.md.",
            ));
        }
        if !decision.ask.as_ref().is_some_and(is_valid_ask) {
            violations.push(DecisionViolation::new(
                "invalid_choice_options",
                "needs-person decisions must provide ask with wants, conflict, options A/B/C, recommended (A|B|C), and rationale.",
            ));
        }
    }

    if decision.verdict == "ready" && decision.kind.as_deref() == Some("bug") {
        let has_repro = decision
            .repro
            .as_deref()
            .is_some_and(|r| !r.trim().is_empty());
        let has_promise_or_evidence = !decision.cites.is_empty()
            || decision
                .evidence
                .iter()
                .any(|e| !e.path.trim().is_empty() && !e.finding.trim().is_empty());
        if !has_repro || !has_promise_or_evidence {
            violations.push(DecisionViolation::new(
                "missing_bug_repro",
                "ready bug decisions require a non-empty repro and at least one cited promise or evidence entry.",
            ));
        }
    }

    if decision.verdict == "settled" {
        let has_evidence = decision
            .evidence
            .iter()
            .any(|e| !e.path.trim().is_empty() && !e.finding.trim().is_empty());
        if !has_evidence {
            violations.push(DecisionViolation::new(
                "missing_settled_evidence",
                "settled decisions must include commit or PR evidence.",
            ));
        }
    }

    if decision.verdict == "cross-repo"
        && !decision
            .target
            .as_deref()
            .is_some_and(|t| !t.trim().is_empty())
    {
        violations.push(DecisionViolation::new(
            "missing_cross_repo_target",
            "cross-repo decisions must set a non-empty target alias.",
        ));
    }

    if is_public_repo {
        if let Some(leaked) = decision_contains_private_leak(decision, private_aliases) {
            violations.push(DecisionViolation::new(
                "private_name_leak",
                format!(
                    "Public repository decision references mapped private repository \"{leaked}\"."
                ),
            ));
        }
    }

    let retry_other_family = decision.verdict == "needs-person"
        && violations.iter().any(|v| {
            matches!(
                v.code.as_str(),
                "missing_conflict_quote" | "invalid_prd_quote" | "invalid_choice_options"
            )
        });

    DecisionValidation {
        ok: violations.is_empty(),
        violations,
        retry_other_family,
    }
}

fn sanitize_line(raw: &str, max_chars: usize) -> String {
    let mut out = String::new();
    let mut prev_ws = false;
    for ch in raw.chars() {
        if matches!(
            ch,
            '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}' | '\u{200E}' | '\u{200F}' | '\u{061C}'
        ) {
            continue;
        }
        let cleaned = if ch.is_control() || ch.is_whitespace() {
            ' '
        } else {
            ch
        };
        if cleaned == ' ' {
            if !prev_ws && !out.is_empty() {
                out.push(' ');
            }
            prev_ws = true;
        } else {
            out.push(cleaned);
            prev_ws = false;
        }
        if out.chars().count() >= max_chars {
            break;
        }
    }
    out.trim().to_string()
}

pub fn render_card(
    decision: &DecisionRecord,
    private_aliases: &BTreeMap<String, String>,
    is_public_repo: bool,
) -> CardResult {
    if decision.verdict != "needs-person" {
        return CardResult {
            ok: false,
            card: None,
            error: Some("not_a_choice_card".to_string()),
        };
    }
    let Some(ask) = decision.ask.as_ref().filter(|a| is_valid_ask(a)) else {
        return CardResult {
            ok: false,
            card: None,
            error: Some("not_a_choice_card".to_string()),
        };
    };

    let goal = sanitize_line(&decision.goal, 120);
    let wants = sanitize_line(&ask.wants, 140);
    let conflict = sanitize_line(&ask.conflict, 160);
    let opt_a = sanitize_line(&ask.options.a, 140);
    let opt_b = sanitize_line(&ask.options.b, 140);
    let opt_c = sanitize_line(&ask.options.c, 140);
    let rec = ask.recommended.trim();
    let rationale = sanitize_line(&ask.rationale, 140);

    let card = format!(
        "[DECIDE] #{issue}: {goal}\n\
         Wants: {wants}\n\
         Conflicts with {conflict}\n\
         A) {opt_a}\n\
         B) {opt_b}\n\
         C) {opt_c}\n\
         Recommended: {rec}. {rationale}\n\
         Reply A, B or C. Until then this issue waits and other work continues.",
        issue = decision.issue,
    );

    if is_public_repo && contains_private_name(&card, private_aliases).is_some() {
        return CardResult {
            ok: false,
            card: None,
            error: Some("private_name_leak".to_string()),
        };
    }

    CardResult {
        ok: true,
        card: Some(card),
        error: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PRD: &str = "# PRD\n- P1. Extend an existing command before adding a verb, flag, file format or config key.\n";

    fn sample_decision(verdict: &str) -> DecisionRecord {
        DecisionRecord {
            schema: TRIAGE_SCHEMA_V2.to_string(),
            issue: 3935,
            decision_key: "sha256:abc".to_string(),
            verdict: verdict.to_string(),
            kind: Some("enhancement".to_string()),
            adapted: false,
            contract_unchanged: false,
            cites: vec![DecisionCitation {
                file: "PRD.md".to_string(),
                clause: "P1".to_string(),
                quote: "Extend an existing command before adding a verb".to_string(),
            }],
            evidence: vec![DecisionEvidence {
                path: "prompts/cli/prove.prompt.md".to_string(),
                finding: "existing surface".to_string(),
            }],
            repro: None,
            goal: "Check PRD coverage".to_string(),
            plan: "Extend pdd lint --ai".to_string(),
            surface_delta: vec![],
            wait_on: vec![],
            target: None,
            parts: vec![],
            ask: None,
        }
    }

    #[test]
    fn exact_quote_passes_and_fabricated_quote_fails() {
        let mut d = sample_decision("ready");
        d.adapted = true;
        let ok = validate_decision(&d, Some(PRD), None, &BTreeMap::new(), true);
        assert!(ok.ok, "{ok:?}");

        d.cites[0].quote = "Invent new subcommands freely".to_string();
        let bad = validate_decision(&d, Some(PRD), None, &BTreeMap::new(), true);
        assert!(!bad.ok);
        assert_eq!(bad.violations[0].code, "invalid_prd_quote");
    }

    #[test]
    fn needs_person_without_quote_or_abc_sets_retry_other_family() {
        let mut d = sample_decision("needs-person");
        d.cites.clear();
        d.ask = Some(DecisionAsk {
            wants: "new config".into(),
            conflict: "unsure".into(),
            options: DecisionAskOptions {
                a: "Add".into(),
                b: "Fold".into(),
                c: "".into(),
            },
            recommended: "B".into(),
            rationale: "Simpler".into(),
        });
        let res = validate_decision(&d, Some(PRD), None, &BTreeMap::new(), false);
        assert!(!res.ok);
        assert!(res.retry_other_family);
        let codes: Vec<&str> = res.violations.iter().map(|v| v.code.as_str()).collect();
        assert!(codes.contains(&"missing_conflict_quote"));
        assert!(codes.contains(&"invalid_choice_options"));
    }

    #[test]
    fn bug_requires_repro_and_retired_label_is_rejected() {
        let mut bug = sample_decision("ready");
        bug.kind = Some("bug".into());
        let bad = validate_decision(&bug, Some(PRD), None, &BTreeMap::new(), false);
        assert!(!bad.ok);
        assert_eq!(bad.violations[0].code, "missing_bug_repro");

        bug.repro = Some("pdd lint panics on empty repo".into());
        let ok = validate_decision(&bug, Some(PRD), None, &BTreeMap::new(), false);
        assert!(ok.ok);

        let retired = sample_decision("paused-design");
        let bad_verdict = validate_decision(&retired, Some(PRD), None, &BTreeMap::new(), false);
        assert!(!bad_verdict.ok);
        assert_eq!(bad_verdict.violations[0].code, "invalid_verdict");
    }

    #[test]
    fn private_name_leak_blocked_on_public_repo_in_decision_and_card() {
        let mut aliases = BTreeMap::new();
        aliases.insert(
            "cloud-platform".into(),
            "example-org/private-service".into(),
        );

        let mut d = sample_decision("needs-person");
        d.goal = "Expose endpoint from example-org/private-service".into();
        d.ask = Some(DecisionAsk {
            wants: "Add billing".into(),
            conflict: "PRD.md P1".into(),
            options: DecisionAskOptions {
                a: "Allow".into(),
                b: "Keep in cloud".into(),
                c: "Close".into(),
            },
            recommended: "B".into(),
            rationale: "Cleaner".into(),
        });
        let res = validate_decision(&d, Some(PRD), None, &aliases, true);
        assert!(!res.ok);
        assert!(res.violations.iter().any(|v| v.code == "private_name_leak"));

        let card = render_card(&d, &aliases, true);
        assert!(!card.ok);
        assert_eq!(card.error.as_deref(), Some("private_name_leak"));

        d.goal = "Check PRD coverage".into();
        let ok_card = render_card(&d, &aliases, true);
        assert!(ok_card.ok);
        let text = ok_card.card.unwrap();
        assert!(text.lines().count() <= 10);
        assert!(text
            .ends_with("Reply A, B or C. Until then this issue waits and other work continues."));
    }
}

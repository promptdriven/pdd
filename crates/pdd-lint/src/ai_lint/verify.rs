// Prompt: prompts/cli/ai-lint.prompt.md

use crate::ai_lint::checklists::{
    AiLintTarget, ChecklistDoc, GraphFacts, LinkedManifest, MAX_AI_LINT_FINDINGS, REVIEW_CHECKLISTS,
};
use pdd_core::workspace::WorkspacePolicy;
use pdd_infra::fs_safe::{read_safe_utf8, write_atomic_private, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::glob_regex::sha256_hex;
use pdd_infra::path::{is_canonical_repo_path, is_secret_path};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

const QUOTE_WINDOW: usize = 10;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuoteVerificationResult {
    pub verified: bool,
    pub matched_line: Option<usize>,
    pub match_kind: Option<String>,
    pub reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedAiFinding {
    pub id: String,
    pub checklist: String,
    pub severity: String,
    pub file: String,
    pub line: usize,
    pub quote: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cross_file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cross_file_line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cross_file_quote: Option<String>,
    pub message: String,
    pub suggestion: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_idea: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DroppedCandidate {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    pub file: String,
    pub line: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cross_file: Option<String>,
    pub checklist: String,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CandidateVerificationSummary {
    pub verified: Vec<VerifiedAiFinding>,
    pub dropped: Vec<DroppedCandidate>,
    pub raw_candidates: usize,
    pub quote_verified: usize,
    pub quote_dropped: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifierDecision {
    pub id: String,
    pub verdict: String,
    #[serde(default)]
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifierApplicationSummary {
    pub kept: Vec<VerifiedAiFinding>,
    pub dropped: Vec<DroppedCandidate>,
    pub verifier_kept: usize,
    pub verifier_dropped: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RankedFindingsSummary {
    pub findings: Vec<VerifiedAiFinding>,
    pub cap7_dropped: usize,
}

pub fn normalize_quote_text(text: &str) -> String {
    let mut cleaned = String::with_capacity(text.len());
    let mut prev_space = true;
    for ch in text.chars() {
        match ch {
            '\u{200B}' | '\u{200C}' | '\u{200D}' | '\u{FEFF}' => continue,
            '\u{2018}' | '\u{2019}' | '\u{201A}' | '\u{201B}' => {
                cleaned.push('\'');
                prev_space = false;
            }
            '\u{201C}' | '\u{201D}' | '\u{201E}' | '\u{201F}' | '\u{00AB}' | '\u{00BB}' => {
                cleaned.push('"');
                prev_space = false;
            }
            '\u{00A0}' | ' ' | '\t' | '\r' | '\n' => {
                if !prev_space {
                    cleaned.push(' ');
                    prev_space = true;
                }
            }
            other => {
                cleaned.push(other);
                prev_space = false;
            }
        }
    }
    cleaned.trim_end().to_string()
}

struct NormalizedSpan {
    line_no: usize,
    end: usize,
}

fn build_normalized_index(
    lines: &[&str],
    start_idx: usize,
    end_idx: usize,
) -> (String, Vec<NormalizedSpan>) {
    let mut joined = String::new();
    let mut spans = Vec::new();
    for (idx, &line) in lines.iter().enumerate().take(end_idx + 1).skip(start_idx) {
        let norm = normalize_quote_text(line);
        if norm.is_empty() {
            continue;
        }
        if !joined.is_empty() {
            joined.push(' ');
        }
        joined.push_str(&norm);
        spans.push(NormalizedSpan {
            line_no: idx + 1,
            end: joined.len(),
        });
    }
    (joined, spans)
}

fn line_for_normalized_offset(spans: &[NormalizedSpan], offset: usize) -> usize {
    for span in spans {
        if offset < span.end {
            return span.line_no;
        }
    }
    spans.last().map(|s| s.line_no).unwrap_or(1)
}

pub fn verify_quote_on_disk(
    real_root: &Path,
    rel_path: &str,
    quote: &str,
    hint_line: usize,
    policy: Option<&WorkspacePolicy>,
    cache: &mut HashMap<String, Option<String>>,
) -> QuoteVerificationResult {
    let trimmed = rel_path.trim();
    let clean_path = trimmed.strip_prefix("./").unwrap_or(trimmed);
    if !is_canonical_repo_path(clean_path)
        || is_secret_path(clean_path)
        || policy.is_some_and(|p| !p.allows(clean_path))
    {
        return QuoteVerificationResult {
            verified: false,
            matched_line: None,
            match_kind: None,
            reason: Some("invalid_path".to_string()),
        };
    }
    let norm_quote = normalize_quote_text(quote);
    if norm_quote.is_empty() {
        return QuoteVerificationResult {
            verified: false,
            matched_line: None,
            match_kind: None,
            reason: Some("empty_quote".to_string()),
        };
    }

    let raw_opt = cache
        .entry(clean_path.to_string())
        .or_insert_with(|| read_safe_utf8(real_root, clean_path, DEFAULT_MAX_FILE_BYTES))
        .clone();
    let Some(raw) = raw_opt else {
        return QuoteVerificationResult {
            verified: false,
            matched_line: None,
            match_kind: None,
            reason: Some("file_unreadable".to_string()),
        };
    };

    let lines: Vec<&str> = raw
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    let total = lines.len();
    if total == 0 {
        return QuoteVerificationResult {
            verified: false,
            matched_line: None,
            match_kind: None,
            reason: Some("quote_not_found".to_string()),
        };
    }
    let clamped_hint = hint_line.clamp(1, total);
    let hint_idx = clamped_hint - 1;
    let allow_short = norm_quote.chars().count() < 4;

    let line_matches = |idx: usize| -> bool {
        let norm_line = normalize_quote_text(lines[idx]);
        if norm_line.is_empty() {
            return false;
        }
        if allow_short {
            norm_line == norm_quote
        } else {
            norm_line.contains(&norm_quote)
        }
    };

    for d in 0..=QUOTE_WINDOW {
        let candidates: Vec<usize> = if d == 0 {
            vec![hint_idx]
        } else {
            let mut v = Vec::new();
            if let Some(prev) = hint_idx.checked_sub(d) {
                v.push(prev);
            }
            if hint_idx + d < total {
                v.push(hint_idx + d);
            }
            v
        };
        for idx in candidates {
            if line_matches(idx) {
                return QuoteVerificationResult {
                    verified: true,
                    matched_line: Some(idx + 1),
                    match_kind: Some(
                        if d == 0 { "exact-line" } else { "shifted-line" }.to_string(),
                    ),
                    reason: None,
                };
            }
        }
    }

    if !allow_short {
        let win_start = hint_idx.saturating_sub(QUOTE_WINDOW);
        let win_end = (hint_idx + QUOTE_WINDOW).min(total - 1);
        let (joined, spans) = build_normalized_index(&lines, win_start, win_end);
        if let Some(at) = joined.find(&norm_quote) {
            return QuoteVerificationResult {
                verified: true,
                matched_line: Some(line_for_normalized_offset(&spans, at)),
                match_kind: Some("window-multiline".to_string()),
                reason: None,
            };
        }
    }

    if allow_short {
        for i in 0..total {
            if line_matches(i) {
                return QuoteVerificationResult {
                    verified: true,
                    matched_line: Some(i + 1),
                    match_kind: Some("full-file".to_string()),
                    reason: None,
                };
            }
        }
        return QuoteVerificationResult {
            verified: false,
            matched_line: None,
            match_kind: None,
            reason: Some("quote_not_found".to_string()),
        };
    }

    let (full_joined, full_spans) = build_normalized_index(&lines, 0, total - 1);
    if let Some(at) = full_joined.find(&norm_quote) {
        return QuoteVerificationResult {
            verified: true,
            matched_line: Some(line_for_normalized_offset(&full_spans, at)),
            match_kind: Some("full-file".to_string()),
            reason: None,
        };
    }

    QuoteVerificationResult {
        verified: false,
        matched_line: None,
        match_kind: None,
        reason: Some("quote_not_found".to_string()),
    }
}

pub fn verify_candidate_findings(
    real_root: &Path,
    candidates: &[Value],
    policy: Option<&WorkspacePolicy>,
    preserve_ids: bool,
) -> CandidateVerificationSummary {
    let mut verified = Vec::new();
    let mut dropped = Vec::new();
    let mut file_cache: HashMap<String, Option<String>> = HashMap::new();
    let mut used_ids: HashSet<String> = HashSet::new();
    let mut next_auto_id = 1usize;

    for raw_item in candidates {
        let Some(obj) = raw_item.as_object() else {
            dropped.push(DroppedCandidate {
                id: None,
                file: String::new(),
                line: 1,
                cross_file: None,
                checklist: "contracts".to_string(),
                reason: "malformed_candidate".to_string(),
            });
            continue;
        };

        let raw_cl = obj
            .get("checklist")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_ascii_lowercase())
            .unwrap_or_default();
        let checklist = match raw_cl.as_str() {
            "contracts" | "contract" | "interfaces" | "architecture" => "contracts",
            "coverage" | "trace" => "coverage",
            "security" | "abuse" => "security",
            other if REVIEW_CHECKLISTS.contains(&other) => other,
            _ => "contracts",
        }
        .to_string();

        let raw_sev = obj
            .get("severity")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_ascii_lowercase())
            .unwrap_or_default();
        let severity = if matches!(raw_sev.as_str(), "high" | "medium" | "low") {
            raw_sev
        } else {
            "medium".to_string()
        };

        let file = obj
            .get("file")
            .and_then(Value::as_str)
            .map(|s| s.trim().strip_prefix("./").unwrap_or(s.trim()).to_string())
            .unwrap_or_default();
        let line = obj
            .get("line")
            .and_then(Value::as_u64)
            .filter(|&n| n >= 1)
            .map(|n| n as usize)
            .unwrap_or(1);
        let quote = obj
            .get("quote")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_string())
            .unwrap_or_default();
        let message = obj
            .get("message")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_string())
            .unwrap_or_default();
        let suggestion = obj
            .get("suggestion")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_string())
            .unwrap_or_default();
        let cross_file = obj
            .get("cross_file")
            .and_then(Value::as_str)
            .map(|s| s.trim().strip_prefix("./").unwrap_or(s.trim()))
            .filter(|s| !s.is_empty())
            .map(String::from);
        let cross_line = obj
            .get("cross_file_line")
            .and_then(Value::as_u64)
            .filter(|&n| n >= 1)
            .map(|n| n as usize)
            .unwrap_or(1);
        let cross_quote = obj
            .get("cross_file_quote")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from);
        let test_idea = obj
            .get("test_idea")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from);

        if file.is_empty() || quote.is_empty() || message.is_empty() {
            dropped.push(DroppedCandidate {
                id: None,
                file,
                line,
                cross_file: None,
                checklist,
                reason: "missing_required_fields".to_string(),
            });
            continue;
        }

        let primary = verify_quote_on_disk(real_root, &file, &quote, line, policy, &mut file_cache);
        if !primary.verified {
            dropped.push(DroppedCandidate {
                id: None,
                file,
                line,
                cross_file: None,
                checklist,
                reason: primary
                    .reason
                    .unwrap_or_else(|| "quote_not_found".to_string()),
            });
            continue;
        }
        let matched_line = primary.matched_line.unwrap_or(line);

        // `architecture` findings may name a missing link or an unmodeled prompt, so the second
        // quote is optional: kept when it verifies, left out when it does not.
        let cross_optional = file.ends_with("architecture.md");
        let needs_cross = !cross_optional && (cross_file.is_some() || cross_quote.is_some());
        let mut verified_cross_line = None;
        let mut optional_cross_ok = false;
        if cross_optional {
            if let (Some(cf), Some(cq)) = (cross_file.as_deref(), cross_quote.as_deref()) {
                if cf != file {
                    let res = verify_quote_on_disk(
                        real_root,
                        cf,
                        cq,
                        cross_line,
                        policy,
                        &mut file_cache,
                    );
                    optional_cross_ok = res.verified;
                    verified_cross_line = res.matched_line.filter(|_| res.verified);
                }
            }
        }
        let keep_cross = needs_cross || optional_cross_ok;
        if needs_cross {
            let (Some(cf), Some(cq)) = (cross_file.as_deref(), cross_quote.as_deref()) else {
                dropped.push(DroppedCandidate {
                    id: None,
                    file,
                    line: matched_line,
                    cross_file: cross_file.clone(),
                    checklist,
                    reason: "missing_cross_file_quote".to_string(),
                });
                continue;
            };
            if cf == file {
                dropped.push(DroppedCandidate {
                    id: None,
                    file,
                    line: matched_line,
                    cross_file: Some(cf.to_string()),
                    checklist,
                    reason: "same_cross_file".to_string(),
                });
                continue;
            }
            let cross_res =
                verify_quote_on_disk(real_root, cf, cq, cross_line, policy, &mut file_cache);
            if !cross_res.verified {
                dropped.push(DroppedCandidate {
                    id: None,
                    file,
                    line: matched_line,
                    cross_file: Some(cf.to_string()),
                    checklist,
                    reason: format!(
                        "cross_{}",
                        cross_res
                            .reason
                            .unwrap_or_else(|| "quote_not_found".to_string())
                    ),
                });
                continue;
            }
            verified_cross_line = cross_res.matched_line;
        }

        let raw_id = if preserve_ids {
            obj.get("id")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
        } else {
            None
        };
        let assigned_id = if let Some(id) = raw_id.filter(|id| !used_ids.contains(*id)) {
            id.to_string()
        } else {
            loop {
                let cand = format!("C{next_auto_id}");
                next_auto_id += 1;
                if !used_ids.contains(&cand) {
                    break cand;
                }
            }
        };
        used_ids.insert(assigned_id.clone());

        verified.push(VerifiedAiFinding {
            id: assigned_id,
            checklist,
            severity,
            file,
            line: matched_line,
            quote,
            cross_file: cross_file.filter(|_| keep_cross),
            cross_file_line: verified_cross_line,
            cross_file_quote: cross_quote.filter(|_| keep_cross),
            message,
            suggestion: if suggestion.is_empty() {
                "Update the prompt or Story to resolve the quoted issue.".to_string()
            } else {
                suggestion
            },
            test_idea,
        });
    }

    let quote_verified = verified.len();
    let quote_dropped = dropped.len();
    CandidateVerificationSummary {
        verified,
        dropped,
        raw_candidates: candidates.len(),
        quote_verified,
        quote_dropped,
    }
}

/// Step 5 Adaptive Gate (`should_run_second_eyes_verifier`):
/// - `single` mode or 0 verified findings -> false
/// - explicit `verify_min_override >= 1` -> `verified.len() >= n`
/// - `>= 2` verified findings -> true
/// - 1 verified finding -> skip ONLY when `severity == "high"` and `checklist != "design"`
pub fn should_run_second_eyes_verifier(
    verified: &[VerifiedAiFinding],
    mode: &str,
    verify_min_override: Option<usize>,
) -> bool {
    if mode == "single" || verified.is_empty() {
        return false;
    }
    if let Some(n) = verify_min_override.filter(|&n| n >= 1) {
        return verified.len() >= n;
    }
    if verified.len() >= 2 {
        return true;
    }
    let only = &verified[0];
    !(only.severity == "high" && only.checklist != "design")
}

pub fn apply_verifier_decisions(
    candidates: &[VerifiedAiFinding],
    decisions: &[VerifierDecision],
) -> VerifierApplicationSummary {
    let mut by_id: HashMap<&str, (&str, &str)> = HashMap::new();
    for d in decisions {
        let id = d.id.trim();
        let v = d.verdict.trim();
        if !id.is_empty() && (v.eq_ignore_ascii_case("keep") || v.eq_ignore_ascii_case("drop")) {
            by_id.insert(id, (v, d.reason.trim()));
        }
    }

    let mut kept = Vec::new();
    let mut dropped = Vec::new();
    for cand in candidates {
        if let Some((verdict, reason)) = by_id.get(cand.id.as_str()) {
            if verdict.eq_ignore_ascii_case("drop") {
                dropped.push(DroppedCandidate {
                    id: Some(cand.id.clone()),
                    file: cand.file.clone(),
                    line: cand.line,
                    cross_file: cand.cross_file.clone(),
                    checklist: cand.checklist.clone(),
                    reason: if reason.is_empty() {
                        "dropped by verifier".to_string()
                    } else {
                        (*reason).to_string()
                    },
                });
                continue;
            }
        }
        kept.push(cand.clone());
    }
    let verifier_kept = kept.len();
    let verifier_dropped = dropped.len();
    VerifierApplicationSummary {
        kept,
        dropped,
        verifier_kept,
        verifier_dropped,
    }
}

fn severity_rank(sev: &str) -> u8 {
    match sev {
        "high" => 0,
        "medium" => 1,
        "low" => 2,
        _ => 9,
    }
}

fn checklist_rank(cl: &str) -> u8 {
    match cl {
        "security" => 0,
        "contracts" => 1,
        "coverage" => 2,
        _ => 9,
    }
}

pub fn rank_and_cap_findings(
    findings: &[VerifiedAiFinding],
    max_findings: usize,
) -> RankedFindingsSummary {
    let cap = if max_findings == 0 {
        MAX_AI_LINT_FINDINGS
    } else {
        max_findings
    };
    let mut seen: HashSet<String> = HashSet::new();
    let mut deduped: Vec<(usize, VerifiedAiFinding)> = Vec::new();
    for (idx, f) in findings.iter().enumerate() {
        let q_prefix: String = normalize_quote_text(&f.quote).chars().take(80).collect();
        let m_prefix: String = normalize_quote_text(&f.message).chars().take(80).collect();
        let key = format!(
            "{}:{}:{}:{q_prefix}:{m_prefix}",
            f.file, f.line, f.checklist
        );
        if seen.insert(key) {
            deduped.push((idx, f.clone()));
        }
    }
    deduped.sort_by(|(idx_a, a), (idx_b, b)| {
        severity_rank(&a.severity)
            .cmp(&severity_rank(&b.severity))
            .then_with(|| checklist_rank(&a.checklist).cmp(&checklist_rank(&b.checklist)))
            .then_with(|| idx_a.cmp(idx_b))
    });
    let total = deduped.len();
    let capped: Vec<VerifiedAiFinding> = deduped.into_iter().take(cap).map(|(_, f)| f).collect();
    let cap7_dropped = total.saturating_sub(capped.len());
    RankedFindingsSummary {
        findings: capped,
        cap7_dropped,
    }
}

// Earlier cache entries may have been written after applying a caller's cap.
pub const AI_LINT_CACHE_SCHEMA: &str = "pdd.ai-lint-cache.v4";

#[allow(clippy::too_many_arguments)]
pub fn compute_ai_lint_cache_key(
    real_root: &Path,
    mode: &str,
    provider: &str,
    model: Option<&str>,
    verify_min: Option<usize>,
    review_scope: Option<&Value>,
    checklist_docs: &[ChecklistDoc],
    targets: &[AiLintTarget],
    manifest: &LinkedManifest,
    graph_facts: &GraphFacts,
) -> String {
    compute_ai_lint_cache_key_with_delta(
        real_root,
        mode,
        provider,
        model,
        verify_min,
        review_scope,
        checklist_docs,
        targets,
        manifest,
        graph_facts,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn compute_ai_lint_cache_key_with_delta(
    real_root: &Path,
    mode: &str,
    provider: &str,
    model: Option<&str>,
    verify_min: Option<usize>,
    review_scope: Option<&Value>,
    checklist_docs: &[ChecklistDoc],
    targets: &[AiLintTarget],
    manifest: &LinkedManifest,
    graph_facts: &GraphFacts,
    security_delta: Option<&str>,
) -> String {
    let mut target_hashes: Vec<Value> = targets
        .iter()
        .map(|t| {
            json!({
                "path": t.path,
                "sha256": sha256_hex(t.raw.as_bytes()),
                "is_new": t.is_new,
            })
        })
        .collect();
    target_hashes.sort_by(|a, b| a["path"].as_str().cmp(&b["path"].as_str()));

    let mut linked_hashes: Vec<Value> = manifest
        .all_linked
        .iter()
        .map(|rel| {
            let sha = match read_safe_utf8(real_root, rel, DEFAULT_MAX_FILE_BYTES) {
                Some(raw) => sha256_hex(raw.as_bytes()),
                None => "unreadable".to_string(),
            };
            json!({ "path": rel, "sha256": sha })
        })
        .collect();
    linked_hashes.sort_by(|a, b| a["path"].as_str().cmp(&b["path"].as_str()));

    let mut cl_hashes: Vec<Value> = checklist_docs
        .iter()
        .map(|c| json!({ "name": c.name(), "sha256": c.sha256() }))
        .collect();
    cl_hashes.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));

    let security_delta_sha = security_delta
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| sha256_hex(s.as_bytes()));

    let payload = json!({
        "cache_schema": AI_LINT_CACHE_SCHEMA,
        "mode": mode,
        "provider": provider,
        "model": model.unwrap_or(""),
        "verify_min": verify_min,
        "review_scope": review_scope,
        "checklists": cl_hashes,
        "targets": target_hashes,
        "linked_manifest": linked_hashes,
        "graph_facts": graph_facts,
        "security_delta_sha256": security_delta_sha,
    });
    sha256_hex(payload.to_string().as_bytes())
}

pub fn resolve_ai_lint_cache_dir(
    env: &std::collections::BTreeMap<String, String>,
) -> Option<PathBuf> {
    if let Some(d) = env
        .get("PDD_CACHE_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(d).join("lint"));
    }
    if let Some(d) = env
        .get("XDG_CACHE_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(d).join("pdd").join("lint"));
    }
    if let Some(d) = env
        .get("PDD_STATE_DIR")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(d).join("cache").join("lint"));
    }
    if let Some(home) = env.get("HOME").map(|s| s.trim()).filter(|s| !s.is_empty()) {
        return Some(PathBuf::from(home).join(".cache").join("pdd").join("lint"));
    }
    None
}

fn safe_cache_path(cache_dir: &Path, cache_key: &str) -> Option<PathBuf> {
    if cache_key.len() != 64
        || !cache_key
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return None;
    }
    if let Ok(meta) = fs::symlink_metadata(cache_dir) {
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            return None;
        }
    }
    let file_path = cache_dir.join(format!("{cache_key}.json"));
    if let Ok(meta) = fs::symlink_metadata(&file_path) {
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return None;
        }
    }
    Some(file_path)
}

pub fn read_ai_lint_cache(cache_dir: &Path, cache_key: &str) -> Option<Value> {
    let path = safe_cache_path(cache_dir, cache_key)?;
    let raw = fs::read_to_string(path).ok()?;
    let parsed: Value = serde_json::from_str(&raw).ok()?;
    if parsed.get("cache_schema").and_then(Value::as_str) == Some(AI_LINT_CACHE_SCHEMA)
        && parsed.get("cache_key").and_then(Value::as_str) == Some(cache_key)
    {
        Some(parsed)
    } else {
        None
    }
}

pub fn write_ai_lint_cache(cache_dir: &Path, cache_key: &str, record: &Value) -> bool {
    let Some(path) = safe_cache_path(cache_dir, cache_key) else {
        return false;
    };
    let encoded = serde_json::to_string_pretty(record).unwrap_or_default();
    write_atomic_private(&path, encoded.as_bytes(), 0o700, 0o600).is_ok()
}

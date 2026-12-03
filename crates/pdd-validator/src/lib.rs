//! Structured validation evidence capture (`src/validation-evidence.mjs`) and
//! PR approval evidence verification (`src/approval-evidence.mjs`) for PDD 0.1.57.

use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::redact::redact_secrets;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const VALIDATION_EVIDENCE_SCHEMA: &str = "pdd.validation-evidence.v1";
pub const APPROVAL_EVIDENCE_SCHEMA: &str = "pdd.approval-evidence.v1";

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ValidationCheckRecord {
    pub name: String,
    pub status: String,
    pub exit_code: Option<i32>,
    pub command: Option<String>,
    pub summary: String,
    pub at: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ValidationEvidenceDoc {
    schema: String,
    repo: String,
    issue: Option<u64>,
    pr: Option<u64>,
    head: String,
    base: String,
    prompt_changed: bool,
    checks: Vec<ValidationCheckRecord>,
    verdict: String,
    recorded_at: String,
}

fn compute_validation_verdict(checks: &[ValidationCheckRecord]) -> String {
    let any_fail = checks
        .iter()
        .any(|c| matches!(c.status.as_str(), "fail" | "failed" | "error"));
    let all_pass = !checks.is_empty()
        && checks
            .iter()
            .all(|c| matches!(c.status.as_str(), "pass" | "passed" | "not-applicable"));
    if any_fail {
        "fail"
    } else if all_pass {
        "pass"
    } else {
        "incomplete"
    }
    .to_string()
}

impl ValidationEvidenceDoc {
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        repo: &str,
        issue: Option<u64>,
        pr: Option<u64>,
        head: &str,
        base: &str,
        prompt_changed: bool,
        checks: Vec<ValidationCheckRecord>,
        recorded_at: &str,
    ) -> Self {
        let sanitized_checks: Vec<ValidationCheckRecord> = checks
            .into_iter()
            .map(|mut c| {
                c.summary = redact_secrets(&c.summary, &[]);
                if let Some(cmd) = c.command {
                    c.command = Some(redact_secrets(&cmd, &[]));
                }
                c
            })
            .collect();
        let verdict = compute_validation_verdict(&sanitized_checks);
        Self {
            schema: VALIDATION_EVIDENCE_SCHEMA.to_string(),
            repo: repo.to_string(),
            issue,
            pr,
            head: head.to_string(),
            base: base.to_string(),
            prompt_changed,
            checks: sanitized_checks,
            verdict,
            recorded_at: recorded_at.to_string(),
        }
    }

    pub fn verdict(&self) -> &str {
        &self.verdict
    }

    pub fn checks(&self) -> &[ValidationCheckRecord] {
        &self.checks
    }

    pub fn head(&self) -> &str {
        &self.head
    }

    pub fn prompt_changed(&self) -> bool {
        self.prompt_changed
    }

    pub fn save_to(&self, path: &Path) -> Result<(), String> {
        let encoded = serde_json::to_string_pretty(self)
            .map_err(|e| format!("serialize validation evidence: {e}"))?;
        write_atomic_private(path, format!("{encoded}\n").as_bytes(), 0o700, 0o600)
    }

    pub fn load_from(path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(path).map_err(|e| format!("read validation evidence: {e}"))?;
        let doc: Self =
            serde_json::from_str(&raw).map_err(|e| format!("parse validation evidence: {e}"))?;
        if doc.schema != VALIDATION_EVIDENCE_SCHEMA {
            return Err(format!(
                "unexpected validation evidence schema {}",
                doc.schema
            ));
        }
        Ok(doc)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ApprovalReviewRecord {
    pub author: String,
    pub state: String,
    pub commit_id: String,
    pub submitted_at: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ApprovalEvidenceVerdict {
    schema: String,
    approved: bool,
    approvers: Vec<String>,
    stale_approvers: Vec<String>,
    blocking_reviewers: Vec<String>,
    reasons: Vec<String>,
}

impl ApprovalEvidenceVerdict {
    pub fn approved(&self) -> bool {
        self.approved
    }

    pub fn approvers(&self) -> &[String] {
        &self.approvers
    }

    pub fn stale_approvers(&self) -> &[String] {
        &self.stale_approvers
    }

    pub fn blocking_reviewers(&self) -> &[String] {
        &self.blocking_reviewers
    }

    pub fn reasons(&self) -> &[String] {
        &self.reasons
    }

    pub fn to_json(&self) -> Value {
        serde_json::to_value(self).unwrap_or_else(|_| json!({}))
    }
}

fn collapse_latest_trusted_reviews<'a>(
    reviews: &'a [ApprovalReviewRecord],
    author_low: &str,
    trusted: &BTreeSet<String>,
) -> BTreeMap<String, &'a ApprovalReviewRecord> {
    let mut latest: BTreeMap<String, &'a ApprovalReviewRecord> = BTreeMap::new();
    for rev in reviews {
        let state = rev.state.trim().to_ascii_uppercase();
        if !matches!(
            state.as_str(),
            "APPROVED" | "CHANGES_REQUESTED" | "DISMISSED"
        ) {
            continue;
        }
        let who = rev.author.trim().to_ascii_lowercase();
        if who.is_empty() || who == author_low {
            continue;
        }
        if !trusted.is_empty() && !trusted.contains(&who) {
            continue;
        }
        latest
            .entry(who)
            .and_modify(|prev| {
                if rev.submitted_at >= prev.submitted_at {
                    *prev = rev;
                }
            })
            .or_insert(rev);
    }
    latest
}

/// Verify PR approval evidence against the exact candidate head SHA and trusted reviewer set.
pub fn evaluate_approval_evidence(
    head_sha: &str,
    pr_author: &str,
    trusted_reviewers: &[String],
    reviews: &[ApprovalReviewRecord],
    min_approvals: usize,
) -> ApprovalEvidenceVerdict {
    let trusted: BTreeSet<String> = trusted_reviewers
        .iter()
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let author_low = pr_author.trim().to_ascii_lowercase();
    let head_low = head_sha.trim().to_ascii_lowercase();
    let latest_by_reviewer = collapse_latest_trusted_reviews(reviews, &author_low, &trusted);

    let mut approvers = Vec::new();
    let mut stale_approvers = Vec::new();
    let mut blocking_reviewers = Vec::new();
    for (who, rev) in latest_by_reviewer {
        match rev.state.trim().to_ascii_uppercase().as_str() {
            "APPROVED" => {
                if !head_low.is_empty() && rev.commit_id.trim().to_ascii_lowercase() == head_low {
                    approvers.push(who);
                } else {
                    stale_approvers.push(who);
                }
            }
            "CHANGES_REQUESTED" => blocking_reviewers.push(who),
            _ => {}
        }
    }

    let mut reasons = Vec::new();
    if !blocking_reviewers.is_empty() {
        reasons.push(format!(
            "Changes requested by trusted reviewer(s): {}",
            blocking_reviewers.join(", ")
        ));
    }
    let required = min_approvals.max(1);
    if approvers.len() < required {
        reasons.push(format!(
            "Need at least {required} fresh trusted approval(s) on head {head_low} (found {}, stale {})",
            approvers.len(),
            stale_approvers.len()
        ));
    }

    ApprovalEvidenceVerdict {
        schema: APPROVAL_EVIDENCE_SCHEMA.to_string(),
        approved: reasons.is_empty(),
        approvers,
        stale_approvers,
        blocking_reviewers,
        reasons,
    }
}

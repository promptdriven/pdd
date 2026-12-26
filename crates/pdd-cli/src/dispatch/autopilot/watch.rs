// Prompt: prompts/cli/autopilot-watch.prompt.md

//! Pure level-triggered reconciler for `pdd autopilot watch`:
//! settles leases, computes base-SHA-free decision keys, and plans bounded
//! finish-first actions while guaranteeing every open issue lands in exactly one state.

use super::decision::DecisionRecord;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub const LEASE_SCHEMA_V1: &str = "pdd.autopilot.lease.v1";
pub const MAX_LEASE_ATTEMPTS: u32 = 3;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct LeaseRecord {
    pub schema: String,
    pub unit: String,
    pub issues: Vec<u64>,
    pub phase: String,
    pub attempt: u32,
    pub decision_key: String,
    pub branch: String,
    pub worktree: String,
    pub started_at: String,
    pub deadline: String,
    pub exit_record: String,
    #[serde(default)]
    pub locked: bool,
    #[serde(default)]
    pub has_exit_record: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct LeaseSettlement {
    pub state: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub next_attempt: Option<u32>,
    pub should_park: bool,
}

pub fn settle_lease(lease: &LeaseRecord) -> LeaseSettlement {
    if lease.locked {
        LeaseSettlement {
            state: "running".to_string(),
            next_attempt: None,
            should_park: false,
        }
    } else if lease.has_exit_record {
        LeaseSettlement {
            state: "exited".to_string(),
            next_attempt: None,
            should_park: false,
        }
    } else if lease.attempt < MAX_LEASE_ATTEMPTS {
        LeaseSettlement {
            state: "crashed".to_string(),
            next_attempt: Some(lease.attempt + 1),
            should_park: false,
        }
    } else {
        LeaseSettlement {
            state: "parked".to_string(),
            next_attempt: None,
            should_park: true,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DecisionKeyInput {
    pub title: String,
    pub body: String,
    pub state: String,
    pub labels: Vec<String>,
    pub trusted_comments: Vec<String>,
    pub dependency_states: BTreeMap<String, String>,
    pub prd_blob_sha: String,
    pub triage_blob_sha: String,
    pub prompt_version: String,
    #[serde(default)]
    pub base_short_sha: Option<String>,
    #[serde(default)]
    pub updated_at: Option<String>,
    #[serde(default)]
    pub autopilot_comments: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DecisionKeyOutput {
    pub decision_key: String,
    pub canonical_input: String,
    pub ignored_volatile_fields: Vec<String>,
}

pub fn compute_decision_key(input: &DecisionKeyInput) -> DecisionKeyOutput {
    let mut labels = input.labels.clone();
    labels.sort();
    labels.dedup();

    // Exact deterministic key order (alphabetical): excludes base_short_sha, updated_at, autopilot_comments!
    let mut map = serde_json::Map::new();
    map.insert(
        "body".to_string(),
        serde_json::Value::String(input.body.clone()),
    );
    map.insert(
        "dependency_states".to_string(),
        serde_json::to_value(&input.dependency_states)
            .unwrap_or(serde_json::Value::Object(Default::default())),
    );
    map.insert(
        "labels".to_string(),
        serde_json::to_value(&labels).unwrap_or(serde_json::Value::Array(vec![])),
    );
    map.insert(
        "prd_blob_sha".to_string(),
        serde_json::Value::String(input.prd_blob_sha.clone()),
    );
    map.insert(
        "prompt_version".to_string(),
        serde_json::Value::String(input.prompt_version.clone()),
    );
    map.insert(
        "state".to_string(),
        serde_json::Value::String(input.state.clone()),
    );
    map.insert(
        "title".to_string(),
        serde_json::Value::String(input.title.clone()),
    );
    map.insert(
        "triage_blob_sha".to_string(),
        serde_json::Value::String(input.triage_blob_sha.clone()),
    );
    map.insert(
        "trusted_comments".to_string(),
        serde_json::to_value(&input.trusted_comments).unwrap_or(serde_json::Value::Array(vec![])),
    );

    let canonical_input =
        serde_json::to_string(&serde_json::Value::Object(map)).unwrap_or_else(|_| "{}".to_string());
    let mut hasher = Sha256::new();
    hasher.update(canonical_input.as_bytes());
    let digest = hex::encode(hasher.finalize());

    DecisionKeyOutput {
        decision_key: format!("sha256:{digest}"),
        canonical_input,
        ignored_volatile_fields: vec![
            "base_short_sha".to_string(),
            "updated_at".to_string(),
            "autopilot_comments".to_string(),
        ],
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WatchIssue {
    pub number: u64,
    pub decision_key: String,
    #[serde(default)]
    pub has_open_pr: bool,
    #[serde(default = "default_true")]
    pub build_authorized: bool,
    #[serde(default)]
    pub assignee: Option<String>,
    #[serde(default)]
    pub wait_on: Vec<String>,
    #[serde(default)]
    pub card_posted: bool,
    #[serde(default)]
    pub routed_posted: bool,
    #[serde(default)]
    pub settled_posted: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WatchPr {
    pub number: u64,
    #[serde(default)]
    pub issue: Option<u64>,
    pub branch: String,
    pub head_sha: String,
    #[serde(default)]
    pub draft: bool,
    pub ci_state: String,
    #[serde(default = "default_true")]
    pub mergeable: bool,
    #[serde(default)]
    pub reviewed_sha: Option<String>,
    #[serde(default)]
    pub repair_rounds: usize,
    #[serde(default)]
    pub protected_modified: bool,
    #[serde(default)]
    pub receipt_valid: bool,
}

fn default_true() -> bool {
    true
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WatchSnapshot {
    pub base_ref: String,
    #[serde(default)]
    pub prd_blob_sha: String,
    #[serde(default)]
    pub triage_blob_sha: String,
    #[serde(default)]
    pub issues: Vec<WatchIssue>,
    #[serde(default)]
    pub pull_requests: Vec<WatchPr>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WatchPolicy {
    pub ok: bool,
    pub mode: String,
    pub code_space: String,
    pub max_concurrent: usize,
    #[serde(default)]
    pub draft_pr_only: bool,
    #[serde(default = "default_repair_rounds")]
    pub max_repair_rounds: usize,
    #[serde(default)]
    pub max_turns: Option<usize>,
    #[serde(default)]
    pub max_cost_usd: Option<f64>,
    #[serde(default)]
    pub timeout_minutes: Option<usize>,
}

fn default_repair_rounds() -> usize {
    2
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct HostState {
    #[serde(default)]
    pub hosted_access_ineligible: bool,
    #[serde(default)]
    pub breaker_card_posted: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WatchAction {
    pub kind: String,
    pub unit: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub issue: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pr: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub attempt: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub draft_only: Option<bool>,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WaitingEntry {
    pub unit: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub issue: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pr: Option<u64>,
    pub state: String,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct TickSummary {
    pub total_open_issues: usize,
    pub acting: usize,
    pub waiting: usize,
    pub running: usize,
    pub settled: usize,
    pub parked: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct TickPlan {
    pub actions: Vec<WatchAction>,
    pub waiting: Vec<WaitingEntry>,
    pub summary: TickSummary,
    pub breaker_card: Option<String>,
}

pub fn plan_tick(
    snapshot: &WatchSnapshot,
    leases: &[LeaseRecord],
    decisions: &[DecisionRecord],
    policy: &WatchPolicy,
    slots: usize,
    host_state: &HostState,
) -> TickPlan {
    let total_open_issues = snapshot.issues.len();

    // 1. Fail closed on invalid policy
    if !policy.ok {
        let mut waiting = Vec::with_capacity(total_open_issues);
        for issue in &snapshot.issues {
            waiting.push(WaitingEntry {
                unit: issue.number.to_string(),
                issue: Some(issue.number),
                pr: None,
                state: "waiting".to_string(),
                reason: "invalid_policy".to_string(),
            });
        }
        return TickPlan {
            actions: Vec::new(),
            waiting,
            summary: TickSummary {
                total_open_issues,
                acting: 0,
                waiting: total_open_issues,
                running: 0,
                settled: 0,
                parked: 0,
            },
            breaker_card: None,
        };
    }

    // 2. Settle leases
    let mut running_count = 0usize;
    let mut running_issues = BTreeSet::new();
    let mut running_prs = BTreeSet::new();
    let mut crashed_by_issue: BTreeMap<u64, (&LeaseRecord, u32)> = BTreeMap::new();
    let mut parked_issues = BTreeSet::new();

    for lease in leases {
        let settled = settle_lease(lease);
        match settled.state.as_str() {
            "running" => {
                running_count += 1;
                for &iss in &lease.issues {
                    running_issues.insert(iss);
                }
                if let Some(pr_str) = lease.unit.strip_prefix("pr-") {
                    if let Ok(pr_num) = pr_str.parse::<u64>() {
                        running_prs.insert(pr_num);
                    }
                }
            }
            "crashed" => {
                let next_attempt = settled.next_attempt.unwrap_or(lease.attempt + 1);
                if let Some(&iss) = lease.issues.first() {
                    crashed_by_issue.insert(iss, (lease, next_attempt));
                }
            }
            "parked" => {
                for &iss in &lease.issues {
                    let key_still_matches = lease.decision_key.is_empty()
                        || snapshot
                            .issues
                            .iter()
                            .find(|i| i.number == iss)
                            .is_none_or(|i| i.decision_key == lease.decision_key);
                    if key_still_matches {
                        parked_issues.insert(iss);
                    }
                }
            }
            _ => {}
        }
    }

    let cap = slots.min(policy.max_concurrent);
    let free_slots = cap.saturating_sub(running_count);
    let draft_only_effective = policy.draft_pr_only || policy.mode != "auto";

    let decision_by_issue: BTreeMap<u64, &DecisionRecord> =
        decisions.iter().map(|d| (d.issue, d)).collect();

    // 3. Hosted breaker card
    let breaker_card = if host_state.hosted_access_ineligible && !host_state.breaker_card_posted {
        Some(
            "[BREAKER] Hosted Prompt Interpreter returned access_ineligible; hosted-dependent work is paused while unchanged-contract bugs continue."
                .to_string(),
        )
    } else {
        None
    };

    // Candidate buckets in strict finish-first priority order:
    // (priority_rank, tie_breaker_id, action)
    let mut candidates: Vec<(u8, u64, WatchAction)> = Vec::new();
    let mut waiting: Vec<WaitingEntry> = Vec::new();

    // Priority 1 (ship), 2 (repair), 3 (review) for open PRs
    for pr in &snapshot.pull_requests {
        // Prevent overlapping PR and issue workers on the same branch!
        if running_prs.contains(&pr.number)
            || pr.issue.is_some_and(|iss| running_issues.contains(&iss))
        {
            waiting.push(WaitingEntry {
                unit: format!("pr-{}", pr.number),
                issue: pr.issue,
                pr: Some(pr.number),
                state: "running".to_string(),
                reason: "live_lease".to_string(),
            });
            continue;
        }

        let reviewed_current = pr
            .reviewed_sha
            .as_deref()
            .is_some_and(|sha| !sha.is_empty() && sha.eq_ignore_ascii_case(&pr.head_sha));

        if pr.protected_modified {
            waiting.push(WaitingEntry {
                unit: format!("pr-{}", pr.number),
                issue: pr.issue,
                pr: Some(pr.number),
                state: "waiting".to_string(),
                reason: "protected_path_hold".to_string(),
            });
            continue;
        }
        if pr.ci_state == "green" && pr.mergeable && reviewed_current && pr.receipt_valid {
            let reason = if draft_only_effective {
                "ship_card_only"
            } else {
                "green_reviewed_pr"
            };
            candidates.push((
                1,
                pr.number,
                WatchAction {
                    kind: "ship".to_string(),
                    unit: format!("pr-{}", pr.number),
                    issue: pr.issue,
                    pr: Some(pr.number),
                    attempt: None,
                    draft_only: Some(draft_only_effective),
                    reason: reason.to_string(),
                },
            ));
        } else if pr.ci_state == "red" || !pr.mergeable || (reviewed_current && !pr.receipt_valid) {
            if pr.repair_rounds < policy.max_repair_rounds {
                if !host_state.hosted_access_ineligible {
                    candidates.push((
                        2,
                        pr.number,
                        WatchAction {
                            kind: "repair".to_string(),
                            unit: format!("pr-{}", pr.number),
                            issue: pr.issue,
                            pr: Some(pr.number),
                            attempt: None,
                            draft_only: Some(draft_only_effective),
                            reason: "red_or_conflicted_pr".to_string(),
                        },
                    ));
                } else {
                    waiting.push(WaitingEntry {
                        unit: format!("pr-{}", pr.number),
                        issue: pr.issue,
                        pr: Some(pr.number),
                        state: "paused-hosted".to_string(),
                        reason: "hosted_access_ineligible".to_string(),
                    });
                }
            } else {
                waiting.push(WaitingEntry {
                    unit: format!("pr-{}", pr.number),
                    issue: pr.issue,
                    pr: Some(pr.number),
                    state: "parked".to_string(),
                    reason: "max_repair_rounds_exhausted".to_string(),
                });
            }
        } else if pr.ci_state == "green" && pr.mergeable && !reviewed_current {
            if !host_state.hosted_access_ineligible {
                candidates.push((
                    3,
                    pr.number,
                    WatchAction {
                        kind: "review".to_string(),
                        unit: format!("pr-{}", pr.number),
                        issue: pr.issue,
                        pr: Some(pr.number),
                        attempt: None,
                        draft_only: Some(draft_only_effective),
                        reason: "unreviewed_green_pr".to_string(),
                    },
                ));
            } else {
                waiting.push(WaitingEntry {
                    unit: format!("pr-{}", pr.number),
                    issue: pr.issue,
                    pr: Some(pr.number),
                    state: "paused-hosted".to_string(),
                    reason: "hosted_access_ineligible".to_string(),
                });
            }
        }
    }

    // Track exact state for every open issue in snapshot.issues (dedup by number for safety)
    let mut issue_state_map: BTreeMap<u64, String> = BTreeMap::new();
    let mut sorted_issues: Vec<&WatchIssue> = snapshot.issues.iter().collect();
    sorted_issues.sort_by_key(|i| i.number);

    for issue in sorted_issues {
        let num = issue.number;
        if running_issues.contains(&num) {
            waiting.push(WaitingEntry {
                unit: num.to_string(),
                issue: Some(num),
                pr: None,
                state: "running".to_string(),
                reason: "live_lease".to_string(),
            });
            issue_state_map.insert(num, "running".to_string());
            continue;
        }
        if parked_issues.contains(&num) {
            waiting.push(WaitingEntry {
                unit: num.to_string(),
                issue: Some(num),
                pr: None,
                state: "parked".to_string(),
                reason: "max_attempts_exhausted".to_string(),
            });
            issue_state_map.insert(num, "parked".to_string());
            continue;
        }

        // Deterministic step 0: an open PR always takes ownership of this branch (prevents PR + resume overlap!)
        if issue.has_open_pr {
            waiting.push(WaitingEntry {
                unit: num.to_string(),
                issue: Some(num),
                pr: None,
                state: "waiting".to_string(),
                reason: "has_open_pr".to_string(),
            });
            issue_state_map.insert(num, "waiting".to_string());
            continue;
        }

        // Priority 4: Crashed lease resume
        if let Some((lease, next_attempt)) = crashed_by_issue.get(&num) {
            let matching_dec = decision_by_issue
                .get(&num)
                .copied()
                .filter(|d| d.decision_key == issue.decision_key);
            if !issue.build_authorized {
                waiting.push(WaitingEntry {
                    unit: num.to_string(),
                    issue: Some(num),
                    pr: None,
                    state: "waiting".to_string(),
                    reason: "awaiting_maintainer_approval".to_string(),
                });
                issue_state_map.insert(num, "waiting".to_string());
                continue;
            }
            let allowed_under_breaker = !host_state.hosted_access_ineligible
                || matching_dec
                    .is_some_and(|d| d.kind.as_deref() == Some("bug") && d.contract_unchanged);
            if allowed_under_breaker {
                candidates.push((
                    4,
                    num,
                    WatchAction {
                        kind: "resume".to_string(),
                        unit: lease.unit.clone(),
                        issue: Some(num),
                        pr: None,
                        attempt: Some(*next_attempt),
                        draft_only: Some(draft_only_effective),
                        reason: "crashed_lease".to_string(),
                    },
                ));
            } else {
                waiting.push(WaitingEntry {
                    unit: num.to_string(),
                    issue: Some(num),
                    pr: None,
                    state: "paused-hosted".to_string(),
                    reason: "hosted_access_ineligible".to_string(),
                });
                issue_state_map.insert(num, "waiting".to_string());
            }
            continue;
        }

        // Remaining deterministic step 0 checks: assignee or explicit wait_on
        if issue.has_open_pr
            || issue
                .assignee
                .as_deref()
                .is_some_and(|a| !a.trim().is_empty())
            || !issue.wait_on.is_empty()
        {
            let reason = if issue.has_open_pr {
                "has_open_pr"
            } else if issue
                .assignee
                .as_deref()
                .is_some_and(|a| !a.trim().is_empty())
            {
                "assigned"
            } else {
                "unmet_dependency"
            };
            waiting.push(WaitingEntry {
                unit: num.to_string(),
                issue: Some(num),
                pr: None,
                state: "waiting".to_string(),
                reason: reason.to_string(),
            });
            issue_state_map.insert(num, "waiting".to_string());
            continue;
        }

        // Check current decision matching decision_key
        let current_decision = decision_by_issue
            .get(&num)
            .copied()
            .filter(|d| d.decision_key == issue.decision_key);

        match current_decision {
            Some(dec) => match dec.verdict.as_str() {
                "ready" => {
                    if !issue.build_authorized {
                        waiting.push(WaitingEntry {
                            unit: num.to_string(),
                            issue: Some(num),
                            pr: None,
                            state: "waiting".to_string(),
                            reason: "awaiting_maintainer_approval".to_string(),
                        });
                        issue_state_map.insert(num, "waiting".to_string());
                        continue;
                    }
                    let is_bug = dec.kind.as_deref() == Some("bug");
                    let allowed_under_breaker =
                        !host_state.hosted_access_ineligible || (is_bug && dec.contract_unchanged);
                    if allowed_under_breaker {
                        // Priority 5: bugs (rank 5) strictly before enhancements (rank 6)
                        let rank = if is_bug { 5 } else { 6 };
                        candidates.push((
                            rank,
                            num,
                            WatchAction {
                                kind: "build".to_string(),
                                unit: num.to_string(),
                                issue: Some(num),
                                pr: None,
                                attempt: Some(1),
                                draft_only: Some(draft_only_effective),
                                reason: if is_bug {
                                    "ready_bug".to_string()
                                } else if dec.adapted {
                                    "ready_adapted_enhancement".to_string()
                                } else {
                                    "ready_enhancement".to_string()
                                },
                            },
                        ));
                    } else {
                        waiting.push(WaitingEntry {
                            unit: num.to_string(),
                            issue: Some(num),
                            pr: None,
                            state: "paused-hosted".to_string(),
                            reason: "hosted_access_ineligible".to_string(),
                        });
                        issue_state_map.insert(num, "waiting".to_string());
                    }
                }
                "settled" => {
                    waiting.push(WaitingEntry {
                        unit: num.to_string(),
                        issue: Some(num),
                        pr: None,
                        state: "settled".to_string(),
                        reason: "already_settled".to_string(),
                    });
                    issue_state_map.insert(num, "settled".to_string());
                }
                "cross-repo" => {
                    waiting.push(WaitingEntry {
                        unit: num.to_string(),
                        issue: Some(num),
                        pr: None,
                        state: "cross-repo".to_string(),
                        reason: dec
                            .target
                            .clone()
                            .unwrap_or_else(|| "cross_repo".to_string()),
                    });
                    issue_state_map.insert(num, "waiting".to_string());
                }
                "needs-person" => {
                    waiting.push(WaitingEntry {
                        unit: num.to_string(),
                        issue: Some(num),
                        pr: None,
                        state: "needs-person".to_string(),
                        reason: "awaiting_human_decision".to_string(),
                    });
                    issue_state_map.insert(num, "waiting".to_string());
                }
                _ => {
                    waiting.push(WaitingEntry {
                        unit: num.to_string(),
                        issue: Some(num),
                        pr: None,
                        state: "waiting".to_string(),
                        reason: "decision_waiting".to_string(),
                    });
                    issue_state_map.insert(num, "waiting".to_string());
                }
            },
            None => {
                // Priority 7: undecided issues (no per-tick triage cap!)
                if host_state.hosted_access_ineligible {
                    waiting.push(WaitingEntry {
                        unit: num.to_string(),
                        issue: Some(num),
                        pr: None,
                        state: "paused-hosted".to_string(),
                        reason: "hosted_access_ineligible".to_string(),
                    });
                    issue_state_map.insert(num, "waiting".to_string());
                } else {
                    candidates.push((
                        7,
                        num,
                        WatchAction {
                            kind: "decide".to_string(),
                            unit: num.to_string(),
                            issue: Some(num),
                            pr: None,
                            attempt: None,
                            draft_only: None,
                            reason: "undecided_issue".to_string(),
                        },
                    ));
                }
            }
        }
    }

    candidates.sort_by_key(|(rank, id, _)| (*rank, *id));

    let mut actions = Vec::new();
    for (_, _, action) in candidates {
        if actions.len() < free_slots {
            if let Some(iss) = action.issue {
                if action.pr.is_none() {
                    issue_state_map.insert(iss, "acting".to_string());
                }
            }
            actions.push(action);
        } else {
            if let Some(iss) = action.issue {
                if action.pr.is_none() {
                    issue_state_map.insert(iss, "waiting".to_string());
                }
            }
            waiting.push(WaitingEntry {
                unit: action.unit,
                issue: action.issue,
                pr: action.pr,
                state: "queued".to_string(),
                reason: "slot_limit".to_string(),
            });
        }
    }

    let mut acting = 0usize;
    let mut waiting_count = 0usize;
    let mut running = 0usize;
    let mut settled = 0usize;
    let mut parked = 0usize;

    for issue in &snapshot.issues {
        match issue_state_map.get(&issue.number).map(String::as_str) {
            Some("acting") => acting += 1,
            Some("running") => running += 1,
            Some("settled") => settled += 1,
            Some("parked") => parked += 1,
            _ => waiting_count += 1,
        }
    }

    TickPlan {
        actions,
        waiting,
        summary: TickSummary {
            total_open_issues,
            acting,
            waiting: waiting_count,
            running,
            settled,
            parked,
        },
        breaker_card,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn default_policy() -> WatchPolicy {
        WatchPolicy {
            ok: true,
            mode: "auto".into(),
            code_space: "auto".into(),
            max_concurrent: 4,
            draft_pr_only: false,
            max_repair_rounds: 2,
            max_turns: Some(40),
            max_cost_usd: Some(15.0),
            timeout_minutes: Some(60),
        }
    }

    #[test]
    fn seven_issues_with_two_slots_loses_none() {
        let snap = WatchSnapshot {
            base_ref: "origin/main".into(),
            prd_blob_sha: "prd1".into(),
            triage_blob_sha: "tri1".into(),
            issues: (101..=107)
                .map(|n| WatchIssue {
                    number: n,
                    decision_key: format!("k{n}"),
                    has_open_pr: false,
                    build_authorized: true,
                    assignee: None,
                    wait_on: vec![],
                    card_posted: false,
                    routed_posted: false,
                    settled_posted: false,
                })
                .collect(),
            pull_requests: vec![],
        };
        let plan = plan_tick(&snap, &[], &[], &default_policy(), 2, &HostState::default());
        assert_eq!(plan.actions.len(), 2);
        assert_eq!(plan.actions[0].issue, Some(101));
        assert_eq!(plan.actions[1].issue, Some(102));
        assert_eq!(plan.waiting.len(), 5);
        assert_eq!(plan.summary.total_open_issues, 7);
        assert_eq!(
            plan.summary.acting
                + plan.summary.waiting
                + plan.summary.running
                + plan.summary.settled
                + plan.summary.parked,
            7
        );
    }

    #[test]
    fn decision_key_excludes_base_short_sha_and_volatile_fields() {
        let a = compute_decision_key(&DecisionKeyInput {
            title: "Bug".into(),
            body: "Details".into(),
            state: "open".into(),
            labels: vec!["z".into(), "a".into()],
            trusted_comments: vec!["hi".into()],
            dependency_states: BTreeMap::new(),
            prd_blob_sha: "prd1".into(),
            triage_blob_sha: "tri1".into(),
            prompt_version: "v2".into(),
            base_short_sha: Some("aaa1111".into()),
            updated_at: Some("2026-12-22T00:00:00Z".into()),
            autopilot_comments: vec!["bot1".into()],
        });
        let b = compute_decision_key(&DecisionKeyInput {
            title: "Bug".into(),
            body: "Details".into(),
            state: "open".into(),
            labels: vec!["a".into(), "z".into()],
            trusted_comments: vec!["hi".into()],
            dependency_states: BTreeMap::new(),
            prd_blob_sha: "prd1".into(),
            triage_blob_sha: "tri1".into(),
            prompt_version: "v2".into(),
            base_short_sha: Some("bbb2222".into()),
            updated_at: Some("2026-12-22T23:59:59Z".into()),
            autopilot_comments: vec!["bot1".into(), "bot2".into()],
        });
        assert_eq!(a.decision_key, b.decision_key);
        assert_eq!(a.canonical_input, b.canonical_input);
        assert!(!a.canonical_input.contains("aaa1111"));
    }

    #[test]
    fn property_every_open_issue_lands_in_exact_one_state_across_250_seeded_worlds() {
        // Deterministic LCG PRNG across 250 synthetic worlds
        let mut seed: u64 = 0xDEAD_BEEF_CAFE_BABE;
        let mut next = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed >> 33
        };
        let verdicts = ["ready", "settled", "cross-repo", "needs-person", "waiting"];

        for _ in 0..250 {
            let n_issues = next() % 25;
            let mut issues = Vec::new();
            let mut leases = Vec::new();
            let mut decisions = Vec::new();
            for i in 1..=n_issues {
                let dk = format!("k{i}");
                issues.push(WatchIssue {
                    number: i,
                    decision_key: dk.clone(),
                    has_open_pr: (next() % 7) == 0,
                    build_authorized: true,
                    assignee: if (next() % 9) == 0 {
                        Some("dev".into())
                    } else {
                        None
                    },
                    wait_on: if (next() % 11) == 0 {
                        vec!["#999".into()]
                    } else {
                        vec![]
                    },
                    card_posted: false,
                    routed_posted: false,
                    settled_posted: false,
                });
                if (next() % 4) == 0 {
                    leases.push(LeaseRecord {
                        schema: LEASE_SCHEMA_V1.into(),
                        unit: i.to_string(),
                        issues: vec![i],
                        phase: "build".into(),
                        attempt: ((next() % 3) + 1) as u32,
                        decision_key: dk.clone(),
                        branch: format!("pdd/issue-{i}"),
                        worktree: format!("/tmp/wt-{i}"),
                        started_at: "2026-12-22T00:00:00Z".into(),
                        deadline: "2026-12-22T02:00:00Z".into(),
                        exit_record: format!("/tmp/exit-{i}.json"),
                        locked: (next() % 2) == 0,
                        has_exit_record: (next() % 2) == 0,
                    });
                }
                if (next() % 2) == 0 {
                    let v = verdicts[(next() as usize) % verdicts.len()];
                    decisions.push(DecisionRecord {
                        schema: "pdd.autopilot.triage.v2".into(),
                        issue: i,
                        decision_key: if (next() % 5) == 0 {
                            "stale".into()
                        } else {
                            dk
                        },
                        verdict: v.into(),
                        kind: Some(
                            if (next() % 2) == 0 {
                                "bug"
                            } else {
                                "enhancement"
                            }
                            .into(),
                        ),
                        adapted: (next() % 2) == 0,
                        contract_unchanged: (next() % 2) == 0,
                        cites: vec![],
                        evidence: vec![],
                        repro: Some("repro".into()),
                        goal: "goal".into(),
                        plan: "plan".into(),
                        surface_delta: vec![],
                        wait_on: vec![],
                        target: Some("cloud-platform".into()),
                        parts: vec![],
                        ask: None,
                    });
                }
            }
            let policy = WatchPolicy {
                ok: (next() % 10) != 0,
                mode: if (next() % 2) == 0 { "auto" } else { "observe" }.into(),
                code_space: "auto".into(),
                max_concurrent: ((next() % 6) + 1) as usize,
                draft_pr_only: (next() % 2) == 0,
                max_repair_rounds: 2,
                max_turns: Some(40),
                max_cost_usd: Some(15.0),
                timeout_minutes: Some(60),
            };
            let host = HostState {
                hosted_access_ineligible: (next() % 5) == 0,
                breaker_card_posted: (next() % 2) == 0,
            };
            let slots = (next() % 8) as usize;
            let snap = WatchSnapshot {
                base_ref: "origin/main".into(),
                prd_blob_sha: "p".into(),
                triage_blob_sha: "t".into(),
                issues,
                pull_requests: if n_issues > 0 && (next() % 2) == 0 {
                    vec![WatchPr {
                        number: 500 + n_issues,
                        issue: Some(1),
                        branch: "pdd/issue-1".into(),
                        head_sha: "abc1234".into(),
                        draft: (next() % 2) == 0,
                        ci_state: match next() % 3 {
                            0 => "green",
                            1 => "red",
                            _ => "pending",
                        }
                        .into(),
                        mergeable: (next() % 4) != 0,
                        reviewed_sha: if (next() % 2) == 0 {
                            Some("abc1234".into())
                        } else {
                            None
                        },
                        repair_rounds: (next() % 3) as usize,
                        protected_modified: (next() % 5) == 0,
                        receipt_valid: (next() % 2) == 0,
                    }]
                } else {
                    vec![]
                },
            };
            let plan = plan_tick(&snap, &leases, &decisions, &policy, slots, &host);

            assert_eq!(plan.summary.total_open_issues, snap.issues.len());
            assert_eq!(
                plan.summary.acting
                    + plan.summary.waiting
                    + plan.summary.running
                    + plan.summary.settled
                    + plan.summary.parked,
                snap.issues.len(),
                "accounting invariant violated"
            );
            // Every open issue must appear exactly once across issue-level actions + waiting
            let mut seen = BTreeSet::new();
            for a in &plan.actions {
                if a.pr.is_none() {
                    if let Some(iss) = a.issue {
                        assert!(seen.insert(iss), "duplicate issue {iss} in actions");
                    }
                }
            }
            for w in &plan.waiting {
                if w.pr.is_none() {
                    if let Some(iss) = w.issue {
                        assert!(seen.insert(iss), "duplicate issue {iss} in waiting");
                    }
                }
            }
            assert_eq!(seen.len(), snap.issues.len(), "swallowed or extra issue!");
            if !policy.ok {
                assert!(plan.actions.is_empty());
            }
        }
    }
}

#[cfg(test)]
mod review_reachability_tests {
    use super::*;

    #[test]
    fn unreviewed_green_pr_schedules_review_and_respects_issue_lease_overlap() {
        let policy = WatchPolicy {
            ok: true,
            mode: "auto".into(),
            code_space: "auto".into(),
            max_concurrent: 4,
            draft_pr_only: false,
            max_repair_rounds: 2,
            max_turns: Some(40),
            max_cost_usd: Some(15.0),
            timeout_minutes: Some(60),
        };
        let snap = WatchSnapshot {
            base_ref: "origin/main".into(),
            prd_blob_sha: "p".into(),
            triage_blob_sha: "t".into(),
            issues: vec![WatchIssue {
                number: 42,
                decision_key: "k42".into(),
                has_open_pr: true,
                build_authorized: true,
                assignee: None,
                wait_on: vec![],
                card_posted: false,
                routed_posted: false,
                settled_posted: false,
            }],
            pull_requests: vec![WatchPr {
                number: 77,
                issue: Some(42),
                branch: "pdd/issue-42".into(),
                head_sha: "abc1234".into(),
                draft: true,
                ci_state: "green".into(),
                mergeable: true,
                reviewed_sha: None,
                repair_rounds: 0,
                protected_modified: false,
                receipt_valid: false,
            }],
        };

        // Without a running issue lease, an unreviewed green PR reaches "review" (not "repair")!
        let plan = plan_tick(&snap, &[], &[], &policy, 4, &HostState::default());
        assert_eq!(plan.actions.len(), 1);
        assert_eq!(plan.actions[0].kind, "review");
        assert_eq!(plan.actions[0].pr, Some(77));

        // With a live lease on issue #42, PR #77 MUST NOT schedule overlapping work!
        let running_lease = LeaseRecord {
            schema: LEASE_SCHEMA_V1.into(),
            unit: "42".into(),
            issues: vec![42],
            phase: "build".into(),
            attempt: 1,
            decision_key: "k42".into(),
            branch: "pdd/issue-42".into(),
            worktree: "/tmp/wt-42".into(),
            started_at: "2026-12-22T00:00:00Z".into(),
            deadline: "2026-12-22T01:00:00Z".into(),
            exit_record: "/tmp/exit-42.json".into(),
            locked: true,
            has_exit_record: false,
        };
        let plan_busy = plan_tick(
            &snap,
            &[running_lease],
            &[],
            &policy,
            4,
            &HostState::default(),
        );
        assert!(
            plan_busy.actions.is_empty(),
            "must not overlap issue #42 and PR #77"
        );
    }
}

#[cfg(test)]
mod r2_invariant_tests {
    use super::*;

    #[test]
    fn crashed_lease_with_open_pr_never_overlaps_and_protected_pr_waits_visibly() {
        let policy = WatchPolicy {
            ok: true,
            mode: "auto".into(),
            code_space: "auto".into(),
            max_concurrent: 4,
            draft_pr_only: false,
            max_repair_rounds: 2,
            max_turns: Some(40),
            max_cost_usd: Some(15.0),
            timeout_minutes: Some(60),
        };
        let snap = WatchSnapshot {
            base_ref: "origin/main".into(),
            prd_blob_sha: "p".into(),
            triage_blob_sha: "t".into(),
            issues: vec![WatchIssue {
                number: 42,
                decision_key: "k42".into(),
                has_open_pr: true,
                build_authorized: true,
                assignee: None,
                wait_on: vec![],
                card_posted: false,
                routed_posted: false,
                settled_posted: false,
            }],
            pull_requests: vec![
                WatchPr {
                    number: 77,
                    issue: Some(42),
                    branch: "pdd/issue-42".into(),
                    head_sha: "abc1234".into(),
                    draft: true,
                    ci_state: "green".into(),
                    mergeable: true,
                    reviewed_sha: None,
                    repair_rounds: 0,
                    protected_modified: false,
                    receipt_valid: false,
                },
                WatchPr {
                    number: 78,
                    issue: None,
                    branch: "pdd/issue-43".into(),
                    head_sha: "def5678".into(),
                    draft: false,
                    ci_state: "green".into(),
                    mergeable: true,
                    reviewed_sha: Some("def5678".into()),
                    repair_rounds: 0,
                    protected_modified: true,
                    receipt_valid: true,
                },
            ],
        };
        let crashed_lease = LeaseRecord {
            schema: LEASE_SCHEMA_V1.into(),
            unit: "42".into(),
            issues: vec![42],
            phase: "build".into(),
            attempt: 1,
            decision_key: "k42".into(),
            branch: "pdd/issue-42".into(),
            worktree: "/tmp/wt-42".into(),
            started_at: "2026-12-22T00:00:00Z".into(),
            deadline: "2026-12-22T01:00:00Z".into(),
            exit_record: "/tmp/exit-42.json".into(),
            locked: false,
            has_exit_record: false,
        };
        let plan = plan_tick(
            &snap,
            &[crashed_lease],
            &[],
            &policy,
            4,
            &HostState::default(),
        );
        assert_eq!(plan.actions.len(), 1);
        assert_eq!(plan.actions[0].kind, "review");
        assert_eq!(plan.actions[0].pr, Some(77));
        assert!(plan
            .waiting
            .iter()
            .any(|w| w.pr == Some(78) && w.reason == "protected_path_hold"));
    }

    #[test]
    fn parked_lease_expires_when_issue_decision_key_changes() {
        let snap = WatchSnapshot {
            base_ref: "origin/main".into(),
            prd_blob_sha: "p1".into(),
            triage_blob_sha: "t1".into(),
            issues: vec![WatchIssue {
                number: 88,
                decision_key: "new-key-after-edit".into(),
                has_open_pr: false,
                build_authorized: true,
                assignee: None,
                wait_on: vec![],
                card_posted: false,
                routed_posted: false,
                settled_posted: false,
            }],
            pull_requests: vec![],
        };
        let old_parked = LeaseRecord {
            schema: LEASE_SCHEMA_V1.into(),
            unit: "88".into(),
            issues: vec![88],
            phase: "build".into(),
            attempt: 3,
            decision_key: "old-key-before-edit".into(),
            branch: "pdd/issue-88".into(),
            worktree: "/tmp/wt-88".into(),
            started_at: "2026-12-22T00:00:00Z".into(),
            deadline: "2026-12-22T01:00:00Z".into(),
            exit_record: "/tmp/88.exit.json".into(),
            locked: false,
            has_exit_record: false,
        };
        let plan = plan_tick(
            &snap,
            &[old_parked],
            &[],
            &WatchPolicy {
                ok: true,
                mode: "observe".into(),
                code_space: "on_demand".into(),
                max_concurrent: 2,
                draft_pr_only: true,
                max_repair_rounds: 2,
                max_turns: None,
                max_cost_usd: None,
                timeout_minutes: None,
            },
            2,
            &HostState::default(),
        );
        assert_eq!(plan.summary.parked, 0);
        assert_eq!(plan.actions.len(), 1);
        assert_eq!(plan.actions[0].kind, "decide");
    }

    #[test]
    fn unapproved_outsider_bugs_never_consume_slots_or_starve_lower_priority_work() {
        let mut issues = Vec::new();
        let mut decisions = Vec::new();
        for n in 1..=4u64 {
            issues.push(WatchIssue {
                number: n,
                decision_key: format!("dk-{n}"),
                has_open_pr: false,
                build_authorized: false,
                assignee: None,
                wait_on: vec![],
                card_posted: false,
                routed_posted: false,
                settled_posted: false,
            });
            decisions.push(DecisionRecord {
                schema: "pdd.autopilot.triage.v2".into(),
                issue: n,
                decision_key: format!("dk-{n}"),
                verdict: "ready".into(),
                kind: Some("bug".into()),
                adapted: false,
                contract_unchanged: true,
                cites: vec![],
                evidence: vec![],
                repro: Some("cargo test".into()),
                goal: "bug".into(),
                plan: "fix".into(),
                surface_delta: vec![],
                wait_on: vec![],
                target: None,
                parts: vec![],
                ask: None,
            });
        }
        // Issue #5 is an authorized enhancement; issue #6 is undecided!
        issues.push(WatchIssue {
            number: 5,
            decision_key: "dk-5".into(),
            has_open_pr: false,
            build_authorized: true,
            assignee: None,
            wait_on: vec![],
            card_posted: false,
            routed_posted: false,
            settled_posted: false,
        });
        decisions.push(DecisionRecord {
            schema: "pdd.autopilot.triage.v2".into(),
            issue: 5,
            decision_key: "dk-5".into(),
            verdict: "ready".into(),
            kind: Some("enhancement".into()),
            adapted: false,
            contract_unchanged: false,
            cites: vec![],
            evidence: vec![],
            repro: None,
            goal: "enh".into(),
            plan: "build".into(),
            surface_delta: vec![],
            wait_on: vec![],
            target: None,
            parts: vec![],
            ask: None,
        });
        issues.push(WatchIssue {
            number: 6,
            decision_key: "dk-6".into(),
            has_open_pr: false,
            build_authorized: true,
            assignee: None,
            wait_on: vec![],
            card_posted: false,
            routed_posted: false,
            settled_posted: false,
        });
        let snap = WatchSnapshot {
            base_ref: "origin/main".into(),
            prd_blob_sha: "p".into(),
            triage_blob_sha: "t".into(),
            issues,
            pull_requests: vec![],
        };
        let pol = WatchPolicy {
            ok: true,
            mode: "observe".into(),
            code_space: "auto".into(),
            max_concurrent: 2,
            draft_pr_only: true,
            max_repair_rounds: 2,
            max_turns: None,
            max_cost_usd: None,
            timeout_minutes: None,
        };
        let plan = plan_tick(&snap, &[], &decisions, &pol, 2, &HostState::default());
        assert_eq!(
            plan.actions.len(),
            2,
            "Both slots must go to #5 build and #6 decide!"
        );
        assert_eq!(plan.actions[0].kind, "build");
        assert_eq!(plan.actions[0].issue, Some(5));
        assert_eq!(plan.actions[1].kind, "decide");
        assert_eq!(plan.actions[1].issue, Some(6));
        assert_eq!(
            plan.waiting
                .iter()
                .filter(|w| w.reason == "awaiting_maintainer_approval")
                .count(),
            4
        );
    }
}

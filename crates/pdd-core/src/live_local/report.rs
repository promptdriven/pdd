// Prompt: prompts/cli/live-local.prompt.md

//! Clause × Runtime-Part proof coverage reporting, outcome calculation, and
//! `pdd doctor` local readiness checklist formatting (P0 + P1 + P2).

use super::access_store::ApprovalQueueItem;
use super::schema::{LiveLocalDeclarations, NeedSpec, ProofLevel};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const LIVE_LOCAL_HINT: &str = "Run pdd test --live-local.";
pub const OUT_OF_SCOPE_CELL: &str = "\u{2014}";
pub const OPTIONAL_MANIFEST_LINE: &str = "Use --command-manifest to narrow local commands.";
pub const UBUNTU_BWRAP_APPARMOR_FIX: &str = "Enable Linux bwrap AppArmor profile: printf 'abi <abi/4.0>,\\ninclude <tunables/global>\\nprofile bwrap /usr/bin/bwrap flags=(unconfined) {\\n  userns,\\n}\\n' | sudo tee /etc/apparmor.d/bwrap >/dev/null && sudo apparmor_parser -r /etc/apparmor.d/bwrap";

/// Displayed status for a single `(clause, part)` cell or aggregated clause row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellStatus {
    NotProved,
    Simulated,
    LiveLocal,
}

impl CellStatus {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::NotProved => "Not proved",
            Self::Simulated => "Simulated",
            Self::LiveLocal => "Live-local",
        }
    }
}

/// Top-level local proof command outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LiveLocalOutcome {
    Simulated,
    Proved,
    Failed,
    NotProved,
}

impl LiveLocalOutcome {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Simulated => "Simulated",
            Self::Proved => "Proved",
            Self::Failed => "Failed",
            Self::NotProved => "Not proved",
        }
    }
}

/// Evidence record observed from either the simulated stage or sandboxed live run.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvidenceItem {
    clause: String,
    part: String,
    passed: bool,
}

impl EvidenceItem {
    pub fn passed(clause: impl Into<String>, part: impl Into<String>) -> Self {
        Self {
            clause: clause.into(),
            part: part.into(),
            passed: true,
        }
    }

    pub fn failed(clause: impl Into<String>, part: impl Into<String>) -> Self {
        Self {
            clause: clause.into(),
            part: part.into(),
            passed: false,
        }
    }

    pub fn clause(&self) -> &str {
        &self.clause
    }

    pub fn part(&self) -> &str {
        &self.part
    }

    pub const fn is_passed(&self) -> bool {
        self.passed
    }
}

/// Prior live proof freshness state for stage-1 (`pdd test`) hints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PriorLiveState {
    Current,
    Stale,
    Missing,
}

/// Per-clause coverage entry serialized inside `live_local.coverage.<clause>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClauseCoverage {
    status: String,
    parts: BTreeMap<String, String>,
}

impl ClauseCoverage {
    pub fn new(status: CellStatus, parts: BTreeMap<String, String>) -> Self {
        Self {
            status: status.as_str().to_string(),
            parts,
        }
    }

    pub fn status(&self) -> &str {
        &self.status
    }

    pub fn parts(&self) -> &BTreeMap<String, String> {
        &self.parts
    }
}

/// Report object attached under `live_local` in `pdd test --json` and `pdd prove --json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LiveLocalReport {
    outcome: String,
    coverage: BTreeMap<String, ClauseCoverage>,
    hint: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    reasons: Option<BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    queued_approvals: Option<Vec<ApprovalQueueItem>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    sandbox_mode: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    agent_sandbox: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    stale_hashes: Option<Vec<String>>,
}

impl LiveLocalReport {
    pub fn new(
        outcome: LiveLocalOutcome,
        coverage: BTreeMap<String, ClauseCoverage>,
        hint: Option<String>,
    ) -> Self {
        Self {
            outcome: outcome.as_str().to_string(),
            coverage,
            hint,
            reasons: None,
            queued_approvals: None,
            sandbox_mode: None,
            agent_sandbox: None,
            stale_hashes: None,
        }
    }

    pub fn with_reasons(mut self, reasons: BTreeMap<String, String>) -> Self {
        if !reasons.is_empty() {
            self.reasons = Some(reasons);
        }
        self
    }

    pub fn with_queued_approvals(mut self, items: Vec<ApprovalQueueItem>) -> Self {
        if !items.is_empty() {
            self.queued_approvals = Some(items);
        }
        self
    }

    pub fn with_sandbox_mode(mut self, mode: impl Into<String>) -> Self {
        self.sandbox_mode = Some(mode.into());
        self
    }

    pub fn with_agent_sandbox(mut self, enabled: bool) -> Self {
        if enabled {
            self.agent_sandbox = Some(true);
        }
        self
    }

    pub fn with_stale_hashes(mut self, stale: Vec<String>) -> Self {
        if !stale.is_empty() {
            self.stale_hashes = Some(stale);
        }
        self
    }

    pub fn outcome(&self) -> &str {
        &self.outcome
    }

    pub fn coverage(&self) -> &BTreeMap<String, ClauseCoverage> {
        &self.coverage
    }

    /// True when every listed clause ID is present and proved at `"Live-local"` level.
    pub fn all_clauses_proved_live(&self, clause_ids: &[&str]) -> bool {
        !clause_ids.is_empty()
            && clause_ids.iter().all(|cid| {
                self.coverage
                    .get(*cid)
                    .is_some_and(|c| c.status() == "Live-local")
            })
    }

    pub fn hint(&self) -> Option<&str> {
        self.hint.as_deref()
    }

    pub fn reasons(&self) -> Option<&BTreeMap<String, String>> {
        self.reasons.as_ref()
    }

    pub fn queued_approvals(&self) -> Option<&[ApprovalQueueItem]> {
        self.queued_approvals.as_deref()
    }

    pub fn sandbox_mode(&self) -> Option<&str> {
        self.sandbox_mode.as_deref()
    }

    pub fn agent_sandbox(&self) -> Option<bool> {
        self.agent_sandbox
    }

    pub fn stale_hashes(&self) -> Option<&[String]> {
        self.stale_hashes.as_deref()
    }

    /// Render plain-text terminal coverage lines in sorted clause and part ID order.
    pub fn format_plain(&self) -> String {
        let mut lines = Vec::new();
        lines.push(self.outcome.clone());
        for (clause_id, row) in &self.coverage {
            let mut cols = vec![clause_id.clone()];
            for (part_id, cell) in &row.parts {
                cols.push(format!("{part_id}: {cell}"));
            }
            cols.push(row.status.clone());
            lines.push(cols.join(" | "));
            if let Some(reason) = self.reasons.as_ref().and_then(|r| r.get(clause_id)) {
                lines.push(format!("  reason: {reason}"));
            }
        }
        if let Some(ref stale) = self.stale_hashes {
            if !stale.is_empty() {
                lines.push(format!("Stale proof hashes: {}", stale.join(", ")));
            }
        }
        if let Some(hint) = &self.hint {
            lines.push(hint.clone());
        }
        format!("{}\n", lines.join("\n"))
    }
}

/// Build coverage for stage-1 (`pdd test`) simulated execution.
pub fn build_simulated_report(
    decl: &LiveLocalDeclarations,
    sim_evidence: &[EvidenceItem],
    prior_live: PriorLiveState,
) -> (LiveLocalReport, i32) {
    let mut all_parts: BTreeSet<String> = decl.runtime_parts().iter().cloned().collect();
    for clause in decl.proof_clauses().values() {
        for p in clause.parts() {
            all_parts.insert(p.clone());
        }
    }

    let mut any_failed = false;
    let mut pass_map: BTreeMap<(&str, &str), bool> = BTreeMap::new();
    for ev in sim_evidence {
        let key = (ev.clause(), ev.part());
        if !ev.is_passed() {
            any_failed = true;
            pass_map.insert(key, false);
        } else {
            pass_map.entry(key).or_insert(true);
        }
    }

    let mut coverage = BTreeMap::new();
    for (clause_id, clause) in decl.proof_clauses() {
        let required: BTreeSet<&str> = clause.parts().iter().map(String::as_str).collect();
        let mut row_parts = BTreeMap::new();
        let mut weakest = CellStatus::Simulated;
        for part in &all_parts {
            if !required.contains(part.as_str()) {
                row_parts.insert(part.clone(), OUT_OF_SCOPE_CELL.to_string());
                continue;
            }
            let cell = match pass_map.get(&(clause_id.as_str(), part.as_str())).copied() {
                Some(true) => CellStatus::Simulated,
                _ => CellStatus::NotProved,
            };
            if cell < weakest {
                weakest = cell;
            }
            row_parts.insert(part.clone(), cell.as_str().to_string());
        }
        coverage.insert(clause_id.clone(), ClauseCoverage::new(weakest, row_parts));
    }

    let outcome = if any_failed {
        LiveLocalOutcome::Failed
    } else {
        LiveLocalOutcome::Simulated
    };
    let needs_live = decl.has_live_clauses();
    let hint = if !any_failed && needs_live && prior_live != PriorLiveState::Current {
        Some(LIVE_LOCAL_HINT.to_string())
    } else {
        None
    };
    let exit_code = if any_failed { 1 } else { 0 };
    (LiveLocalReport::new(outcome, coverage, hint), exit_code)
}

/// Build coverage and honest exit code (`0` = Proved, `1` = Failed, `3` = Not proved)
/// for live-stage (`pdd test --live-local`, `pdd prove`, `pdd .`) execution.
pub fn build_live_report(
    decl: &LiveLocalDeclarations,
    sim_evidence: &[EvidenceItem],
    live_evidence: &[EvidenceItem],
    blocked_clauses: &BTreeSet<String>,
    release_ok: bool,
) -> (LiveLocalReport, i32) {
    let mut all_parts: BTreeSet<String> = decl.runtime_parts().iter().cloned().collect();
    for clause in decl.proof_clauses().values() {
        for p in clause.parts() {
            all_parts.insert(p.clone());
        }
    }

    let mut any_failed = false;
    let mut sim_map: BTreeMap<(&str, &str), bool> = BTreeMap::new();
    for ev in sim_evidence {
        let key = (ev.clause(), ev.part());
        if !ev.is_passed() {
            any_failed = true;
            sim_map.insert(key, false);
        } else {
            sim_map.entry(key).or_insert(true);
        }
    }

    let mut live_map: BTreeMap<(&str, &str), bool> = BTreeMap::new();
    for ev in live_evidence {
        let key = (ev.clause(), ev.part());
        if !ev.is_passed() {
            any_failed = true;
            live_map.insert(key, false);
        } else {
            live_map.entry(key).or_insert(true);
        }
    }

    if decl.proof_clauses().is_empty() {
        let outcome = if any_failed {
            LiveLocalOutcome::Failed
        } else {
            LiveLocalOutcome::NotProved
        };
        let exit_code = if any_failed { 1 } else { 3 };
        return (
            LiveLocalReport::new(outcome, BTreeMap::new(), None),
            exit_code,
        );
    }

    let mut coverage = BTreeMap::new();
    let mut all_satisfied = true;

    for (clause_id, clause) in decl.proof_clauses() {
        let required: BTreeSet<&str> = clause.parts().iter().map(String::as_str).collect();
        let is_blocked = blocked_clauses.contains(clause_id);
        let mut row_parts = BTreeMap::new();
        let mut weakest = match clause.level() {
            ProofLevel::Simulated => CellStatus::Simulated,
            ProofLevel::LiveLocal => CellStatus::LiveLocal,
        };

        for part in &all_parts {
            if !required.contains(part.as_str()) {
                row_parts.insert(part.clone(), OUT_OF_SCOPE_CELL.to_string());
                continue;
            }
            let cell = match clause.level() {
                ProofLevel::Simulated => {
                    match sim_map.get(&(clause_id.as_str(), part.as_str())).copied() {
                        Some(true) => CellStatus::Simulated,
                        _ => CellStatus::NotProved,
                    }
                }
                ProofLevel::LiveLocal => {
                    if is_blocked || !release_ok {
                        CellStatus::NotProved
                    } else {
                        match live_map.get(&(clause_id.as_str(), part.as_str())).copied() {
                            Some(true) => CellStatus::LiveLocal,
                            _ => CellStatus::NotProved,
                        }
                    }
                }
            };
            if cell < weakest {
                weakest = cell;
            }
            row_parts.insert(part.clone(), cell.as_str().to_string());
        }

        let clause_met = match clause.level() {
            ProofLevel::Simulated => weakest >= CellStatus::Simulated,
            ProofLevel::LiveLocal => weakest >= CellStatus::LiveLocal,
        };
        if !clause_met {
            all_satisfied = false;
        }
        coverage.insert(clause_id.clone(), ClauseCoverage::new(weakest, row_parts));
    }

    let (outcome, exit_code) = if any_failed {
        (LiveLocalOutcome::Failed, 1)
    } else if !all_satisfied {
        (LiveLocalOutcome::NotProved, 3)
    } else {
        (LiveLocalOutcome::Proved, 0)
    };
    (LiveLocalReport::new(outcome, coverage, None), exit_code)
}

/// Read-only sandbox state reported to `pdd doctor`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SandboxChecklistState {
    Ready,
    Unverified,
    Unavailable,
    SelfTestFailed,
}

/// Additional P1/P2 readiness observations consumed by `LiveLocalChecklist::build_full`.
#[derive(Debug, Clone)]
pub struct ChecklistContext<'a> {
    pub tools_ready: &'a BTreeMap<String, bool>,
    pub tools_unavailable_in_fallback: &'a BTreeMap<String, String>,
    pub spawns_ready: &'a BTreeMap<String, bool>,
    pub test_apis_connected: &'a BTreeMap<String, bool>,
    pub approved_or_auto: bool,
    pub sandbox_state: Option<SandboxChecklistState>,
    pub untrusted_repo: bool,
    pub vm_sandbox_state: Option<SandboxChecklistState>,
    pub bwrap_blocked_by_apparmor: bool,
}

/// Plain-English grouped checklist added to `pdd doctor` and `pdd doctor --json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LiveLocalChecklist {
    automatic: Vec<String>,
    once: Vec<String>,
    optional: Vec<String>,
}

impl LiveLocalChecklist {
    pub fn automatic(&self) -> &[String] {
        &self.automatic
    }

    pub fn once(&self) -> &[String] {
        &self.once
    }

    pub fn optional(&self) -> &[String] {
        &self.optional
    }

    pub fn actionable_count(&self) -> usize {
        self.once.len()
    }

    /// Build the deduplicated, lexicographically ordered doctor checklist (P0 helper).
    pub fn build(
        decl: &LiveLocalDeclarations,
        tools_ready: &BTreeMap<String, bool>,
        spawns_ready: &BTreeMap<String, bool>,
        approved_or_auto: bool,
        sandbox_state: SandboxChecklistState,
    ) -> Self {
        let empty_apis = BTreeMap::new();
        let empty_fallback = BTreeMap::new();
        Self::build_full(
            decl,
            &ChecklistContext {
                tools_ready,
                tools_unavailable_in_fallback: &empty_fallback,
                spawns_ready,
                test_apis_connected: &empty_apis,
                approved_or_auto,
                sandbox_state: Some(sandbox_state),
                untrusted_repo: false,
                vm_sandbox_state: None,
                bwrap_blocked_by_apparmor: false,
            },
        )
    }

    /// Build the complete P0+P1+P2 deduplicated, lexicographically ordered checklist.
    pub fn build_full(decl: &LiveLocalDeclarations, ctx: &ChecklistContext<'_>) -> Self {
        let mut automatic = BTreeSet::new();
        let mut once = BTreeSet::new();
        let mut optional = BTreeSet::new();

        for invalid_id in decl.invalid_need_ids() {
            once.insert(format!("Invalid local need: {invalid_id}."));
        }
        for err in decl.errors() {
            if err.need_id().is_none() {
                once.insert(err.message().to_string());
            }
        }

        for (id, spec) in decl.needs() {
            match spec {
                NeedSpec::Tool { .. } => {
                    if ctx.tools_unavailable_in_fallback.contains_key(id) {
                        once.insert(format!(
                            "Tool {id} is unavailable in locked-docker fallback; enable bwrap for full host tool parity."
                        ));
                    } else if ctx.tools_ready.get(id).copied().unwrap_or(false) {
                        automatic.insert(format!("Use installed {id}."));
                    } else {
                        once.insert(format!("Install {id}."));
                    }
                }
                NeedSpec::Spawn(_) => {
                    if ctx.spawns_ready.get(id).copied().unwrap_or(false) {
                        automatic.insert(format!("Start and remove {id}."));
                    } else {
                        once.insert(format!("Make {id} available for a sandboxed run."));
                    }
                }
                NeedSpec::TestApi { .. } => {
                    if ctx.test_apis_connected.get(id).copied().unwrap_or(false) {
                        automatic.insert(format!("Use connected test-api {id} via proxy."));
                    } else {
                        once.insert(format!("Connect {id}. Run pdd connect {id}."));
                    }
                }
                NeedSpec::Real { .. } => {
                    optional.insert(format!("Run real need {id} manually with --real {id}."));
                }
                NeedSpec::Unknown { .. } => {
                    once.insert(format!(
                        "Review unknown need {id}; requires explicit --real {id} approval."
                    ));
                }
            }
        }

        if !ctx.approved_or_auto {
            once.insert(
                "Approve this repo for live-local. Run pdd test --live-local in a terminal."
                    .to_string(),
            );
        }

        match ctx
            .sandbox_state
            .unwrap_or(SandboxChecklistState::Unverified)
        {
            SandboxChecklistState::Ready => {}
            SandboxChecklistState::Unverified => {
                automatic.insert("Test the sandbox on the first live run.".to_string());
            }
            SandboxChecklistState::Unavailable => {
                once.insert("Enable a supported sandbox.".to_string());
            }
            SandboxChecklistState::SelfTestFailed => {
                once.insert("Fix the sandbox self-test failure.".to_string());
            }
        }

        if ctx.untrusted_repo {
            match ctx
                .vm_sandbox_state
                .unwrap_or(SandboxChecklistState::Unavailable)
            {
                SandboxChecklistState::Ready => {}
                SandboxChecklistState::Unverified => {
                    automatic.insert("Test the VM sandbox on the first live run.".to_string());
                }
                SandboxChecklistState::Unavailable => {
                    once.insert("Enable a supported VM sandbox for untrusted repos.".to_string());
                }
                SandboxChecklistState::SelfTestFailed => {
                    once.insert("Fix the VM sandbox self-test failure.".to_string());
                }
            }
        }

        if ctx.bwrap_blocked_by_apparmor {
            if !ctx.tools_unavailable_in_fallback.is_empty() {
                once.insert(UBUNTU_BWRAP_APPARMOR_FIX.to_string());
            } else {
                optional.insert(UBUNTU_BWRAP_APPARMOR_FIX.to_string());
            }
        }
        optional.insert(OPTIONAL_MANIFEST_LINE.to_string());

        Self {
            automatic: automatic.into_iter().collect(),
            once: once.into_iter().collect(),
            optional: optional.into_iter().collect(),
        }
    }

    /// Format plain-text checklist lines for `pdd doctor`.
    pub fn format_lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        out.push("PDD handles automatically:".to_string());
        if self.automatic.is_empty() {
            out.push("  - (none)".to_string());
        } else {
            for item in &self.automatic {
                out.push(format!("  - {item}"));
            }
        }
        out.push("You need to do once:".to_string());
        if self.once.is_empty() {
            out.push("  - (none)".to_string());
        } else {
            for item in &self.once {
                out.push(format!("  - {item}"));
            }
        }
        out.push("Optional:".to_string());
        for item in &self.optional {
            out.push(format!("  - {item}"));
        }
        if self.once.is_empty() {
            out.push("Next: pdd test --live-local".to_string());
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::live_local::schema::parse_live_local_declarations;

    #[test]
    fn weakest_part_determines_clause_status_and_failure_wins() {
        let raw = r#"{
            "needs": {"git": {"kind": "tool", "binary": "git"}},
            "runtime_parts": ["app", "worker"],
            "proof_clauses": {
                "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["git"]},
                "summary": {"parts": ["app"], "level": "Simulated"}
            }
        }"#;
        let decl = parse_live_local_declarations(raw);
        let sim = vec![
            EvidenceItem::passed("sync", "app"),
            EvidenceItem::passed("sync", "worker"),
            EvidenceItem::passed("summary", "app"),
        ];

        let live_partial = vec![EvidenceItem::passed("sync", "app")];
        let (rep, code) = build_live_report(&decl, &sim, &live_partial, &BTreeSet::new(), true);
        assert_eq!(code, 3);
        assert_eq!(rep.outcome(), "Not proved");
        assert_eq!(rep.coverage()["sync"].status(), "Not proved");
        assert_eq!(rep.coverage()["sync"].parts()["app"], "Live-local");
        assert_eq!(rep.coverage()["sync"].parts()["worker"], "Not proved");
        assert_eq!(
            rep.coverage()["summary"].parts()["worker"],
            OUT_OF_SCOPE_CELL
        );
        assert_eq!(rep.coverage()["summary"].status(), "Simulated");

        let live_fail = vec![EvidenceItem::failed("sync", "app")];
        let (rep_fail, code_fail) =
            build_live_report(&decl, &sim, &live_fail, &BTreeSet::new(), true);
        assert_eq!(code_fail, 1);
        assert_eq!(rep_fail.outcome(), "Failed");
        assert_eq!(rep_fail.coverage()["sync"].status(), "Not proved");
    }

    #[test]
    fn doctor_checklist_handles_test_api_real_unknown_and_untrusted_vm() {
        let raw = r#"{
            "needs": {
                "stripe": {"kind": "test-api", "hosts": ["api.stripe.com"], "limits": {"max_calls_per_run": 10, "max_calls_per_24h": 50}, "human": "Create key"},
                "xr": {"kind": "real", "target": "android-xr:adb-01", "limits": {"max_calls_per_run": 2}},
                "mystery": {"kind": "exotic"}
            }
        }"#;
        let decl = parse_live_local_declarations(raw);
        let empty = BTreeMap::new();
        let empty_fb = BTreeMap::new();
        let cl = LiveLocalChecklist::build_full(
            &decl,
            &ChecklistContext {
                tools_ready: &empty,
                tools_unavailable_in_fallback: &empty_fb,
                spawns_ready: &empty,
                test_apis_connected: &empty,
                approved_or_auto: true,
                sandbox_state: Some(SandboxChecklistState::Ready),
                untrusted_repo: true,
                vm_sandbox_state: Some(SandboxChecklistState::Unavailable),
                bwrap_blocked_by_apparmor: false,
            },
        );
        assert!(cl
            .once()
            .contains(&"Connect stripe. Run pdd connect stripe.".to_string()));
        assert!(cl.once().contains(
            &"Review unknown need mystery; requires explicit --real mystery approval.".to_string()
        ));
        assert!(cl
            .once()
            .contains(&"Enable a supported VM sandbox for untrusted repos.".to_string()));
        assert!(cl
            .optional()
            .contains(&"Run real need xr manually with --real xr.".to_string()));
    }

    #[test]
    fn doctor_checklist_honors_linux_apparmor_bwrap_fallback_honesty() {
        let decl = parse_live_local_declarations(
            r#"{
                "runtime_parts": ["app"],
                "needs": {
                    "git": { "kind": "tool", "binary": "git" },
                    "psql": { "kind": "tool", "binary": "psql" }
                }
            }"#,
        );
        let empty = BTreeMap::new();
        let empty_fb = BTreeMap::new();
        let mut tools_ready = BTreeMap::new();
        tools_ready.insert("git".into(), true);
        tools_ready.insert("psql".into(), false);
        let mut unavailable = BTreeMap::new();
        unavailable.insert("psql".into(), "psql".into());

        // Case 1: AppArmor blocks bwrap and `psql` is unavailable in locked-docker fallback.
        let list_gap = LiveLocalChecklist::build_full(
            &decl,
            &ChecklistContext {
                tools_ready: &tools_ready,
                tools_unavailable_in_fallback: &unavailable,
                spawns_ready: &empty,
                test_apis_connected: &empty,
                approved_or_auto: true,
                sandbox_state: Some(SandboxChecklistState::Ready),
                untrusted_repo: false,
                vm_sandbox_state: Some(SandboxChecklistState::Ready),
                bwrap_blocked_by_apparmor: true,
            },
        );
        assert_eq!(list_gap.automatic(), &["Use installed git.".to_string()]);
        assert!(!list_gap.automatic().iter().any(|l| l.contains("psql")));
        assert!(list_gap.once().contains(
            &"Tool psql is unavailable in locked-docker fallback; enable bwrap for full host tool parity.".to_string()
        ));
        assert!(list_gap
            .once()
            .contains(&UBUNTU_BWRAP_APPARMOR_FIX.to_string()));
        assert!(!list_gap.once().iter().any(|l| l == "Install psql."));

        // Case 2: AppArmor blocks bwrap, but ALL declared tools work in locked-docker fallback ->
        //         AppArmor fix moves to `optional` (zero required `once` items!).
        let decl_git_only = parse_live_local_declarations(
            r#"{ "runtime_parts": ["app"], "needs": { "git": { "kind": "tool", "binary": "git" } } }"#,
        );
        let mut git_ready = BTreeMap::new();
        git_ready.insert("git".into(), true);
        let list_ok = LiveLocalChecklist::build_full(
            &decl_git_only,
            &ChecklistContext {
                tools_ready: &git_ready,
                tools_unavailable_in_fallback: &empty_fb,
                spawns_ready: &empty,
                test_apis_connected: &empty,
                approved_or_auto: true,
                sandbox_state: Some(SandboxChecklistState::Ready),
                untrusted_repo: false,
                vm_sandbox_state: Some(SandboxChecklistState::Ready),
                bwrap_blocked_by_apparmor: true,
            },
        );
        assert!(list_ok.once().is_empty(), "once={:?}", list_ok.once());
        assert!(list_ok
            .optional()
            .contains(&UBUNTU_BWRAP_APPARMOR_FIX.to_string()));
    }
}

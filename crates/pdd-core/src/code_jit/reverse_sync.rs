// Prompt: prompts/cli/code-space-jit.prompt.md

//! Host events are immutable revisions. Persist History with the local job checkpoint.
//! Jobs are keyed by unit and replace any earlier queued revision for that unit.
use super::{tracker::Changes, Policy, Route, Snapshot, State};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Phase {
    Idle,
    Queued,
    Held,
    Capturing,
    Conflict,
    Blocked,
    Review,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct History {
    pub unit: String,
    pub callers: Vec<String>,
    pub code: String,
    pub prompt: String,
    pub state: State,
    pub phase: Phase,
    pub regular: Option<i64>,
    pub charges: u64,
    pub failure: Option<Failure>,
    pub held: Option<String>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Failure {
    pub cart: String,
    pub expected: i64,
    pub observed: i64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Event {
    Save,
    Open,
    Resume,
    Dispatch,
    Capture,
    Worker,
    Compare,
}
/// Only authenticated host events can supply origin, grants and worker revisions.
#[derive(Debug, Deserialize)]
pub struct Edit {
    pub prior: History,
    pub event: Event,
    pub code: Option<String>,
    pub prompt: Option<String>,
    pub removed: Option<String>,
    pub dependency_changed: Option<bool>,
    pub private_newer: Option<bool>,
    pub incomplete: Option<bool>,
    pub bound: Option<bool>,
    pub granted: Option<bool>,
    pub auto_generate: Option<bool>,
    pub hold: Option<String>,
    pub worker_code: Option<String>,
    pub origin: Option<String>,
    pub observed: Option<i64>,
    pub cart: Option<String>,
    pub approved_premium: Option<i64>,
}
impl Edit {
    /// Attach immutable disk observations to save, open, resume or dispatch.
    /// The previous proof pin is separate from the owned revision. A change
    /// confined to a helper cannot restart authoring or clear a regression.
    pub fn observed_files(mut self, previous: &Snapshot, current: &Snapshot) -> Self {
        self.code = Some(current.code_revision());
        self.prompt = Some(current.prompt_hash.clone());
        self.dependency_changed = Some(
            previous.proof_hash != current.proof_hash
                && previous.code_revision() == current.code_revision(),
        );
        self
    }
}
#[derive(Debug, Serialize)]
pub struct Outcome {
    #[serde(skip)]
    auto_generate: bool,
    pub snapshot: History,
    pub route: Route,
    pub proof: bool,
    pub invalidated: Vec<String>,
    pub cancel_build: bool,
    pub jobs: Vec<&'static str>,
    pub writes: Vec<String>,
    pub adopted: Vec<String>,
    pub reason: String,
    pub failure: Option<Failure>,
    pub proposal: Option<i64>,
}
impl Outcome {
    fn reason(mut self, reason: &str) -> Self {
        self.reason = reason.into();
        self
    }
    pub fn forward_eligible(&self) -> bool {
        self.auto_generate && self.snapshot.state == State::Stale
    }
    pub fn development_allowed(&self, revision: &str) -> bool {
        self.route == Route::LocalDev
            && self.snapshot.code == revision
            && self.snapshot.state == State::Unverified
            && matches!(
                self.snapshot.phase,
                Phase::Queued | Phase::Capturing | Phase::Review
            )
    }
}

/// reserve must atomically debit the shared workspace cap before any capture jobs are emitted.
pub fn reconcile_edit(edit: Edit, reserve: impl FnOnce() -> bool) -> Outcome {
    use Event::*;
    use Phase::*;
    let mut out = Outcome {
        auto_generate: edit.auto_generate.unwrap_or(true),
        snapshot: edit.prior,
        route: Route::Blocked,
        proof: false,
        invalidated: vec![],
        cancel_build: false,
        jobs: vec![],
        writes: vec![],
        adopted: vec![],
        reason: "pending".into(),
        failure: None,
        proposal: None,
    };
    let h = &mut out.snapshot;
    let code = edit.code.as_ref().is_some_and(|c| *c != h.code);
    let prompt = edit.prompt.as_ref().is_some_and(|p| *p != h.prompt);
    let proof = edit.dependency_changed == Some(true);
    let pending = matches!(h.phase, Queued | Held | Capturing | Review | Blocked);
    let pinned = edit.worker_code.as_ref() == Some(&h.code);
    if edit.event == Worker && edit.origin.as_deref() == Some("worker") && (code || prompt) {
        return out.reason("obsolete");
    }
    if code || prompt || proof || edit.removed.is_some() {
        out.invalidated.push(h.unit.clone());
        out.invalidated.extend(h.callers.clone());
        out.cancel_build = true;
        if let Some(c) = edit.code {
            h.code = c
        }
        if let Some(p) = edit.prompt {
            h.prompt = p
        }
        if let Some(removed) = edit.removed {
            h.state = State::MissingOrUnknown;
            h.phase = Idle;
            if removed == "owner" {
                h.prompt.clear();
                return out.reason("missing-owner");
            }
            h.code.clear();
            out.route = Route::Interpreter;
            return out.reason("missing-code");
        }
        if h.state == State::MissingOrUnknown {
            return out.reason("unknown-baseline");
        }
        let decision = Changes {
            code,
            prompt,
            proof,
            verified: false,
            concurrent: h.phase == Conflict
                || (code && (h.phase == Capturing || h.state == State::Stale))
                || (pending && prompt),
        }
        .decide(
            Policy {
                private_newer: edit.private_newer == Some(true),
                ..Default::default()
            },
            vec![],
        );
        h.state = decision.state;
        out.route = decision.route;
        if h.state == State::Conflict {
            h.phase = Conflict;
            return out.reason(decision.reason);
        }
        if !decision.reverse {
            if !pending || prompt {
                h.phase = Idle
            } else if h.phase == Capturing {
                h.phase = Queued;
                out.jobs.push("reverse-sync")
            }
            return out.reason(decision.reason);
        }
        h.phase = Queued;
        h.failure = None;
        h.held = None;
        out.jobs.push("reverse-sync");
    }
    if edit.event == Worker {
        let reason = if !code
            && !prompt
            && pinned
            && h.phase == Capturing
            && edit.origin.as_deref() == Some("worker")
        {
            "worker-write"
        } else {
            "obsolete"
        };
        return out.reason(reason);
    }
    if h.phase == Blocked {
        return out.reason("intent-required");
    }
    if h.state == State::Stale {
        out.route = Route::Interpreter;
        return out.reason("prompt-changed");
    }
    if h.state == State::MissingOrUnknown {
        if !h.prompt.is_empty() {
            out.route = Route::Interpreter;
            return out.reason("missing-code");
        }
        return out.reason("missing-owner");
    }
    if h.phase == Conflict {
        out.route = Route::Interpreter;
        return out.reason("concurrent-edit");
    }
    if h.state != State::Unverified || h.phase == Idle {
        return out.reason("no-pending-edit");
    }
    if matches!(edit.event, Capture | Compare) && (!pinned || code) {
        return out.reason("obsolete");
    }
    let hold = if edit.incomplete == Some(true) {
        Some("incomplete".into())
    } else {
        edit.hold
    };
    if let Some(reason) = hold {
        if h.phase == Queued || h.phase == Held {
            h.phase = Held;
            h.held = Some(reason.clone())
        }
        out.jobs.clear();
        return out.reason(&reason);
    }
    if h.phase == Held {
        let reason = h.held.clone().unwrap_or_default();
        if reason == "incomplete" && edit.event != Save
            || !matches!(edit.event, Save | Capture | Resume)
        {
            return out.reason(&reason);
        }
        h.phase = Queued;
        h.held = None;
        if edit.event != Capture {
            out.jobs.push("reverse-sync")
        }
    }
    match edit.event {
        Dispatch => {
            if edit.bound != Some(true) || edit.granted != Some(true) {
                return out.reason("permission");
            }
            out.route = Route::LocalDev;
            out.reason = "unverified".into();
        }
        Capture if h.phase == Queued => {
            if !reserve() {
                h.phase = Held;
                h.held = Some("budget".into());
                return out.reason("budget");
            }
            h.charges += 1;
            h.phase = Capturing;
            out.jobs = vec![
                "observe",
                "challenge",
                "refresh-owner",
                "refresh-links",
                "refresh-vectors",
            ];
        }
        Compare if h.phase == Capturing => {
            let cart = edit.cart.unwrap_or_default();
            let expected = if cart == "premium" {
                edit.approved_premium.or(h.regular)
            } else {
                h.regular
            };
            let (Some(expected), Some(observed)) = (expected, edit.observed) else {
                return out.reason("missing-comparison");
            };
            if expected != observed {
                h.phase = Blocked;
                h.failure = Some(Failure {
                    cart,
                    expected,
                    observed,
                });
                out.failure = h.failure.clone();
                out.proposal = Some(observed);
                return out.reason("intent-required");
            }
            h.phase = Review;
            out.jobs.push("refresh-provenance");
        }
        Compare => return out.reason("obsolete"),
        _ => {}
    }
    out
}

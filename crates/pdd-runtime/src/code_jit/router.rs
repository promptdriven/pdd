// Prompt: prompts/cli/code-space-jit-router.prompt.md

use pdd_core::code_jit::State;
use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Deserialize, Default)]
#[serde(default)]
pub struct Turn {
    pub surface: String,
    pub boundary: Option<String>,
    pub trust: Option<String>,
    pub ci: bool,
    pub dev: bool,
    pub failed: bool,
    pub interpret_only: bool,
    pub no_jit: bool,
    pub interpreter_only: bool,
    pub allow_secret: bool,
    pub all_ready: bool,
    pub world_revision: u64,
}

#[derive(Debug, Serialize)]
pub struct Dispatch {
    pub route: &'static str,
    pub reason: &'static str,
    pub fast_path: bool,
    pub ai_calls: Option<u64>,
    pub build_eligible: bool,
    pub reverse_sync: bool,
    pub proof_valid: bool,
    pub prompt_proven: bool,
    pub visible_env: Vec<&'static str>,
    pub expected_world_revision: u64,
    pub exit_code: i32,
}

/// State comes exclusively from the core tracker. This layer applies session policy.
pub fn route_session_turn(state: State, turn: &Turn) -> Dispatch {
    use State::*;
    let test = turn.surface == "test";
    let supported = match turn.boundary.as_deref() {
        None => state == PromptOnly || turn.interpret_only,
        Some(kind @ ("cli" | "http" | "door" | "mcp")) => match turn.surface.as_str() {
            "--cli" | "--cli --shell" => kind == "cli",
            "--page" | "--serve" => kind == "http",
            "mcp" => kind == "mcp",
            "--call" => kind == "door",
            _ => true,
        },
        _ => false,
    } && matches!(
        turn.surface.as_str(),
        "pdd ."
            | "prompt"
            | "story"
            | "--cli"
            | "--cli --shell"
            | "--serve"
            | "--page"
            | "--call"
            | "test"
            | "mcp"
    );
    let (route, reason) = match state {
        _ if turn.failed => ("blocked", "failed-contract"),
        Conflict => ("blocked", "conflict"),
        MissingOrUnknown => ("blocked", "unknown"),
        Stale if test && turn.ci => ("blocked", "ci-stale"),
        _ if !supported => ("blocked", "unsupported"),
        _ if turn.trust.as_deref().is_some_and(|t| t != "approved") => {
            ("Interpreter", "approval-required")
        }
        _ if turn.interpret_only => ("Interpreter", "interpret-only"),
        _ if turn.no_jit || turn.interpreter_only => ("Interpreter", "forced"),
        Ready => ("local code", "ready"),
        PromptOnly => ("Interpreter", "prompt-only"),
        Stale => ("Interpreter", "stale"),
        Unverified if turn.dev && !test => ("local code", "unverified"),
        Unverified => ("blocked", "unverified"),
        DeclaredUnowned => ("local code", "declared-unowned"),
    };
    let local = route == "local code";
    let proof_valid = local && state == Ready;
    Dispatch {
        route,
        reason,
        fast_path: proof_valid && turn.all_ready,
        ai_calls: (route != "Interpreter").then_some(0),
        build_eligible: matches!(reason, "stale" | "prompt-only") && !turn.ci,
        reverse_sync: state == Unverified,
        proof_valid,
        prompt_proven: false,
        visible_env: if local && turn.allow_secret {
            vec!["SECRET_TEST_KEY"]
        } else {
            vec![]
        },
        expected_world_revision: turn.world_revision,
        exit_code: i32::from(route == "blocked"),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    Returned,
    DomainError,
    Unknown,
}

#[derive(Deserialize)]
pub struct Transition {
    pub world: Value,
    pub world_revision: u64,
    pub expected_world_revision: u64,
    pub outcome: Outcome,
    #[serde(default)]
    pub side_effect_started: bool,
    pub next_world: Option<Value>,
}
#[derive(Serialize, Debug)]
pub struct Advance {
    pub accepted: bool,
    pub world: Value,
    pub world_revision: u64,
    pub retry_allowed: bool,
    pub fallback_allowed: bool,
    pub error_code: Option<&'static str>,
}
pub fn advance_session_turn(mut t: Transition) -> Advance {
    let error_code = match t.outcome {
        Outcome::Unknown if t.side_effect_started => Some("uncertain-effect"),
        _ if t.expected_world_revision != t.world_revision => Some("revision-mismatch"),
        Outcome::Unknown => Some("execution-unknown"),
        Outcome::DomainError => None,
        Outcome::Returned if t.world_revision == u64::MAX => Some("revision-mismatch"),
        Outcome::Returned => {
            t.world_revision += 1;
            if let Some(world) = t.next_world.filter(|v| !v.is_null()) {
                t.world = world;
            }
            None
        }
    };
    Advance {
        accepted: error_code.is_none(),
        world: t.world,
        world_revision: t.world_revision,
        retry_allowed: false,
        fallback_allowed: false,
        error_code,
    }
}

#[derive(Serialize)]
pub struct Accounting {
    pub total_turns: u64,
    pub ai_calls: Option<u64>,
    pub local_ai_calls: u64,
}
#[derive(Deserialize)]
pub struct BuildRequest {
    pub state: State,
    #[serde(default)]
    pub qualifies: bool,
    #[serde(default)]
    pub agents: u64,
    #[serde(default)]
    pub explicit: bool,
    #[serde(default)]
    pub failed_before: bool,
    #[serde(default)]
    pub verified: Option<bool>,
    #[serde(default)]
    pub existing: bool,
}

#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct BuildPlan {
    pub builds: u64,
    pub duplicate_builds: u64,
    pub action: &'static str,
    pub incremental: bool,
    pub repo_changed: bool,
    pub cache_hits: u64,
    pub ai_calls: Option<u64>,
}

/// Shared build planner contract (`prompts/cli/code-space-jit-router.prompt.md:109-120`).
pub fn plan_build(req: &BuildRequest) -> BuildPlan {
    use State::*;
    if req.state == Ready {
        return BuildPlan {
            builds: 0,
            duplicate_builds: 0,
            action: "reuse",
            incremental: false,
            repo_changed: false,
            cache_hits: req.agents,
            ai_calls: Some(0),
        };
    }
    if !matches!(req.state, Stale | PromptOnly) {
        return BuildPlan {
            builds: 0,
            duplicate_builds: 0,
            action: "blocked",
            incremental: false,
            repo_changed: false,
            cache_hits: 0,
            ai_calls: Some(0),
        };
    }
    if req.failed_before {
        return BuildPlan {
            builds: 0,
            duplicate_builds: 0,
            action: "cached-failure",
            incremental: false,
            repo_changed: false,
            cache_hits: 0,
            ai_calls: Some(0),
        };
    }
    if !req.qualifies && !req.explicit {
        return BuildPlan {
            builds: 0,
            duplicate_builds: 0,
            action: "wait",
            incremental: false,
            repo_changed: false,
            cache_hits: 0,
            ai_calls: Some(0),
        };
    }
    let incremental = req.state == Stale;
    match req.verified {
        None => BuildPlan {
            builds: 1,
            duplicate_builds: 0,
            action: "compile",
            incremental,
            repo_changed: false,
            cache_hits: 0,
            ai_calls: None,
        },
        Some(false) => BuildPlan {
            builds: 1,
            duplicate_builds: 0,
            action: "discard",
            incremental,
            repo_changed: false,
            cache_hits: 0,
            ai_calls: None,
        },
        Some(true) => {
            let publish_new = !req.existing && req.state != Stale;
            BuildPlan {
                builds: 1,
                duplicate_builds: 0,
                action: if publish_new {
                    "publish-new"
                } else {
                    "save-diff"
                },
                incremental,
                repo_changed: publish_new,
                cache_hits: req.agents,
                ai_calls: None,
            }
        }
    }
}

pub fn summarize_session_accounting(
    local_turns: u64,
    hosted_turns: u64,
    hosted_ai_calls: Option<u64>,
) -> Accounting {
    Accounting {
        total_turns: local_turns.saturating_add(hosted_turns),
        ai_calls: hosted_ai_calls,
        local_ai_calls: 0,
    }
}

// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::cache::{lock, read, revision, save};
use pdd_core::code_jit::{Snapshot, State, Workspace};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    io,
    time::UNIX_EPOCH,
};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Options {
    pub run_id: Option<String>,
    pub compile_hints: Option<Hint>,
    pub explicit: bool,
    pub fresh: bool,
    pub model: Option<String>,
    pub effort: Option<String>,
    pub excluded: bool,
    pub disabled: bool,
    pub consumer: bool,
    pub cap: Option<u64>,
    pub packages_approved: bool,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Hint {
    pub revision: String,
    pub count: u64,
}

pub fn consumer(env: &BTreeMap<String, String>, interactive: bool) -> bool {
    let value = |k: &str| env.get(k).map(String::as_str);
    value("PDD_JIT_OPT_IN") != Some("1")
        && (!interactive
            || matches!(value("CI"), Some("true" | "1"))
            || value("PDD_AGENT_ROLE") == Some("swarm"))
}

#[derive(Default, Serialize, Deserialize)]
struct Ledger {
    units: BTreeMap<String, Counter>,
    spent: BTreeMap<String, u64>,
}
#[derive(Default, Serialize, Deserialize)]
struct Counter {
    revision: String,
    runs: BTreeSet<String>,
    edited: u64,
    #[serde(default)]
    advisory: u64,
    failure: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Gate {
    pub count: usize,
    pub advisory: u64,
    pub action: &'static str,
    pub failure: Option<String>,
}

fn transaction<T>(ws: &Workspace, f: impl FnOnce(&mut Ledger) -> T) -> io::Result<T> {
    let _guard = lock(&ws.state_dir().join("frequency.lock"))?;
    let path = ws.state_dir().join("frequency.json");
    let mut ledger = read(&path)?.unwrap_or_default();
    let result = f(&mut ledger);
    save(&path, &ledger)?;
    Ok(result)
}
fn key(ws: &Workspace, pin: &Snapshot) -> String {
    format!("{}/{}", ws.id(), pin.unit().owner())
}
pub fn observe(
    ws: &Workspace,
    pin: &Snapshot,
    state: State,
    options: &Options,
    now: u64,
    edited: u64,
    reserve: bool,
) -> io::Result<Gate> {
    let rev = revision(pin);
    transaction(ws, |ledger| {
        let c = ledger.units.entry(key(ws, pin)).or_default();
        if c.revision != rev {
            *c = Counter {
                revision: rev.clone(),
                edited,
                ..Default::default()
            };
        }
        c.edited = c.edited.max(edited);
        let eligible = matches!(state, State::PromptOnly | State::Stale) && !options.excluded;
        if eligible && !options.explicit {
            if let Some(id) = options.run_id.as_ref().filter(|s| !s.is_empty()) {
                c.runs.insert(id.clone());
            }
        }
        let spent = ledger.spent.entry(ws.id().into()).or_default();
        let action = if !eligible || options.cap.is_some_and(|cap| *spent >= cap) {
            "skip"
        } else if options.explicit {
            "build"
        } else if options.disabled || options.consumer || c.failure.is_some() {
            "skip"
        } else if c.runs.len() < 3 || now.saturating_sub(c.edited) < 30 {
            "wait"
        } else {
            "build"
        };
        if reserve && action == "build" {
            *spent = spent.saturating_add(1)
        }
        if let Some(h) = options.compile_hints.as_ref().filter(|h| h.revision == rev) {
            c.advisory = h.count;
        }
        Gate {
            action,
            count: c.runs.len(),
            failure: c.failure.clone(),
            advisory: c.advisory,
        }
    })
}
pub(super) fn failure(ws: &Workspace, pin: &Snapshot, reason: Option<String>) -> io::Result<()> {
    transaction(ws, |l| {
        if let Some(c) = l
            .units
            .get_mut(&key(ws, pin))
            .filter(|c| c.revision == revision(pin))
        {
            c.failure = reason;
        }
    })
}
pub fn last_edit(ws: &Workspace, pin: &Snapshot) -> io::Result<u64> {
    let u = pin.unit();
    u.has_owner()
        .then_some(u.owner())
        .into_iter()
        .chain(
            u.contracts()
                .iter()
                .chain(u.inputs())
                .chain(u.owned())
                .map(String::as_str),
        )
        .try_fold(0, |last, p| {
            Ok(last.max(
                ws.root()
                    .join(p)
                    .metadata()?
                    .modified()?
                    .duration_since(UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_secs(),
            ))
        })
}
pub fn run_id() -> String {
    uuid::Uuid::new_v4().to_string()
}

/// Optional hosted history can refine reporting only. No network call here.
pub fn advisory(
    root: &std::path::Path,
    env: &BTreeMap<String, String>,
    pin: &Snapshot,
) -> Option<Hint> {
    let state =
        crate::client::auth::resolve_runtime_state_dir(env, Some(root), false, true).ok()?;
    let batch = crate::compiled_test::target_both::read_last_batch_id(&state, root)?;
    if !batch
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_'))
    {
        return None;
    }
    let summary: serde_json::Value =
        read(&state.join("batches").join(batch).join("summary.json")).ok()??;
    let hints = &summary["compile_hints"];
    let rev = revision(pin);
    hints
        .as_array()
        .into_iter()
        .flatten()
        .chain(std::iter::once(hints))
        .filter_map(|v| serde_json::from_value::<Hint>(v.clone()).ok())
        .find(|h| h.revision == rev)
}
pub fn status(ws: &Workspace, pin: &Snapshot) -> io::Result<serde_json::Value> {
    let ledger: Ledger = read(&ws.state_dir().join("frequency.json"))?.unwrap_or_default();
    let c = ledger
        .units
        .get(&key(ws, pin))
        .filter(|c| c.revision == revision(pin));
    Ok(
        serde_json::json!({"revision":revision(pin),"count":c.map_or(0,|c|c.runs.len()),"advisory":c.map_or(0,|c|c.advisory),"failure":c.and_then(|c|c.failure.as_ref()),"last_edit":c.map(|c|c.edited)}),
    )
}

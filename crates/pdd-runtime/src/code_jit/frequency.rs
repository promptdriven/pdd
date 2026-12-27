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
    /// Revision-specific persistent failure map keyed by `<ws>/<owner>/<effective_rev>` so
    /// out-of-order older flights can never overwrite a newer revision's counter state (P1-7).
    #[serde(default)]
    failed_revisions: BTreeMap<String, String>,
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
fn rev_key(ws: &Workspace, pin: &Snapshot, effective_rev: &str) -> String {
    format!("{}/{}/{}", ws.id(), pin.unit().owner(), effective_rev)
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
    observe_revision(ws, pin, &rev, state, options, now, edited, reserve)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn observe_revision(
    ws: &Workspace,
    pin: &Snapshot,
    effective_rev: &str,
    state: State,
    options: &Options,
    now: u64,
    edited: u64,
    reserve: bool,
) -> io::Result<Gate> {
    let rkey = rev_key(ws, pin, effective_rev);
    transaction(ws, |ledger| {
        let rev_failed = ledger.failed_revisions.get(&rkey).cloned();
        let c = ledger.units.entry(key(ws, pin)).or_default();
        if c.revision != effective_rev {
            // Preserve the real edit timestamp whenever filesystem mtimes actually advanced
            // past the prior revision's edit time; fall back to observation time `now` ONLY
            // when an edit time cannot be established (e.g., input file deletion where
            // remaining mtimes did not advance) (P1-12).
            let transition_edited = if c.revision.is_empty() || edited > c.edited {
                edited
            } else {
                now
            };
            *c = Counter {
                revision: effective_rev.to_owned(),
                edited: transition_edited,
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
        } else if options.disabled
            || options.consumer
            || c.failure.is_some()
            || rev_failed.is_some()
        {
            "skip"
        } else if c.runs.len() < 3 || now.saturating_sub(c.edited) < 30 {
            "wait"
        } else {
            "build"
        };
        if reserve && action == "build" {
            *spent = spent.saturating_add(1)
        }
        // P2-1: Bind advisory strictly to `effective_rev` so helper/Story edits never display
        // stale advisory counts from an earlier effective revision.
        c.advisory = options
            .compile_hints
            .as_ref()
            .filter(|h| h.revision == effective_rev)
            .map_or(0, |h| h.count);
        Gate {
            action,
            count: c.runs.len(),
            failure: c.failure.clone().or(rev_failed),
            advisory: c.advisory,
        }
    })
}

pub(super) fn failure_revision(
    ws: &Workspace,
    pin: &Snapshot,
    effective_rev: &str,
    reason: Option<String>,
) -> io::Result<()> {
    let ukey = key(ws, pin);
    let rkey = rev_key(ws, pin, effective_rev);
    let prefix = format!("{ukey}/");
    transaction(ws, |ledger| {
        match &reason {
            Some(msg) => {
                ledger.failed_revisions.insert(rkey.clone(), msg.clone());
                // Bound stored historical failures per unit to 64 entries.
                let unit_keys: Vec<String> = ledger
                    .failed_revisions
                    .keys()
                    .filter(|k| k.starts_with(&prefix) && *k != &rkey)
                    .cloned()
                    .collect();
                if unit_keys.len() >= 64 {
                    let drop_n = unit_keys.len() - 63;
                    for old_k in unit_keys.into_iter().take(drop_n) {
                        ledger.failed_revisions.remove(&old_k);
                    }
                }
            }
            None => {
                ledger.failed_revisions.remove(&rkey);
            }
        }
        // P1-7: Update active Counter ONLY if it belongs to this exact `effective_rev` (or is
        // brand-new), NEVER overwriting a newer revision's run history or edit timestamp!
        let c = ledger.units.entry(ukey).or_default();
        if c.revision.is_empty() {
            c.revision = effective_rev.to_owned();
            c.failure = reason;
        } else if c.revision == effective_rev {
            c.failure = reason;
        }
    })
}

pub(super) fn has_failure(ws: &Workspace, pin: &Snapshot, effective_rev: &str) -> io::Result<bool> {
    let path = ws.state_dir().join("frequency.json");
    let ledger: Ledger = read(&path)?.unwrap_or_default();
    let rkey = rev_key(ws, pin, effective_rev);
    if ledger.failed_revisions.contains_key(&rkey) {
        return Ok(true);
    }
    Ok(ledger
        .units
        .get(&key(ws, pin))
        .is_some_and(|c| c.revision == effective_rev && c.failure.is_some()))
}

pub fn last_edit(ws: &Workspace, pin: &Snapshot) -> io::Result<u64> {
    last_edit_with_extras(ws, pin, std::iter::empty::<&str>())
}

pub(super) fn last_edit_with_extras<'a>(
    ws: &Workspace,
    pin: &'a Snapshot,
    extras: impl IntoIterator<Item = &'a str>,
) -> io::Result<u64> {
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
        .chain(extras)
        .try_fold(0, |last, p| {
            let mtime = match ws.root().join(p).metadata() {
                Ok(meta) => meta
                    .modified()?
                    .duration_since(UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_secs(),
                Err(e) if e.kind() == io::ErrorKind::NotFound => 0,
                Err(e) => return Err(e),
            };
            Ok(last.max(mtime))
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
    advisory_for_revision(root, env, pin, None)
}

/// Match hosted advisory hints against the workspace's effective revision (falling back to the
/// server-known base `revision(pin)` only when bound to the caller's `effective_rev`) so
/// `observe_revision` never discards valid hosted hints (P2-1).
pub fn advisory_for_workspace(
    ws: &Workspace,
    env: &BTreeMap<String, String>,
    pin: &Snapshot,
) -> Option<Hint> {
    let effective_rev = super::builder::effective_revision(ws, pin).ok();
    advisory_for_revision(ws.root(), env, pin, effective_rev.as_deref())
}

fn advisory_for_revision(
    root: &std::path::Path,
    env: &BTreeMap<String, String>,
    pin: &Snapshot,
    effective_rev: Option<&str>,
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
    let base_rev = revision(pin);
    let parsed: Vec<Hint> = hints
        .as_array()
        .into_iter()
        .flatten()
        .chain(std::iter::once(hints))
        .filter_map(|v| serde_json::from_value::<Hint>(v.clone()).ok())
        .collect();
    if let Some(eff) = effective_rev {
        if let Some(h) = parsed.iter().find(|h| h.revision == eff) {
            return Some(h.clone());
        }
        return parsed
            .into_iter()
            .find(|h| h.revision == base_rev)
            .map(|h| Hint {
                revision: eff.to_owned(),
                count: h.count,
            });
    }
    parsed.into_iter().find(|h| h.revision == base_rev)
}

pub fn status(ws: &Workspace, pin: &Snapshot) -> io::Result<serde_json::Value> {
    let effective_rev = super::builder::effective_revision(ws, pin)?;
    status_revision(ws, pin, &effective_rev)
}

pub(super) fn status_revision(
    ws: &Workspace,
    pin: &Snapshot,
    effective_rev: &str,
) -> io::Result<serde_json::Value> {
    let ledger: Ledger = read(&ws.state_dir().join("frequency.json"))?.unwrap_or_default();
    let c = ledger
        .units
        .get(&key(ws, pin))
        .filter(|c| c.revision == effective_rev);
    // P2-2: Surface historical revision-keyed failures alongside active Counter failures so
    // `jit status` always matches automatic failure suppression.
    let failure = c.and_then(|c| c.failure.as_ref()).or_else(|| {
        ledger
            .failed_revisions
            .get(&rev_key(ws, pin, effective_rev))
    });
    Ok(serde_json::json!({
        "revision": effective_rev,
        "count": c.map_or(0, |c| c.runs.len()),
        "advisory": c.map_or(0, |c| c.advisory),
        "failure": failure,
        "last_edit": c.map(|c| c.edited)
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use pdd_core::code_jit::{Binding, Unit};
    use std::collections::BTreeSet;

    #[test]
    fn quiet_clock_uses_actual_edit_time_when_known_and_falls_back_on_deletion() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("repo");
        let state = tmp.path().join("state");
        std::fs::create_dir_all(root.join("prompts")).unwrap();
        std::fs::create_dir_all(&state).unwrap();
        std::fs::write(root.join("prompts/add.prompt.md"), "# Add v1\n").unwrap();
        let ws = Workspace::at(
            &root,
            &state,
            BTreeMap::from([(
                "prompts/add.prompt.md".into(),
                Binding {
                    kind: "cli".into(),
                    build: vec![],
                    start: vec!["python3".into(), "add.py".into()],
                    env: vec![],
                },
            )]),
        )
        .unwrap();
        let unit = Unit::new(
            Some("prompts/add.prompt.md".into()),
            BTreeSet::new(),
            BTreeSet::new(),
            BTreeSet::new(),
        );
        let pin = unit.capture(&root).unwrap();

        // Initial observation at t=100, edited=50.
        let mut opts = Options {
            run_id: Some("r1".into()),
            ..Default::default()
        };
        assert_eq!(
            observe_revision(&ws, &pin, "rev1", State::PromptOnly, &opts, 100, 50, false)
                .unwrap()
                .action,
            "wait"
        );

        // Developer edits at t=120, waits 5 minutes until t=420, then runs 3 times in 2s.
        // Because edited (120) > prior c.edited (50), quiet clock uses real edit time (120):
        // 420 - 120 = 300s >= 30s -> builds immediately on the 3rd run!
        for (idx, now) in [(1, 420), (2, 421), (3, 422)] {
            opts.run_id = Some(format!("v2-{idx}"));
            let g = observe_revision(&ws, &pin, "rev2", State::PromptOnly, &opts, now, 120, false)
                .unwrap();
            if idx < 3 {
                assert_eq!(g.action, "wait");
            } else {
                assert_eq!(
                    g.action, "build",
                    "must respect real edit time 120 vs now 422"
                );
            }
        }

        // Now simulate input deletion: revision changes to rev3, but remaining file mtime
        // did NOT advance (edited=120 <= prior c.edited=120) -> falls back to observation time now=500.
        for (idx, now) in [(1, 500), (2, 501), (3, 502)] {
            opts.run_id = Some(format!("v3-{idx}"));
            let g = observe_revision(&ws, &pin, "rev3", State::PromptOnly, &opts, now, 120, false)
                .unwrap();
            assert_eq!(
                g.action, "wait",
                "deletion with stale mtime must wait 30s from observation"
            );
        }
        // After 30 quiet seconds from observation (530 - 500 == 30), build proceeds.
        opts.run_id = Some("v3-4".into());
        let g =
            observe_revision(&ws, &pin, "rev3", State::PromptOnly, &opts, 530, 120, false).unwrap();
        assert_eq!(g.action, "build");
    }

    #[test]
    fn out_of_order_older_flight_failure_never_overwrites_newer_revision_state() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("repo");
        let state = tmp.path().join("state");
        std::fs::create_dir_all(root.join("prompts")).unwrap();
        std::fs::create_dir_all(&state).unwrap();
        std::fs::write(root.join("prompts/add.prompt.md"), "# Add\n").unwrap();
        let ws = Workspace::at(
            &root,
            &state,
            BTreeMap::from([(
                "prompts/add.prompt.md".into(),
                Binding {
                    kind: "cli".into(),
                    build: vec![],
                    start: vec!["python3".into(), "add.py".into()],
                    env: vec![],
                },
            )]),
        )
        .unwrap();
        let unit = Unit::new(
            Some("prompts/add.prompt.md".into()),
            BTreeSet::new(),
            BTreeSet::new(),
            BTreeSet::new(),
        );
        let pin = unit.capture(&root).unwrap();

        // Revision 2 starts and records 2 distinct runs.
        for id in ["r1", "r2"] {
            let opts = Options {
                run_id: Some(id.into()),
                ..Default::default()
            };
            observe_revision(&ws, &pin, "rev2", State::PromptOnly, &opts, 200, 100, false).unwrap();
        }
        // Out-of-order older flight for `rev1` finishes with an error!
        failure_revision(&ws, &pin, "rev1", Some("stories".into())).unwrap();

        // `rev1` is remembered as failed, AND `rev2` keeps its 2 distinct runs & non-failed status!
        assert!(has_failure(&ws, &pin, "rev1").unwrap());
        assert!(!has_failure(&ws, &pin, "rev2").unwrap());
        let g = observe_revision(
            &ws,
            &pin,
            "rev2",
            State::PromptOnly,
            &Options {
                run_id: Some("r3".into()),
                ..Default::default()
            },
            200,
            100,
            false,
        )
        .unwrap();
        assert_eq!(g.count, 3);
        assert_eq!(g.action, "build");
    }
}

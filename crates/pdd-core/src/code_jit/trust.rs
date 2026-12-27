// Prompt: prompts/cli/code-space-jit.prompt.md

//! Only the host supplies approvals and completed verification outcomes.
//! This module deliberately has no input for repository verification records.
use super::reverse_sync::{reconcile_edit, Edit, History, Outcome, Phase};
use super::{
    tracker::{classify, digest, normalized},
    Decision, Policy, Route, Snapshot,
};
use crate::verification_records::read;
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};
use tempfile::NamedTempFile;

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Binding {
    pub kind: String,
    pub build: Vec<String>,
    pub start: Vec<String>,
    pub env: Vec<String>,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Origin {
    /// Grants approval implicitly. Use only for a build run by PDD on this host.
    LocalPddBuild,
    LocalStoryRun,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
struct Grant {
    commands: String,
    approved: bool,
    generation: u64,
    #[serde(default)]
    verified_stems: BTreeSet<String>,
}
type Grants = BTreeMap<String, Grant>;

#[derive(Clone, Debug, Serialize, Deserialize)]
struct Record {
    workspace: String,
    stem: String,
    commands: String,
    generation: u64,
    prompt_hash: String,
    proof_hash: String,
    verified_at: u64,
    origin: Origin,
    passed: bool,
    baseline: Snapshot,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    prior_passed_baseline: Option<Snapshot>,
}
#[derive(Clone, Debug)]
pub struct Receipt(Record);
impl Receipt {
    pub fn matches(&self, s: &Snapshot) -> bool {
        self.0.passed && self.0.prompt_hash == s.prompt_hash && self.0.proof_hash == s.proof_hash
    }
    pub fn failed(&self, snapshot: &Snapshot) -> bool {
        !self.0.passed && self.0.baseline == *snapshot
    }
    pub fn baseline(&self) -> &Snapshot {
        self.0
            .prior_passed_baseline
            .as_ref()
            .unwrap_or(&self.0.baseline)
    }
    pub fn origin(&self) -> Origin {
        self.0.origin
    }
    pub fn passed(&self) -> bool {
        self.0.passed
    }
}

pub fn classify_code_unit_freshness(
    baseline: Option<&Snapshot>,
    current: Result<&Snapshot, Decision>,
    receipt: Option<&Receipt>,
    policy: Policy,
) -> Decision {
    let now = match current {
        Ok(s) => s,
        Err(d) => return d,
    };
    classify(
        baseline,
        now,
        receipt.is_some_and(|r| r.matches(now)),
        policy,
    )
}

#[derive(Debug)]
pub struct Trust {
    pub ask: bool,
    pub route: Route,
    pub receipt: Option<Receipt>,
    pub prior_baseline: Option<Snapshot>,
    pub lost_baseline: bool,
    pub failed_contract: bool,
}
#[derive(Clone, Debug)]
pub struct Workspace {
    root: PathBuf,
    dir: PathBuf,
    id: String,
    commands: String,
    bindings: BTreeMap<String, Binding>,
}

fn config(root: &Path) -> io::Result<Option<String>> {
    match fs::symlink_metadata(root.join("pdd.json")) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        _ => read(root, "pdd.json")
            .map(|b| Some(normalized(&b)))
            .ok_or_else(|| io::Error::other("unreadable pdd.json")),
    }
}
fn write(path: &Path, value: &impl Serialize) -> io::Result<()> {
    let mut temp = NamedTempFile::new_in(path.parent().unwrap())?;
    serde_json::to_writer(&mut temp, value)?;
    temp.as_file().sync_all()?;
    temp.persist(path)?;
    Ok(())
}
fn load<T: serde::de::DeserializeOwned>(path: &Path) -> io::Result<Option<T>> {
    match File::open(path) {
        Ok(f) if fs::symlink_metadata(path)?.is_file() => Ok(Some(serde_json::from_reader(f)?)),
        Ok(_) => Err(io::Error::other("linked local evidence")),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

impl Workspace {
    /// Read-only check whether this workspace already has stored trust state on disk
    /// (without creating directories), so removing every binding from `pdd.json` still
    /// triggers stored freshness/conflict/lost-baseline checks without touching fresh repos.
    pub fn has_stored_state(root: &Path) -> bool {
        let Ok(canon) = root.canonicalize() else {
            return false;
        };
        let Some(home) = std::env::var_os("XDG_STATE_HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
            .or_else(|| dirs::home_dir().map(|p| p.join(".local/state")))
        else {
            return false;
        };
        let path = home.join("pdd/code-jit/trust.json");
        let Ok(Some(grants)) = load::<Grants>(&path) else {
            return false;
        };
        let id = digest(canon.as_os_str().as_encoded_bytes());
        grants.contains_key(&id)
    }

    pub fn open(root: &Path, bindings: BTreeMap<String, Binding>) -> io::Result<Self> {
        let home = std::env::var_os("XDG_STATE_HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
            .or_else(|| dirs::home_dir().map(|p| p.join(".local/state")))
            .ok_or_else(|| io::Error::other("missing state directory"))?;
        Self::at(root, &home, bindings)
    }
    /// state_home is a host path, never a project setting.
    pub fn at(
        root: &Path,
        state_home: &Path,
        bindings: BTreeMap<String, Binding>,
    ) -> io::Result<Self> {
        let root = root.canonicalize()?;
        let dir = state_home.join("pdd/code-jit");
        if dir.starts_with(&root) {
            return Err(io::Error::other("state inside workspace"));
        }
        fs::create_dir_all(&dir)?;
        let dir = dir.canonicalize()?;
        if dir.starts_with(&root) || dir.ancestors().any(|p| p.join(".git").exists()) {
            return Err(io::Error::other("state inside checkout"));
        }
        for name in ["receipts", "builds", "edits"] {
            let sub = dir.join(name);
            fs::create_dir_all(&sub)?;
            if sub.canonicalize()? != sub {
                return Err(io::Error::other("linked state directory"));
            }
        }
        let id = digest(root.as_os_str().as_encoded_bytes());
        let commands = Self::fingerprint(&root, &bindings)?;
        Ok(Self {
            root,
            dir,
            id,
            bindings,
            commands,
        })
    }
    fn fingerprint(root: &Path, bindings: &BTreeMap<String, Binding>) -> io::Result<String> {
        Ok(digest(serde_json::to_vec(&(bindings, config(root)?))?))
    }
    pub fn root(&self) -> &Path {
        &self.root
    }
    pub fn binding(&self, stem: &str) -> io::Result<&Binding> {
        self.bindings
            .get(stem)
            .filter(|b| b.start.first().is_some_and(|s| !s.trim().is_empty()))
            .ok_or_else(|| io::Error::other("missing-binding"))
    }
    fn key(&self, stem: &str) -> String {
        digest(serde_json::to_vec(&(&self.id, stem)).unwrap())
    }
    fn path(&self, stem: &str) -> PathBuf {
        self.dir
            .join("receipts")
            .join(format!("{}.json", self.key(stem)))
    }
    pub fn build_dir(&self, stem: &str) -> PathBuf {
        self.dir
            .join("builds")
            .join(self.key(stem))
            .join(&self.commands)
    }
    fn checkpoint(&self, stem: &str) -> PathBuf {
        self.dir
            .join("edits")
            .join(format!("{}.json", self.key(stem)))
    }
    pub fn history(&self, stem: &str) -> io::Result<Option<History>> {
        load(&self.checkpoint(stem))
    }
    /// Serialize save, resume and worker events against the last local checkpoint.
    /// The host supplies Snapshot::code_revision() as code revision for pinned development calls.
    pub fn reconcile(&self, edit: Edit, reserve: impl FnOnce() -> bool) -> io::Result<Outcome> {
        let _lock = self.lock()?;
        if self
            .history(&edit.prior.unit)?
            .is_some_and(|h| h != edit.prior)
        {
            return Err(io::Error::other("obsolete"));
        }
        let outcome = reconcile_edit(edit, reserve);
        self.remove_receipts(&outcome.invalidated)?;
        write(&self.checkpoint(&outcome.snapshot.unit), &outcome.snapshot)?;
        Ok(outcome)
    }
    fn lock(&self) -> io::Result<File> {
        let file = File::options()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(self.dir.join("trust.lock"))?;
        file.lock()?;
        if Self::fingerprint(&self.root, &self.bindings)? != self.commands {
            return Err(io::Error::other("changed-binding"));
        }
        Ok(file)
    }
    fn grant(&self, approve: bool) -> io::Result<(Grant, bool)> {
        let path = self.dir.join("trust.json");
        let mut grants: Grants = load(&path)?.unwrap_or_default();
        let old = grants.get(&self.id);
        let changed = old.is_none_or(|g| g.commands != self.commands);
        let grant = if changed {
            Grant {
                commands: self.commands.clone(),
                approved: approve,
                generation: old.map_or(1, |g| g.generation + 1),
                // Preserve prior verified stems across command changes so a deleted
                // receipt cannot be disguised as a clean first run by editing pdd.json.
                verified_stems: old.map_or_else(BTreeSet::new, |g| g.verified_stems.clone()),
            }
        } else {
            let mut g = old.unwrap().clone();
            g.approved |= approve;
            g
        };
        if changed || old.is_some_and(|g| g.approved != grant.approved) {
            grants.insert(self.id.clone(), grant.clone());
            write(&path, &grants)?;
        }
        Ok((grant, changed && !approve))
    }
    pub fn approve(&self) -> io::Result<()> {
        let _lock = self.lock()?;
        self.grant(true).map(|_| ())
    }
    pub fn workspace_trust(&self, stem: &str, now: &Snapshot) -> io::Result<Trust> {
        self.binding(stem)?;
        let _lock = self.lock()?;
        let (grant, ask) = self.grant(false)?;
        self.evaluate_trust(stem, now, &grant, ask)
    }

    /// Inspect stored receipt, prior baseline, lost-baseline evidence, and reverse-sync
    /// history for a unit even when it has no executable local binding (e.g. `interpret_only`),
    /// so higher-priority guards (`failed-contract`, `conflict`, `unknown`, `ci-stale`) cannot
    /// be bypassed by toggling `"interpret_only": true`.
    pub fn inspect_stored_trust(&self, stem: &str, now: &Snapshot) -> io::Result<Trust> {
        let _lock = self.lock()?;
        let path = self.dir.join("trust.json");
        let grants: Grants = load(&path)?.unwrap_or_default();
        let grant = grants.get(&self.id).cloned().unwrap_or(Grant {
            commands: self.commands.clone(),
            approved: false,
            generation: 1,
            verified_stems: BTreeSet::new(),
        });
        self.evaluate_trust(stem, now, &grant, false)
    }

    fn evaluate_trust(
        &self,
        stem: &str,
        now: &Snapshot,
        grant: &Grant,
        ask: bool,
    ) -> io::Result<Trust> {
        let stored_record =
            load::<Record>(&self.path(stem))?.filter(|r| r.workspace == self.id && r.stem == stem);
        let has_any_record = stored_record.is_some();
        // A known failed contract on the exact same prompt + owned implementation bytes
        // must remain blocked even if `pdd.json` commands/env changed before re-approval.
        let failed_contract = stored_record
            .as_ref()
            .is_some_and(|r| !r.passed && r.baseline.same_contract_inputs(now));
        let prior_baseline = stored_record.as_ref().and_then(|r| {
            if r.passed {
                Some(r.baseline.clone())
            } else {
                r.prior_passed_baseline.clone()
            }
        });
        let history = self.history(stem)?;
        let lost_baseline =
            !has_any_record && history.is_none() && grant.verified_stems.contains(stem);
        if lost_baseline {
            return Ok(Trust {
                ask: false,
                route: Route::Blocked,
                receipt: None,
                prior_baseline,
                lost_baseline: true,
                failed_contract: false,
            });
        }
        if !grant.approved {
            return Ok(Trust {
                ask,
                route: if failed_contract {
                    Route::Blocked
                } else {
                    Route::Interpreter
                },
                receipt: None,
                prior_baseline,
                lost_baseline: false,
                failed_contract,
            });
        }
        if let Some(h) = &history {
            if matches!(h.phase, Phase::Blocked | Phase::Conflict | Phase::Held)
                || matches!(
                    h.state,
                    super::State::MissingOrUnknown | super::State::Stale
                )
            {
                return Ok(Trust {
                    ask: false,
                    route: Route::Blocked,
                    receipt: None,
                    prior_baseline,
                    lost_baseline: false,
                    failed_contract,
                });
            }
        }
        let receipt = stored_record
            .filter(|r| {
                (r.passed || r.baseline == *now || r.prior_passed_baseline.is_some())
                    && r.commands == self.commands
                    && r.generation == grant.generation
            })
            .map(Receipt);
        let is_failed = failed_contract || receipt.as_ref().is_some_and(|r| r.failed(now));
        let ready = !is_failed
            && receipt.as_ref().is_some_and(|r| r.matches(now))
            && now.current(&self.root);
        Ok(Trust {
            ask: false,
            route: if is_failed {
                Route::Blocked
            } else if ready {
                Route::Local
            } else {
                Route::LocalStories
            },
            receipt,
            prior_baseline,
            lost_baseline: false,
            failed_contract: is_failed,
        })
    }
    /// Host callback after a passing build or local Stories, never a development turn.
    pub fn record_pass(&self, stem: &str, pinned: &Snapshot, origin: Origin) -> io::Result<()> {
        self.record_result(stem, pinned, origin, true)
    }

    /// Keep the failed contract pinned to these exact bytes and local grant.
    pub fn record_failure(&self, stem: &str, pinned: &Snapshot) -> io::Result<()> {
        self.record_result(stem, pinned, Origin::LocalStoryRun, false)
    }

    fn record_result(
        &self,
        stem: &str,
        pinned: &Snapshot,
        origin: Origin,
        passed: bool,
    ) -> io::Result<()> {
        self.binding(stem)?;
        let _lock = self.lock()?;
        if !pinned.current(&self.root) {
            return Err(io::Error::other("obsolete"));
        }
        if self.history(stem)?.is_some_and(|h| h.phase != Phase::Idle) {
            return Err(io::Error::other("intent-required"));
        }
        let (grant, _) = self.grant(origin == Origin::LocalPddBuild)?;
        if !grant.approved {
            return Err(io::Error::other("permission"));
        }
        let prior_passed_baseline = if passed {
            None
        } else {
            // Preserve the last passing baseline even across command re-approvals
            // (`commands` / `generation` changes) so a failed run after re-approval
            // cannot erase freshness or conflict baselines.
            load::<Record>(&self.path(stem))?
                .filter(|old| old.workspace == self.id && old.stem == stem)
                .and_then(|old| {
                    if old.passed {
                        Some(old.baseline)
                    } else {
                        old.prior_passed_baseline
                    }
                })
        };
        write(
            &self.path(stem),
            &Record {
                workspace: self.id.clone(),
                stem: stem.into(),
                commands: self.commands.clone(),
                generation: grant.generation,
                prompt_hash: pinned.prompt_hash.clone(),
                proof_hash: pinned.proof_hash.clone(),
                verified_at: SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map_err(io::Error::other)?
                    .as_secs(),
                passed,
                origin,
                baseline: pinned.clone(),
                prior_passed_baseline,
            },
        )?;
        if passed && !grant.verified_stems.contains(stem) {
            let grant_path = self.dir.join("trust.json");
            let mut grants: Grants = load(&grant_path)?.unwrap_or_default();
            if let Some(entry) = grants.get_mut(&self.id) {
                if entry.generation == grant.generation {
                    entry.verified_stems.insert(stem.to_owned());
                    write(&grant_path, &grants)?;
                }
            }
        }
        Ok(())
    }
    pub fn invalidate(&self, stems: &[String]) -> io::Result<()> {
        let _lock = self.lock()?;
        self.remove_receipts(stems)?;
        let grant_path = self.dir.join("trust.json");
        let mut grants: Grants = load(&grant_path)?.unwrap_or_default();
        if let Some(entry) = grants.get_mut(&self.id) {
            let mut changed = false;
            for stem in stems {
                changed |= entry.verified_stems.remove(stem);
            }
            if changed {
                write(&grant_path, &grants)?;
            }
        }
        Ok(())
    }
    fn remove_receipts(&self, stems: &[String]) -> io::Result<()> {
        for stem in stems {
            if let Err(e) = fs::remove_file(self.path(stem)) {
                if e.kind() != io::ErrorKind::NotFound {
                    return Err(e);
                }
            }
        }
        Ok(())
    }
}

pub fn try_environment(
    allowed: &[String],
    ambient: &BTreeMap<String, String>,
    scratch: &Path,
) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    #[cfg(unix)]
    env.insert("PATH".into(), "/usr/local/bin:/usr/bin:/bin".into());
    #[cfg(windows)]
    if let Some(root) = std::env::var_os("SystemRoot") {
        env.insert("SystemRoot".into(), root.to_string_lossy().into_owned());
        env.insert(
            "PATH".into(),
            PathBuf::from(root)
                .join("System32")
                .to_string_lossy()
                .into_owned(),
        );
    }
    env.extend(
        allowed
            .iter()
            .filter_map(|k| ambient.get(k).map(|v| (k.clone(), v.clone()))),
    );
    env.insert(
        "PDD_SCRATCH_DB".into(),
        scratch.join("test.sqlite").to_string_lossy().into_owned(),
    );
    env
}

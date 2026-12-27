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

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum ContextScope {
    #[default]
    Workspace,
    Unit,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct FileStatEntry {
    dev: u64,
    ino: u64,
    size: u64,
    mtime_nanos: i128,
    ctime_nanos: i128,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct ContextFastManifest {
    recorded_at_secs: u64,
    toolchain_id: String,
    #[serde(default)]
    extra_story_paths: Vec<String>,
    files: BTreeMap<String, FileStatEntry>,
    /// Exact SHA-256 digests for any files whose mtime/ctime fell in `recorded_at_secs`
    /// (racy-git smudge set), so same-second files are still content-verified while older
    /// unchanged files are validated in O(stat) without reading bytes (P1-12).
    #[serde(default)]
    racy_hashes: BTreeMap<String, String>,
}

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
    #[serde(default)]
    prompt_text: Option<String>,
    #[serde(default)]
    context_digest: Option<String>,
    #[serde(default)]
    context_scope: ContextScope,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    context_manifest: Option<ContextFastManifest>,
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
    /// Exact local bytes used for incremental promotion, including line endings.
    pub fn prompt_text(&self) -> Option<&str> {
        self.0.prompt_text.as_deref()
    }
    pub fn origin(&self) -> Origin {
        self.0.origin
    }
    pub fn passed(&self) -> bool {
        self.0.passed
    }
    /// Digest of verified workspace inputs and Stories captured with this receipt.
    pub fn context_digest(&self) -> Option<&str> {
        self.0.context_digest.as_deref()
    }
    /// Returns true if this receipt was verified against full workspace + Story + toolchain
    /// context (via `record_pass_with_context`) rather than unit-only scope (`record_pass`).
    pub fn is_workspace_scoped(&self) -> bool {
        self.0.context_scope == ContextScope::Workspace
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
        Ok(f) if fs::symlink_metadata(path)?.is_file() => {
            Ok(Some(serde_json::from_reader(io::BufReader::new(f))?))
        }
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
    pub fn state_dir(&self) -> &Path {
        &self.dir
    }
    pub fn id(&self) -> &str {
        &self.id
    }
    pub fn commands_fingerprint(&self) -> &str {
        &self.commands
    }
    /// Recompute command trust after installing a reviewed configuration.
    pub fn rebound(&self, stem: &str, binding: Binding) -> io::Result<Self> {
        let mut next = self.clone();
        next.bindings.insert(stem.to_owned(), binding);
        next.commands = Self::fingerprint(&next.root, &next.bindings)?;
        Ok(next)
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
    /// Baseline snapshot stored in the current passing local receipt, if any.
    pub fn recorded_baseline(&self, stem: &str) -> io::Result<Option<Snapshot>> {
        Ok(load::<Record>(&self.path(stem))?
            .filter(|r| r.passed && r.workspace == self.id && r.stem == stem)
            .map(|r| r.baseline))
    }
    /// Extra input paths captured in the current local receipt baseline (such as edited shared files).
    pub fn recorded_inputs(&self, stem: &str) -> io::Result<Vec<String>> {
        Ok(self
            .recorded_baseline(stem)?
            .map(|b| b.unit().inputs().to_vec())
            .unwrap_or_default())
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
    /// Check workspace command approval without requiring a specific prompt binding.
    /// Returns `(approved, ask)` for the current workspace command/config fingerprint.
    pub fn workspace_approval(&self) -> io::Result<(bool, bool)> {
        let _lock = self.lock()?;
        let (grant, ask) = self.grant(false)?;
        Ok((grant.approved, ask))
    }
    pub fn is_approved(&self) -> io::Result<bool> {
        Ok(self.workspace_approval()?.0)
    }
    pub fn workspace_trust(&self, stem: &str, now: &Snapshot) -> io::Result<Trust> {
        self.workspace_trust_with_context(stem, now, None)
    }
    /// Evaluate workspace trust and enforce workspace/Story/toolchain context validity
    /// directly at the core execution-authorization boundary (P1-8).
    /// Legacy contextless receipts (`context_digest: None`) and mismatched digests never receive
    /// `Route::Local`.
    pub fn workspace_trust_with_context(
        &self,
        stem: &str,
        now: &Snapshot,
        expected_context: Option<&str>,
    ) -> io::Result<Trust> {
        let bound = self.binding(stem)?;
        let _lock = self.lock()?;
        let (grant, ask) = self.grant(false)?;
        self.evaluate_trust(
            stem,
            now,
            Some(bound),
            &grant,
            ask,
            expected_context,
            expected_context.is_some(),
        )
    }
    /// Evaluate trust strictly requiring workspace-scoped context validity (P1-4).
    /// Even when `expected_context` is `None`, unit-scoped receipts (`ContextScope::Unit`)
    /// receive `Route::LocalStories` instead of `Route::Local` so promotion and status
    /// agree consistently and migrate unit-scoped receipts via local verification.
    pub fn workspace_trust_requiring_workspace_context(
        &self,
        stem: &str,
        now: &Snapshot,
        expected_context: Option<&str>,
    ) -> io::Result<Trust> {
        let bound = self.binding(stem)?;
        let _lock = self.lock()?;
        let (grant, ask) = self.grant(false)?;
        self.evaluate_trust(stem, now, Some(bound), &grant, ask, expected_context, true)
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
        let bound = self.binding(stem).ok();
        self.evaluate_trust(stem, now, bound, &grant, false, None, false)
    }
    #[allow(clippy::too_many_arguments)]
    fn evaluate_trust(
        &self,
        stem: &str,
        now: &Snapshot,
        bound: Option<&Binding>,
        grant: &Grant,
        ask: bool,
        expected_context: Option<&str>,
        require_workspace_scope: bool,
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
        let matches_now = !is_failed && receipt.as_ref().is_some_and(|r| r.matches(now));
        let context_ok = if matches_now {
            if let Some(r) = receipt.as_ref() {
                if let Some(stored_ctx) = r.context_digest() {
                    if require_workspace_scope && r.0.context_scope != ContextScope::Workspace {
                        false
                    } else if let Some(expected) = expected_context {
                        if stored_ctx != expected {
                            false
                        } else {
                            // Verify live workspace state matches the supplied context (P1-2).
                            let live_matches_fast = r.0.context_scope == ContextScope::Workspace
                                && r.0.context_manifest.as_ref().is_some_and(|m| {
                                    jit_fast_manifest_matches(&self.root, now.unit(), bound, m)
                                });
                            if live_matches_fast {
                                true
                            } else {
                                match r.0.context_scope {
                                    ContextScope::Workspace => {
                                        jit_workspace_context_digest(&self.root, now.unit(), bound)?
                                            == stored_ctx
                                    }
                                    ContextScope::Unit => {
                                        jit_unit_context_digest(&self.root, now.unit(), bound)?
                                            == stored_ctx
                                    }
                                }
                            }
                        }
                    } else {
                        match r.0.context_scope {
                            ContextScope::Workspace => {
                                if r.0.context_manifest.as_ref().is_some_and(|m| {
                                    jit_fast_manifest_matches(&self.root, now.unit(), bound, m)
                                }) {
                                    true
                                } else {
                                    let now_secs = SystemTime::now()
                                        .duration_since(UNIX_EPOCH)
                                        .unwrap_or_default()
                                        .as_secs();
                                    let live_ok = if let Ok((live_digest, fresh_manifest)) =
                                        jit_workspace_context_manifest(
                                            &self.root,
                                            now.unit(),
                                            bound,
                                            now_secs,
                                        ) {
                                        if live_digest == stored_ctx {
                                            // Refresh validated stat manifest so timestamp-only
                                            // churn does not force repeated full hashes on future hits.
                                            let mut updated = r.0.clone();
                                            updated.context_manifest = Some(fresh_manifest);
                                            let _ = write(&self.path(stem), &updated);
                                            true
                                        } else {
                                            false
                                        }
                                    } else {
                                        jit_workspace_context_digest(&self.root, now.unit(), bound)?
                                            == stored_ctx
                                    };
                                    live_ok
                                }
                            }
                            ContextScope::Unit => {
                                jit_unit_context_digest(&self.root, now.unit(), bound)?
                                    == stored_ctx
                            }
                        }
                    }
                } else {
                    false
                }
            } else {
                false
            }
        } else {
            false
        };
        let ready = matches_now && context_ok && now.current(&self.root);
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
        let bound = self.binding(stem)?;
        let ctx = jit_unit_context_digest(&self.root, pinned.unit(), Some(bound))?;
        self.record_result_scoped(stem, pinned, origin, true, Some(ctx), ContextScope::Unit)
    }
    /// Host callback persisting a verified workspace/Story/toolchain context digest.
    pub fn record_pass_with_context(
        &self,
        stem: &str,
        pinned: &Snapshot,
        origin: Origin,
        context_digest: String,
    ) -> io::Result<()> {
        if context_digest.is_empty() {
            return Err(io::Error::other("missing context digest"));
        }
        self.record_result_scoped(
            stem,
            pinned,
            origin,
            true,
            Some(context_digest),
            ContextScope::Workspace,
        )
    }
    /// Keep the failed contract pinned to these exact bytes and local grant.
    pub fn record_failure(&self, stem: &str, pinned: &Snapshot) -> io::Result<()> {
        self.record_result_scoped(
            stem,
            pinned,
            Origin::LocalStoryRun,
            false,
            None,
            ContextScope::Unit,
        )
    }
    fn record_result_scoped(
        &self,
        stem: &str,
        pinned: &Snapshot,
        origin: Origin,
        passed: bool,
        context_digest: Option<String>,
        context_scope: ContextScope,
    ) -> io::Result<()> {
        let bound = self.binding(stem)?.clone();
        let _lock = self.lock()?;
        let prompt_text = passed
            .then(|| {
                pinned
                    .unit()
                    .has_owner()
                    .then(|| pinned.unit().owner())
                    .and_then(|path| read(&self.root, path))
                    .and_then(|bytes| String::from_utf8(bytes).ok())
            })
            .flatten();
        if !pinned.current(&self.root) {
            return Err(io::Error::other("obsolete"));
        }
        if self.history(stem)?.is_some_and(|h| h.phase != Phase::Idle) {
            return Err(io::Error::other("intent-required"));
        }
        let (grant, _) = self.grant(passed && origin == Origin::LocalPddBuild)?;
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
        let verified_at = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(io::Error::other)?
            .as_secs();
        let context_manifest = if passed && context_scope == ContextScope::Workspace {
            context_digest.as_deref().and_then(|expected| {
                jit_workspace_context_manifest(&self.root, pinned.unit(), Some(&bound), verified_at)
                    .ok()
                    .and_then(|(live_digest, manifest)| {
                        (live_digest == expected).then_some(manifest)
                    })
            })
        } else {
            None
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
                verified_at,
                passed,
                origin,
                baseline: pinned.clone(),
                prior_passed_baseline,
                prompt_text,
                context_digest,
                context_scope,
                context_manifest,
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

/// Pure cache/environment directories always skipped at any depth.
pub fn jit_always_skip_dir(part: &str) -> bool {
    matches!(
        part,
        ".venv"
            | "venv"
            | "__pycache__"
            | ".pytest_cache"
            | ".git"
            | ".pdd"
            | "target"
            | "node_modules"
    )
}

/// Top-level output directories that may contain compiled/generated binary artifacts.
/// Nested directories such as `src/bin/` or `tools/build/` are NOT skipped, and tracked
/// source/manifest/prompt/Story files inside top-level `bin/`/`build/`/`dist/`/`out/` are
/// still included (P1-10).
pub fn jit_is_top_level_output_dir(rel_path: &str) -> bool {
    matches!(
        rel_path.split('/').next().unwrap_or(""),
        "dist" | "build" | ".build" | "out" | "bin"
    )
}

/// Backwards-compatible helper identifying pure cache/environment directories.
pub fn jit_artifact_dir(part: &str) -> bool {
    jit_always_skip_dir(part)
}

/// Canonical repository-relative path safe for Code Space JIT tracking (never `.git`,
/// `.pdd`, `target`, `node_modules`, drive letters, or traversals).
pub fn jit_safe_path(path: &str) -> bool {
    pdd_infra::path::is_canonical_repo_path(path)
        && !path.contains(':')
        && !path
            .split('/')
            .any(|part| matches!(part, ".git" | ".pdd" | "target" | "node_modules"))
}

/// Returns true for secret, credential, and private-key files/directories that must
/// never be copied into the throwaway workspace or written by a candidate.
pub fn jit_is_secret_path(path: &str) -> bool {
    let lower_full = path.to_ascii_lowercase();
    if lower_full.contains(".git/credentials")
        || lower_full.ends_with(".cargo/credentials")
        || lower_full.ends_with(".cargo/credentials.toml")
        || lower_full.ends_with(".docker/config.json")
    {
        return true;
    }
    for part in path.split('/') {
        let lower = part.to_ascii_lowercase();
        if lower == ".env"
            || lower.starts_with(".env.")
            || matches!(
                lower.as_str(),
                ".npmrc"
                    | ".yarnrc"
                    | ".yarnrc.yml"
                    | ".netrc"
                    | ".pypirc"
                    | ".gemrc"
                    | ".git-credentials"
                    | ".htpasswd"
                    | ".pgpass"
                    | ".my.cnf"
                    | ".dockercfg"
                    | ".secrets"
                    | ".ssh"
                    | ".aws"
                    | ".gnupg"
                    | ".kube"
                    | ".docker"
                    | ".azure"
                    | ".gcloud"
                    | ".gcp"
                    | "credentials"
                    | "credentials.json"
                    | "credentials.toml"
                    | "credentials.yaml"
                    | "credentials.yml"
                    | "service-account.json"
                    | "service_account.json"
                    | "kubeconfig"
                    | "secrets.json"
                    | "secrets.yaml"
                    | "secrets.yml"
                    | "secrets.toml"
                    | "master.key"
                    | "secret.key"
                    | "private.key"
                    | "application_default_credentials.json"
                    | ".dev.vars"
                    | "auth.json"
                    | "nuget.config"
                    | "token.json"
                    | "tokens.json"
                    | "secret.json"
                    | "secret.yaml"
                    | "secret.yml"
                    | "secret.toml"
                    | "terraform.tfvars"
                    | ".terraform.tfvars"
            )
            || lower.ends_with(".tfvars")
            || ((lower.starts_with("service-account") || lower.starts_with("service_account"))
                && lower.ends_with(".json"))
            || lower.starts_with("id_rsa")
            || lower.starts_with("id_ed25519")
            || lower.starts_with("id_ecdsa")
            || lower.starts_with("id_dsa")
            || lower.ends_with(".pem")
            || lower.ends_with(".key")
            || lower.ends_with(".p12")
            || lower.ends_with(".pfx")
            || lower.ends_with(".jks")
            || lower.ends_with(".keystore")
            || lower.ends_with(".pkcs12")
            || lower.ends_with(".p8")
            || lower.ends_with(".ppk")
            || lower.ends_with(".kdbx")
            || lower.ends_with(".ovpn")
            || lower.ends_with(".age")
            || lower.ends_with(".gpg")
        {
            return true;
        }
    }
    false
}

/// Returns true strictly for Story markdown definitions and scenario JSON files,
/// never for ordinary executable source files placed under `tests/`.
pub fn jit_is_story_or_scenario_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".story.md") || lower.ends_with(".scenario.json") {
        return true;
    }
    if (lower.starts_with("user_stories/") || lower.starts_with("stories/"))
        && lower.ends_with(".md")
    {
        return true;
    }
    if (lower.starts_with("tests/") || lower.starts_with("test/")) && lower.ends_with(".json") {
        return true;
    }
    false
}

pub fn jit_is_ephemeral_file(path: &str) -> bool {
    let Some(filename) = Path::new(path).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    let lower = filename.to_ascii_lowercase();
    if matches!(lower.as_str(), ".ds_store" | "thumbs.db" | ".coverage")
        || lower.starts_with(".pdd-tmp-")
        || lower.starts_with(".pdd-bak-")
        || lower.starts_with(".pdd-rb-")
        || lower.starts_with(".pdd-rbak-")
    {
        return true;
    }
    Path::new(path)
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| {
            matches!(
                ext.to_ascii_lowercase().as_str(),
                "pyc" | "pyo" | "tsbuildinfo" | "swp" | "swo" | "tmp"
            )
        })
}

fn jit_is_unrelated_doc_or_notes_file(path: &str) -> bool {
    if jit_is_story_or_scenario_path(path) {
        return false;
    }
    let lower_full = path.to_ascii_lowercase();
    if lower_full.starts_with("prompts/")
        || lower_full.starts_with("contracts/")
        || lower_full.ends_with(".prompt.md")
    {
        return false;
    }
    let Some(filename) = Path::new(path).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    let lower = filename.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "cmakelists.txt" | "requirements.txt" | "constraints.txt" | "meson_options.txt"
    ) || (lower.starts_with("requirements") && lower.ends_with(".txt"))
    {
        return false;
    }
    lower == "readme"
        || lower.starts_with("readme.")
        || lower == "changelog"
        || lower.starts_with("changelog.")
        || lower == "license"
        || lower.starts_with("license.")
        || lower == "notice"
        || lower.starts_with("notice.")
        || lower.starts_with("contributing.")
        || lower.starts_with("code_of_conduct.")
        || lower == "notes.txt"
}

fn jit_has_source_or_manifest_name(path: &str) -> bool {
    if Path::new(path)
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| {
            matches!(
                ext,
                "rs" | "js"
                    | "cjs"
                    | "mjs"
                    | "jsx"
                    | "ts"
                    | "tsx"
                    | "mts"
                    | "cts"
                    | "py"
                    | "go"
                    | "java"
                    | "cs"
                    | "c"
                    | "cpp"
                    | "cc"
                    | "cxx"
                    | "hpp"
                    | "h"
                    | "swift"
                    | "kt"
                    | "kts"
                    | "sh"
                    | "bash"
            )
        })
    {
        return true;
    }
    let Some(filename) = Path::new(path).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    filename.ends_with(".csproj")
        || filename.ends_with(".sln")
        || matches!(
            filename,
            "Cargo.toml"
                | "package.json"
                | "tsconfig.json"
                | "deno.json"
                | "deno.jsonc"
                | "bun.lock"
                | "bun.lockb"
                | "pyproject.toml"
                | "setup.py"
                | "setup.cfg"
                | "requirements.txt"
                | "Pipfile"
                | "poetry.lock"
                | "go.mod"
                | "pom.xml"
                | "build.gradle"
                | "settings.gradle"
                | "Directory.Build.props"
                | "CMakeLists.txt"
                | "meson.build"
                | "Package.swift"
        )
}

/// Unified workspace-file predicate shared identically across `pdd-core` trust validation
/// and `pdd-runtime` workspace copy/snapshotting.
pub fn jit_is_workspace_input(path: &str) -> bool {
    if !jit_safe_path(path) || jit_is_secret_path(path) || jit_is_ephemeral_file(path) {
        return false;
    }
    if jit_has_source_or_manifest_name(path) || jit_is_story_or_scenario_path(path) {
        return true;
    }
    // Inside top-level generated output dirs (`dist/`, `build/`, `.build/`, `out/`, `bin/`),
    // track ONLY recognized source/manifest/prompt/Story files (never compiled ELF/o/map artifacts) (P1-10).
    if jit_is_top_level_output_dir(path) {
        return path.to_ascii_lowercase().ends_with(".prompt.md");
    }
    !jit_is_unrelated_doc_or_notes_file(path)
}

/// Pure-metadata executable identity (ZERO subprocesses): canonical path, inode/dev (Unix),
/// byte size, mtime nanos, plus SHA-256 content hash for small wrapper scripts (<= 64 KiB) (P1-2, P1-12).
pub fn jit_file_stat_token(path: &Path) -> Option<String> {
    let canon = fs::canonicalize(path).ok()?;
    let meta = fs::metadata(&canon).ok()?;
    if !meta.is_file() {
        return None;
    }
    let mtime_nanos = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    #[cfg(unix)]
    let inode_part = {
        use std::os::unix::fs::MetadataExt;
        format!("{}:{}", meta.dev(), meta.ino())
    };
    #[cfg(not(unix))]
    let inode_part = String::new();
    let content_part = if meta.len() <= 64 * 1024 {
        fs::read(&canon).ok().map(digest).unwrap_or_default()
    } else {
        String::new()
    };
    Some(format!(
        "{}:{}:{}:{}:{}",
        canon.to_string_lossy(),
        inode_part,
        meta.len(),
        mtime_nanos,
        content_part
    ))
}

/// Read active toolchain selector env vars and `$RUSTUP_HOME/settings.toml` using pure
/// metadata/file reads (never spawning external subprocesses) (P1-2).
pub fn jit_toolchain_selector_identity() -> String {
    let env_selectors: Vec<(&str, String)> = [
        "RUSTUP_TOOLCHAIN",
        "PYENV_VERSION",
        "VIRTUAL_ENV",
        "NVM_BIN",
        "NODE_VERSION",
        "GOTOOLCHAIN",
    ]
    .into_iter()
    .filter_map(|k| std::env::var(k).ok().map(|v| (k, v)))
    .collect();
    let rustup_settings = std::env::var_os("RUSTUP_HOME")
        .map(PathBuf::from)
        .or_else(|| dirs::home_dir().map(|h| h.join(".rustup")))
        .map(|rh| rh.join("settings.toml"))
        .and_then(|p| {
            let m = fs::metadata(&p).ok()?;
            if m.is_file() && m.len() <= 64 * 1024 {
                fs::read(&p).ok().map(digest)
            } else {
                None
            }
        });
    digest(serde_json::to_vec(&(env_selectors, rustup_settings)).unwrap_or_default())
}

fn jit_external_tool_identity(root: &Path, argv: &[String]) -> Option<String> {
    let first = argv.first()?;
    let mut prog = first.as_str();
    let base = Path::new(prog)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(prog);
    if base == "env" {
        let mut idx = 1usize;
        while let Some(tok) = argv.get(idx) {
            if tok == "--" {
                idx += 1;
                break;
            }
            if tok.contains('=') && !tok.starts_with('-') {
                idx += 1;
                continue;
            }
            break;
        }
        prog = argv.get(idx)?.as_str();
    }
    if prog.is_empty() || prog.contains('/') || prog.contains('\\') {
        return None;
    }
    let root_c = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        if !dir.is_absolute() {
            continue;
        }
        let dir_c = fs::canonicalize(&dir).unwrap_or(dir);
        if dir_c == root_c || dir_c.starts_with(&root_c) {
            continue;
        }
        let cand = dir_c.join(prog);
        if let Some(tok) = jit_file_stat_token(&cand) {
            return Some(format!("{prog}={tok}"));
        }
        #[cfg(windows)]
        {
            for ext in ["exe", "cmd", "bat"] {
                let with_ext = dir_c.join(format!("{prog}.{ext}"));
                if let Some(tok) = jit_file_stat_token(&with_ext) {
                    return Some(format!("{prog}={tok}"));
                }
            }
        }
    }
    Some(format!("{prog}=missing"))
}

/// Deterministic identity of the active Prompt Interpreter service endpoint and runtime client
/// binary (P1-3), computed without spawning subprocesses.
pub fn jit_interpreter_service_identity() -> String {
    let runtime_url = std::env::var("PDD_RUNTIME_URL")
        .ok()
        .map(|s| s.trim().to_owned())
        .filter(|s| !s.is_empty());
    let interp_url = std::env::var("PDD_INTERPRETER_URL")
        .ok()
        .map(|s| s.trim().to_owned())
        .filter(|s| !s.is_empty());
    let runtime_client = std::env::var_os("PDD_RUNTIME_CLIENT_PATH")
        .map(PathBuf::from)
        .and_then(|p| jit_file_stat_token(&p))
        .unwrap_or_default();
    digest(serde_json::to_vec(&(runtime_url, interp_url, runtime_client)).unwrap_or_default())
}

/// Deterministic identity of the active verification engine, Interpreter service endpoint, and
/// resolved external binding toolchain executables (P1-9, P1-3), computed without spawning subprocesses.
pub fn jit_binding_toolchain_identity(root: &Path, binding: Option<&Binding>) -> String {
    let service_id = jit_interpreter_service_identity();
    let selectors = jit_toolchain_selector_identity();
    let build_tool = binding.and_then(|b| jit_external_tool_identity(root, &b.build));
    let start_tool = binding.and_then(|b| jit_external_tool_identity(root, &b.start));
    digest(
        serde_json::to_vec(&(
            env!("CARGO_PKG_VERSION"),
            std::env::consts::OS,
            std::env::consts::ARCH,
            service_id,
            selectors,
            build_tool,
            start_tool,
        ))
        .unwrap_or_default(),
    )
}

/// Deterministic context digest derived strictly from pre-captured workspace inputs,
/// Story/scenario digests, and resolved binding/verifier toolchain identity.
pub fn jit_context_digest_from(
    ws_inputs: &BTreeMap<String, String>,
    stories: &BTreeMap<String, String>,
    root: &Path,
    binding: Option<&Binding>,
) -> io::Result<String> {
    let tool_id = jit_binding_toolchain_identity(root, binding);
    Ok(digest(serde_json::to_vec(&(ws_inputs, stories, tool_id))?))
}

fn jit_file_hash(root: &Path, path: &str) -> io::Result<Option<String>> {
    if !jit_safe_path(path) {
        return Err(io::Error::other("unsafe target"));
    }
    let mut file = root.to_path_buf();
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        file.push(part);
        let meta = match file.symlink_metadata() {
            Ok(meta) => meta,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        if parts.peek().is_some() {
            if !meta.is_dir() {
                return Err(io::Error::other("conflict"));
            }
        } else if !meta.is_file() {
            return Err(io::Error::other("conflict"));
        }
    }
    Ok(Some(digest(fs::read(file)?)))
}

#[cfg(unix)]
fn file_stat_entry(meta: &fs::Metadata) -> Option<FileStatEntry> {
    use std::os::unix::fs::MetadataExt;
    if !meta.is_file() {
        return None;
    }
    let mtime_nanos = (meta.mtime() as i128) * 1_000_000_000 + (meta.mtime_nsec() as i128);
    let ctime_nanos = (meta.ctime() as i128) * 1_000_000_000 + (meta.ctime_nsec() as i128);
    Some(FileStatEntry {
        dev: meta.dev(),
        ino: meta.ino(),
        size: meta.size(),
        mtime_nanos,
        ctime_nanos,
    })
}

#[cfg(unix)]
fn stat_no_symlinks(root: &Path, path: &str) -> io::Result<Option<FileStatEntry>> {
    if !jit_safe_path(path) {
        return Err(io::Error::other("unsafe target"));
    }
    let mut file = root.to_path_buf();
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        file.push(part);
        let meta = match file.symlink_metadata() {
            Ok(meta) => meta,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        if parts.peek().is_some() {
            if !meta.is_dir() {
                return Err(io::Error::other("conflict"));
            }
        } else {
            return Ok(file_stat_entry(&meta));
        }
    }
    Ok(None)
}

#[cfg(unix)]
fn jit_workspace_context_manifest(
    root: &Path,
    unit: &super::Unit,
    binding: Option<&Binding>,
    recorded_at_secs: u64,
) -> io::Result<(String, ContextFastManifest)> {
    let mut ws_inputs = BTreeMap::new();
    let mut stories = BTreeMap::new();
    let mut file_stats = BTreeMap::new();
    let mut extra_story_paths = Vec::new();
    let unit_paths = unit
        .has_owner()
        .then_some(unit.owner())
        .into_iter()
        .chain(
            unit.contracts()
                .iter()
                .chain(unit.owned())
                .chain(unit.inputs())
                .map(String::as_str),
        )
        .chain(["pdd.json"]);
    for path in unit_paths {
        if ws_inputs.contains_key(path) {
            continue;
        }
        if let Some(st) = stat_no_symlinks(root, path)? {
            if let Some(d) = jit_file_hash(root, path)? {
                ws_inputs.insert(path.to_owned(), d);
                file_stats.insert(path.to_owned(), st);
            }
        }
    }
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(root.join(&dir)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound && !dir.as_os_str().is_empty() => {
                continue
            }
            result => result?,
        };
        for entry in entries {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !jit_safe_path(&rel_slash) || jit_is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(jit_artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file() {
                let want_ws =
                    !ws_inputs.contains_key(&rel_slash) && jit_is_workspace_input(&rel_slash);
                let want_story = jit_is_story_or_scenario_path(&rel_slash);
                if !want_ws && !want_story {
                    continue;
                }
                let Ok(meta) = entry.metadata() else { continue };
                let Some(st) = file_stat_entry(&meta) else {
                    continue;
                };
                match fs::read(entry.path()) {
                    Ok(bytes) => {
                        let d = digest(&bytes);
                        if want_ws {
                            ws_inputs.insert(rel_slash.clone(), d.clone());
                        }
                        if want_story {
                            stories.insert(rel_slash.clone(), d);
                        }
                        file_stats.entry(rel_slash).or_insert(st);
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    if let Ok(found) = crate::discovery::discover_project(root, true) {
        for rel in found
            .stories()
            .iter()
            .map(|s| s.path())
            .chain(found.tests().iter().map(|t| t.path()))
        {
            if jit_safe_path(rel) && !jit_is_secret_path(rel) && !stories.contains_key(rel) {
                if let Some(existing) = ws_inputs.get(rel) {
                    stories.insert(rel.to_owned(), existing.clone());
                } else if let Some(st) = stat_no_symlinks(root, rel)? {
                    if let Some(d) = jit_file_hash(root, rel)? {
                        stories.insert(rel.to_owned(), d);
                        file_stats.entry(rel.to_owned()).or_insert(st);
                        extra_story_paths.push(rel.to_owned());
                    }
                }
            }
        }
    }
    extra_story_paths.sort();
    extra_story_paths.dedup();
    let cutoff_nanos = (recorded_at_secs as i128) * 1_000_000_000;
    let mut racy_hashes = BTreeMap::new();
    for (rel, st) in &file_stats {
        if st.mtime_nanos >= cutoff_nanos || st.ctime_nanos >= cutoff_nanos {
            if let Some(d) = ws_inputs.get(rel).or_else(|| stories.get(rel)) {
                racy_hashes.insert(rel.clone(), d.clone());
            }
        }
    }
    let toolchain_id = jit_binding_toolchain_identity(root, binding);
    let ctx_digest = digest(serde_json::to_vec(&(ws_inputs, stories, &toolchain_id))?);
    Ok((
        ctx_digest,
        ContextFastManifest {
            recorded_at_secs,
            toolchain_id,
            extra_story_paths,
            files: file_stats,
            racy_hashes,
        },
    ))
}

#[cfg(not(unix))]
fn jit_workspace_context_manifest(
    _root: &Path,
    _unit: &super::Unit,
    _binding: Option<&Binding>,
    _recorded_at_secs: u64,
) -> io::Result<(String, ContextFastManifest)> {
    Err(io::Error::other("fast stat manifest requires unix ctime"))
}

/// Racy-git-safe stat-only warm validation (ZERO file reads, ZERO SHA-256, ZERO project
/// discovery on verified unchanged trees across separate invocations) (P1-12).
/// Falls back (`false`) to full cryptographic content hashing on ANY file addition, deletion,
/// stat/ctime/inode change, toolchain change, or same-second write (`mtime`/`ctime` >= `recorded_at_secs`).
#[cfg(unix)]
fn jit_fast_manifest_matches(
    root: &Path,
    unit: &super::Unit,
    binding: Option<&Binding>,
    manifest: &ContextFastManifest,
) -> bool {
    if jit_binding_toolchain_identity(root, binding) != manifest.toolchain_id {
        return false;
    }
    let cutoff_nanos = (manifest.recorded_at_secs as i128) * 1_000_000_000;
    let is_safe_unchanged = |rel: &str, live: &FileStatEntry| -> bool {
        let Some(expected) = manifest.files.get(rel) else {
            return false;
        };
        if live != expected {
            return false;
        }
        if live.mtime_nanos < cutoff_nanos && live.ctime_nanos < cutoff_nanos {
            return true;
        }
        // Racy-git smudge check: files touched in the receipt's own second are content-hashed.
        manifest.racy_hashes.get(rel).is_some_and(|expected_hash| {
            jit_file_hash(root, rel).ok().flatten().as_deref() == Some(expected_hash.as_str())
        })
    };
    let mut seen = std::collections::BTreeSet::new();
    let unit_paths = unit
        .has_owner()
        .then_some(unit.owner())
        .into_iter()
        .chain(
            unit.contracts()
                .iter()
                .chain(unit.owned())
                .chain(unit.inputs())
                .map(String::as_str),
        )
        .chain(["pdd.json"])
        .chain(manifest.extra_story_paths.iter().map(String::as_str));
    for path in unit_paths {
        if !seen.insert(path.to_owned()) {
            continue;
        }
        match stat_no_symlinks(root, path) {
            Ok(Some(st)) => {
                if !is_safe_unchanged(path, &st) {
                    return false;
                }
            }
            Ok(None) => {
                if manifest.files.contains_key(path) {
                    return false;
                }
                seen.remove(path);
            }
            Err(_) => return false,
        }
    }
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let Ok(entries) = fs::read_dir(root.join(&dir)) else {
            return false;
        };
        for entry in entries {
            let Ok(entry) = entry else { return false };
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !jit_safe_path(&rel_slash) || jit_is_secret_path(&rel_slash) {
                continue;
            }
            let Ok(ty) = entry.file_type() else {
                return false;
            };
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(jit_artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file() {
                let tracked =
                    jit_is_workspace_input(&rel_slash) || jit_is_story_or_scenario_path(&rel_slash);
                if !tracked || seen.contains(&rel_slash) {
                    continue;
                }
                let Ok(meta) = entry.metadata() else {
                    return false;
                };
                let Some(st) = file_stat_entry(&meta) else {
                    return false;
                };
                if !is_safe_unchanged(&rel_slash, &st) {
                    return false;
                }
                seen.insert(rel_slash);
            }
        }
    }
    seen.len() == manifest.files.len()
}

#[cfg(not(unix))]
fn jit_fast_manifest_matches(
    _root: &Path,
    _unit: &super::Unit,
    _binding: Option<&Binding>,
    _manifest: &ContextFastManifest,
) -> bool {
    false
}

/// Compute the live workspace/Story/toolchain context digest directly at the core trust boundary.
pub fn jit_workspace_context_digest(
    root: &Path,
    unit: &super::Unit,
    binding: Option<&Binding>,
) -> io::Result<String> {
    let mut ws_inputs = BTreeMap::new();
    let unit_paths = unit
        .has_owner()
        .then_some(unit.owner())
        .into_iter()
        .chain(
            unit.contracts()
                .iter()
                .chain(unit.owned())
                .chain(unit.inputs())
                .map(String::as_str),
        )
        .chain(["pdd.json"]);
    for path in unit_paths {
        if ws_inputs.contains_key(path) {
            continue;
        }
        if let Some(d) = jit_file_hash(root, path)? {
            ws_inputs.insert(path.to_owned(), d);
        }
    }
    let mut stories = BTreeMap::new();
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(root.join(&dir)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound && !dir.as_os_str().is_empty() => {
                continue
            }
            result => result?,
        };
        for entry in entries {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !jit_safe_path(&rel_slash) || jit_is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(jit_artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file() {
                let want_ws =
                    !ws_inputs.contains_key(&rel_slash) && jit_is_workspace_input(&rel_slash);
                let want_story = jit_is_story_or_scenario_path(&rel_slash);
                if !want_ws && !want_story {
                    continue;
                }
                match fs::read(entry.path()) {
                    Ok(bytes) => {
                        let d = digest(&bytes);
                        if want_ws {
                            ws_inputs.insert(rel_slash.clone(), d.clone());
                        }
                        if want_story {
                            stories.insert(rel_slash, d);
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
        }
    }
    if let Ok(found) = crate::discovery::discover_project(root, true) {
        for story in found.stories() {
            let rel = story.path();
            if jit_safe_path(rel) && !jit_is_secret_path(rel) && !stories.contains_key(rel) {
                if let Some(existing) = ws_inputs.get(rel) {
                    stories.insert(rel.to_owned(), existing.clone());
                } else if let Some(d) = jit_file_hash(root, rel)? {
                    stories.insert(rel.to_owned(), d);
                }
            }
        }
        for case in found.tests() {
            let rel = case.path();
            if jit_safe_path(rel) && !jit_is_secret_path(rel) && !stories.contains_key(rel) {
                if let Some(existing) = ws_inputs.get(rel) {
                    stories.insert(rel.to_owned(), existing.clone());
                } else if let Some(d) = jit_file_hash(root, rel)? {
                    stories.insert(rel.to_owned(), d);
                }
            }
        }
    }
    jit_context_digest_from(&ws_inputs, &stories, root, binding)
}

/// Compute a unit-scoped context digest covering declared unit files, all discovered Stories
/// and scenarios, and resolved binding/verifier toolchain identity (used by direct `record_pass`
/// callers whose build commands may emit untracked artifacts inside `root`).
pub fn jit_unit_context_digest(
    root: &Path,
    unit: &super::Unit,
    binding: Option<&Binding>,
) -> io::Result<String> {
    let mut stories = BTreeMap::new();
    let owner = unit.has_owner().then(|| unit.owner());
    if let Ok(found) = crate::discovery::discover_project(root, true) {
        let mut story_paths = BTreeSet::new();
        for case in found.tests() {
            let relevant = owner
                .is_none_or(|o| crate::verification_records::scenario_prompts(case).contains(o));
            if !relevant {
                continue;
            }
            let rel = case.path();
            if jit_safe_path(rel) && !jit_is_secret_path(rel) {
                if let Some(d) = jit_file_hash(root, rel)? {
                    stories.insert(rel.to_owned(), d);
                }
            }
            for sp in case.story_paths() {
                story_paths.insert(sp.clone());
            }
        }
        for sp in story_paths {
            if jit_safe_path(&sp) && !jit_is_secret_path(&sp) {
                if let Some(d) = jit_file_hash(root, &sp)? {
                    stories.insert(sp, d);
                }
            }
        }
    }
    let tool_id = jit_binding_toolchain_identity(root, binding);
    Ok(digest(serde_json::to_vec(&(
        unit.owner(),
        unit.owned(),
        unit.contracts(),
        unit.inputs(),
        stories,
        tool_id,
    ))?))
}

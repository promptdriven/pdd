// Prompt: prompts/cli/code-space-jit.prompt.md

pub use super::trust::classify_code_unit_freshness;
use crate::{
    discovery::DiscoveredProject,
    verification_records::{changed_paths, jit_files, read},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

pub(crate) fn digest(data: impl AsRef<[u8]>) -> String {
    hex::encode(Sha256::digest(data))
}
pub(crate) fn normalized(data: &[u8]) -> String {
    match std::str::from_utf8(data) {
        Ok(text) if !text.contains('\0') => digest(text.replace("\r\n", "\n").replace('\r', "\n")),
        _ => digest(data),
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unit {
    owner: Option<String>,
    #[serde(deserialize_with = "sorted_paths")]
    contracts: Vec<String>,
    #[serde(deserialize_with = "sorted_paths")]
    owned: Vec<String>,
    /// Expanded target paths, including helpers, lockfiles, configuration and cases.
    #[serde(deserialize_with = "sorted_paths")]
    inputs: Vec<String>,
    toolchain: String,
    verifier: String,
}

fn sorted_paths<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<String>, D::Error> {
    Ok(BTreeSet::<String>::deserialize(d)?.into_iter().collect())
}

fn insert_path(paths: &mut Vec<String>, path: String) -> bool {
    let Err(index) = paths.binary_search(&path) else {
        return false;
    };
    paths.insert(index, path);
    true
}

impl Unit {
    pub fn add_input(&mut self, path: String) -> bool {
        insert_path(&mut self.inputs, path)
    }

    pub fn add_owned(&mut self, path: String) -> bool {
        insert_path(&mut self.owned, path)
    }

    pub fn new(
        owner: Option<String>,
        contracts: BTreeSet<String>,
        owned: BTreeSet<String>,
        inputs: BTreeSet<String>,
    ) -> Self {
        Self {
            owner,
            contracts: contracts.into_iter().collect(),
            owned: owned.into_iter().collect(),
            inputs: inputs.into_iter().collect(),
            ..Self::default()
        }
    }

    pub fn with_unowned_sources(mut self, sources: BTreeSet<String>) -> Self {
        self.owner = None;
        self.owned = sources.into_iter().collect();
        self
    }

    pub fn with_versions(mut self, toolchain: String, verifier: String) -> Self {
        self.toolchain = toolchain;
        self.verifier = verifier;
        self
    }

    /// Returns an empty path for an unowned target.
    pub fn owner(&self) -> &str {
        self.owner.as_deref().unwrap_or_default()
    }

    pub fn has_owner(&self) -> bool {
        self.owner.is_some()
    }

    pub fn owned(&self) -> &[String] {
        &self.owned
    }

    pub fn contracts(&self) -> &[String] {
        &self.contracts
    }

    pub fn inputs(&self) -> &[String] {
        &self.inputs
    }

    pub fn toolchain(&self) -> &str {
        &self.toolchain
    }

    pub fn verifier(&self) -> &str {
        &self.verifier
    }

    fn owns(&self, path: &String) -> bool {
        self.owned.binary_search(path).is_ok()
    }

    pub fn discover(
        found: &DiscoveredProject,
        owner: &str,
        inputs: impl IntoIterator<Item = String>,
        toolchain: String,
    ) -> Self {
        let (contracts, owned, mut paths) = jit_files(found, owner);
        paths.extend(inputs);
        if found.root().join("pdd.json").exists() {
            paths.insert("pdd.json".into());
        }
        Self::new(Some(owner.into()), contracts, owned, paths)
            .with_versions(toolchain, env!("CARGO_PKG_VERSION").into())
    }

    pub fn capture(&self, root: &Path) -> Result<Snapshot, Decision> {
        let mut seen = BTreeMap::new();
        let mut files = BTreeMap::new();
        let valid_owner = self.owner.as_ref().is_some_and(|p| read(root, p).is_some());
        for path in self
            .owner
            .iter()
            .chain(&self.contracts)
            .chain(&self.owned)
            .chain(&self.inputs)
        {
            if let Some(previous) = seen.insert(path.to_lowercase(), path) {
                if previous != path {
                    return Err(Decision::missing(
                        "case-collision",
                        valid_owner,
                        vec![previous.clone(), path.clone()],
                    ));
                }
            }
        }
        for path in seen.values().copied() {
            let bytes = read(root, path).ok_or_else(|| {
                Decision::missing(
                    if self.owner.as_ref() == Some(path) {
                        "missing-owner"
                    } else if self.owns(path) {
                        "missing-code"
                    } else {
                        "missing-input"
                    },
                    valid_owner,
                    vec![path.clone()],
                )
            })?;
            files.insert(path.clone(), normalized(&bytes));
        }
        let select = |paths: &[String]| {
            paths
                .iter()
                .map(|p| (p.clone(), files[p].clone()))
                .collect::<BTreeMap<_, _>>()
        };
        let owner = self.owner.as_ref().map(|p| (p, &files[p]));
        let prompt_hash = digest(serde_json::to_vec(&(owner, select(&self.contracts))).unwrap());
        let proof_hash = digest(
            serde_json::to_vec(&(
                select(&self.owned),
                select(&self.inputs),
                normalized(self.toolchain.as_bytes()),
                std::env::consts::OS,
                std::env::consts::ARCH,
                normalized(self.verifier.as_bytes()),
            ))
            .unwrap(),
        );
        Ok(Snapshot {
            unit: self.clone(),
            files,
            prompt_hash,
            proof_hash,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Snapshot {
    unit: Unit,
    files: BTreeMap<String, String>,
    pub prompt_hash: String,
    pub proof_hash: String,
}
impl Snapshot {
    /// Revision for directional edits. Helpers affect proof, never authoring intent.
    pub fn code_revision(&self) -> String {
        let owned: Vec<_> = self
            .unit
            .owned()
            .iter()
            .map(|p| (p, self.files.get(p)))
            .collect();
        digest(serde_json::to_vec(&owned).unwrap())
    }
    pub fn unit(&self) -> &Unit {
        &self.unit
    }
    pub fn current(&self, root: &Path) -> bool {
        self.unit.capture(root).as_ref() == Ok(self)
    }
    /// True when the prompt, owned code, and all non-`pdd.json` proof inputs (Story cases,
    /// helpers, contracts) match verbatim, so tweaking only `pdd.json` commands/env cannot
    /// clear a known failed contract while fixing tests, code, or prompts clears it.
    pub fn same_contract_inputs(&self, other: &Snapshot) -> bool {
        if self.prompt_hash != other.prompt_hash
            || self.code_revision() != other.code_revision()
            || self.unit.owned() != other.unit.owned()
        {
            return false;
        }
        fn non_cfg(snap: &Snapshot) -> BTreeMap<&str, Option<&str>> {
            snap.unit
                .inputs()
                .iter()
                .filter(|p| p.as_str() != "pdd.json")
                .map(|p| (p.as_str(), snap.files.get(p).map(String::as_str)))
                .collect()
        }
        non_cfg(self) == non_cfg(other)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum State {
    Ready,
    PromptOnly,
    Stale,
    Unverified,
    Conflict,
    DeclaredUnowned,
    MissingOrUnknown,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Route {
    Local,
    Interpreter,
    Blocked,
    LocalDev,
    LocalStories,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Decision {
    pub state: State,
    pub route: Route,
    pub reason: &'static str,
    pub paths: Vec<String>,
    pub reverse: bool,
    pub rebuild: bool,
    pub adopt: bool,
}
impl Decision {
    fn new(state: State, route: Route, reason: &'static str, paths: Vec<String>) -> Self {
        Self {
            state,
            route,
            reason,
            paths,
            reverse: reason == "code-changed",
            rebuild: state == State::Stale,
            adopt: false,
        }
    }
    fn missing(reason: &'static str, owner: bool, paths: Vec<String>) -> Self {
        Self::new(
            State::MissingOrUnknown,
            if owner {
                Route::Interpreter
            } else {
                Route::Blocked
            },
            reason,
            paths,
        )
    }
}
#[derive(Clone, Copy, Default, Debug)]
pub struct Policy {
    pub new_prompt: bool,
    pub interpret_only: bool,
    pub declared_unowned: bool,
    pub private_newer: bool,
}

#[derive(Default)]
pub(super) struct Changes {
    pub prompt: bool,
    pub code: bool,
    pub proof: bool,
    pub concurrent: bool,
    pub verified: bool,
}
impl Changes {
    pub fn decide(self, policy: Policy, paths: Vec<String>) -> Decision {
        use Route::*;
        use State::*;
        let (state, route, reason) =
            if self.concurrent || self.code && (self.prompt || policy.private_newer) {
                (Conflict, Interpreter, "concurrent-edit")
            } else if policy.interpret_only {
                (PromptOnly, Interpreter, "interpret-only")
            } else if policy.new_prompt {
                (PromptOnly, Interpreter, "no-code")
            } else if policy.declared_unowned {
                (DeclaredUnowned, Local, "bound-target")
            } else if self.prompt {
                (Stale, Interpreter, "prompt-changed")
            } else if self.code {
                (Unverified, Blocked, "code-changed")
            } else if self.proof {
                (Unverified, Blocked, "proof-changed")
            } else if !self.verified {
                (Unverified, Blocked, "receipt-required")
            } else {
                (Ready, Local, "verified")
            };
        Decision::new(state, route, reason, paths)
    }
}

pub(super) fn classify(
    baseline: Option<&Snapshot>,
    now: &Snapshot,
    verified: bool,
    mut policy: Policy,
) -> Decision {
    let owner = now.unit.has_owner();
    policy.declared_unowned &=
        !owner && baseline.is_none_or(|b| !b.unit.has_owner()) && !now.unit.owned().is_empty();
    policy.new_prompt &=
        owner && now.unit.owned().is_empty() && baseline.is_none_or(|b| b.unit.owned().is_empty());
    if !owner && !policy.declared_unowned {
        return Decision::missing(
            "missing-owner",
            false,
            baseline
                .filter(|b| b.unit.has_owner())
                .map(|b| b.unit.owner().to_owned())
                .into_iter()
                .collect(),
        );
    }
    let Some(old) = baseline else {
        if policy.new_prompt || policy.declared_unowned {
            return Changes::default().decide(policy, vec![]);
        }
        return Decision::missing("unknown-baseline", owner, vec![]);
    };
    let paths = changed_paths(&old.files, &now.files);
    for path in &paths {
        if !now.files.contains_key(path) {
            let why = if old.unit.has_owner() && old.unit.owner() == path {
                "missing-owner"
            } else if old.unit.owns(path) {
                "missing-code"
            } else {
                "missing-input"
            };
            return Decision::missing(why, owner, paths);
        }
    }
    if now.unit.owned().is_empty() && !policy.new_prompt && !policy.interpret_only {
        return Decision::missing("missing-code", owner, paths);
    }
    Changes {
        prompt: old.prompt_hash != now.prompt_hash,
        code: old.unit.owned() != now.unit.owned() || paths.iter().any(|p| now.unit.owns(p)),
        proof: old.proof_hash != now.proof_hash,
        verified,
        concurrent: false,
    }
    .decide(policy, paths)
}

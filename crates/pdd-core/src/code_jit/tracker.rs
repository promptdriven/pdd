// Prompt: prompts/cli/code-space-jit.prompt.md

use super::trust::Receipt;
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
    pub owner: Option<String>,
    pub contracts: BTreeSet<String>,
    pub owned: BTreeSet<String>,
    /// Expanded target paths, including helpers, lockfiles, configuration and cases.
    pub inputs: BTreeSet<String>,
    pub toolchain: String,
    pub verifier: String,
}

impl Unit {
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
        Self {
            owner: Some(owner.into()),
            contracts,
            owned,
            inputs: paths,
            toolchain,
            verifier: env!("CARGO_PKG_VERSION").into(),
        }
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
                    } else if self.owned.contains(path) {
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
        let select = |paths: &BTreeSet<String>| {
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
            .owned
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

pub fn classify_code_unit_freshness(
    baseline: Option<&Snapshot>,
    current: Result<&Snapshot, Decision>,
    receipt: Option<&Receipt>,
    mut policy: Policy,
) -> Decision {
    let now = match current {
        Ok(s) => s,
        Err(d) => return d,
    };
    let owner = now.unit.owner.is_some();
    policy.declared_unowned &=
        !owner && baseline.is_none_or(|b| b.unit.owner.is_none()) && !now.unit.owned.is_empty();
    policy.new_prompt &=
        owner && now.unit.owned.is_empty() && baseline.is_none_or(|b| b.unit.owned.is_empty());
    if !owner && !policy.declared_unowned {
        return Decision::missing(
            "missing-owner",
            false,
            baseline
                .and_then(|b| b.unit.owner.clone())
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
            let why = if old.unit.owner.as_ref() == Some(path) {
                "missing-owner"
            } else if old.unit.owned.contains(path) {
                "missing-code"
            } else {
                "missing-input"
            };
            return Decision::missing(why, owner, paths);
        }
    }
    if now.unit.owned.is_empty() && !policy.new_prompt && !policy.interpret_only {
        return Decision::missing("missing-code", owner, paths);
    }
    Changes {
        prompt: old.prompt_hash != now.prompt_hash,
        code: old.unit.owned != now.unit.owned || paths.iter().any(|p| now.unit.owned.contains(p)),
        proof: old.proof_hash != now.proof_hash,
        verified: receipt.is_some_and(|r| r.matches(now)),
        concurrent: false,
    }
    .decide(policy, paths)
}

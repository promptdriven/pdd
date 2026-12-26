// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{
    cache::{directory, hash, read, revision, Flight},
    frequency::{self, Options},
    language::{detect_project_languages, extension_language, validate_candidate_languages},
    patch_store::{
        copy_declared, copy_workspace, diff, patch_dir, safe, scoped, Candidate, Files, Pending,
        ResultInfo,
    },
};
use pdd_core::code_jit::{
    reverse_sync::{Edit, History, Phase},
    *,
};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    fs, io,
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};

#[derive(Serialize)]
pub struct Request {
    pub owner: String,
    pub prompt: String,
    pub existing: Files,
    pub prompt_diff: Option<String>,
    pub model: Option<String>,
    pub effort: Option<String>,
    pub packages_approved: bool,
}
#[derive(Deserialize)]
pub struct Generated {
    pub files: Files,
    pub binding: Binding,
    #[serde(default)]
    pub needs_package: bool,
}
pub struct Proof {
    pub stories: usize,
    pub passed: usize,
    pub parity: bool,
}
pub trait Adapter {
    fn validate_binding(&self, _copy: &Path, _owner: &str, _binding: &Binding) -> io::Result<()> {
        Ok(())
    }
    fn generate(
        &self,
        copy: &Path,
        request: &Request,
        cancel: &dyn Fn() -> bool,
    ) -> io::Result<Generated>;
    /// Run the full suite. Local-only calls must never consult the Interpreter.
    fn verify(
        &self,
        _owner: &str,
        copy: &Path,
        local_only: bool,
        answers: &Path,
        cancel: &dyn Fn() -> bool,
    ) -> io::Result<Proof>;
}
fn err(s: &str) -> io::Error {
    io::Error::other(s.to_owned())
}

fn is_protected_output(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".prompt.md")
        || lower.starts_with("prompts/")
        || lower.starts_with("user_stories/")
        || lower.starts_with("contracts/")
    {
        return true;
    }
    for part in path.split('/') {
        if part.starts_with('.') {
            return true;
        }
        let part_lower = part.to_ascii_lowercase();
        if matches!(
            part_lower.as_str(),
            "id_rsa" | "id_ed25519" | "id_ecdsa" | "credentials.json"
        ) || part_lower.ends_with(".pem")
            || part_lower.ends_with(".key")
            || part_lower.ends_with(".p12")
            || part_lower.ends_with(".pfx")
            || part_lower.ends_with(".jks")
        {
            return true;
        }
    }
    false
}

fn require_ownership_header(path: &str, content: &str, owner: &str) -> io::Result<()> {
    let prefix = if path.ends_with(".py") { "#" } else { "//" };
    let header = format!("{prefix} Prompt: {owner}");
    let head = &content.as_bytes()[..content.len().min(4096)];
    if !content.lines().any(|line| line.trim() == header)
        || !head.windows(header.len()).any(|s| s == header.as_bytes())
    {
        return Err(err("missing ownership header"));
    }
    Ok(())
}

fn preserve_other_pdd_targets(
    existing: &serde_json::Value,
    updated: &serde_json::Value,
    owner: &str,
) -> io::Result<()> {
    for section in ["targets", "entries", "commands"] {
        let Some(old_map) = existing
            .get("code")
            .and_then(|c| c.get(section))
            .and_then(serde_json::Value::as_object)
        else {
            continue;
        };
        let new_map = updated
            .get("code")
            .and_then(|c| c.get(section))
            .and_then(serde_json::Value::as_object);
        for (key, old_val) in old_map {
            if key == owner {
                continue;
            }
            if new_map.and_then(|m| m.get(key)) != Some(old_val) {
                return Err(err("pdd.json modified another target"));
            }
        }
    }
    Ok(())
}
fn queue(ws: &Workspace, owner: &str, previous: &Snapshot, pin: &Snapshot) -> io::Result<()> {
    let prior = ws.history(owner)?.unwrap_or_else(|| History {
        unit: owner.into(),
        callers: vec![],
        code: previous.code_revision(),
        prompt: previous.prompt_hash.clone(),
        phase: Phase::Idle,
        state: State::Ready,
        regular: None,
        charges: 0,
        failure: None,
        held: None,
    });
    let edit: Edit = serde_json::from_value(json!({"prior":prior,"event":"save"}))?;
    ws.reconcile(edit.observed_files(previous, pin), || false)?;
    Ok(())
}
fn check(proof: Proof, local: bool) -> io::Result<()> {
    if proof.stories == 0 || proof.passed != proof.stories {
        return Err(err("stories"));
    }
    if !local && !proof.parity {
        return Err(err("parity"));
    }
    Ok(())
}
fn scratch(ws: &Workspace) -> io::Result<tempfile::TempDir> {
    let root = directory(ws.state_dir().parent().unwrap().join("jit-work"))?;
    tempfile::Builder::new().prefix("run-").tempdir_in(root)
}
pub fn verify_local(
    ws: &Workspace,
    pin: &Snapshot,
    adapter: &dyn Adapter,
) -> io::Result<ResultInfo> {
    let _flight = Flight::acquire(ws, &revision(pin))?;
    let owner = pin
        .unit()
        .has_owner()
        .then(|| pin.unit().owner())
        .ok_or_else(|| err("missing owner"))?;
    let trust = build_trust(ws, owner, pin)?;
    if trust.route == Route::Local {
        return Ok(ResultInfo::new("reuse"));
    }
    if trust.route != Route::LocalStories
        || trust.receipt.is_some()
        || pin.unit().owned().is_empty()
    {
        return Err(err("local verification requires approved committed code"));
    }
    let tmp = scratch(ws)?;
    copy_workspace(ws.root(), tmp.path(), pin.unit())?;
    let before = scoped(tmp.path(), pin.unit())?;
    let cancel = || !pin.current(ws.root());
    if !pin.current(tmp.path()) {
        return Err(err("conflict"));
    }
    check(
        adapter.verify(
            owner,
            tmp.path(),
            true,
            &tmp.path().join(".pdd/cache/test"),
            &cancel,
        )?,
        true,
    )?;
    if cancel()
        || before != scoped(ws.root(), pin.unit())?
        || before != scoped(tmp.path(), pin.unit())?
        || !pin.current(tmp.path())
    {
        return Err(err("conflict"));
    }
    ws.record_pass(owner, pin, Origin::LocalStoryRun)?;
    Ok(ResultInfo::new("verify-local"))
}

/// A prompt without any execution binding has no authority or local proof.
pub fn build_trust(ws: &Workspace, owner: &str, pin: &Snapshot) -> io::Result<Trust> {
    if ws.binding(owner).is_err() {
        return Ok(Trust {
            ask: false,
            route: Route::Interpreter,
            receipt: None,
        });
    }
    ws.workspace_trust(owner, pin)
}

pub fn promote(
    ws: &Workspace,
    pin: &Snapshot,
    opts: &Options,
    adapter: &dyn Adapter,
) -> io::Result<ResultInfo> {
    let owner = pin
        .unit()
        .has_owner()
        .then(|| pin.unit().owner())
        .ok_or_else(|| err("missing owner"))?;
    let project_languages = detect_project_languages(ws.root(), Some(owner), pin.unit().owned())?;
    let lang_key: Vec<&'static str> = project_languages.iter().map(|l| l.label()).collect();
    let key = hash(serde_json::to_vec(&(
        revision(pin),
        opts.fresh,
        &opts.model,
        &opts.effort,
        ws.binding(owner).ok(),
        &lang_key,
    ))?);
    let flight = Flight::acquire(ws, &key)?;
    let trust = build_trust(ws, owner, pin)?;
    let mut pending = read::<Pending>(&patch_dir(ws, owner)?.join("candidate.json"))?;
    let previous = trust
        .receipt
        .as_ref()
        .map(Receipt::baseline)
        .or_else(|| pending.as_ref().map(|p| &p.live));
    let decision = classify_code_unit_freshness(
        previous,
        Ok(pin),
        trust.receipt.as_ref(),
        Policy {
            new_prompt: true,
            ..Default::default()
        },
    );
    if decision.reverse {
        queue(ws, owner, previous.unwrap(), pin)?;
        return Ok(ResultInfo::new("reverse-sync"));
    }
    if opts.excluded || decision.state == State::Conflict || trust.route == Route::Blocked {
        return Ok(ResultInfo::new("skip"));
    }
    if decision.state == State::Ready {
        return Ok(ResultInfo::new("reuse"));
    }
    if let Some(p) = &mut pending {
        p.candidate.narrow();
        if p.live.prompt_hash == pin.prompt_hash {
            if p.candidate.live(ws.root())? != p.candidate.expected(false) {
                return Err(err("conflict"));
            }
            return Ok(ResultInfo::new("review"));
        }
    }
    if decision.state == State::MissingOrUnknown && !pin.unit().owned().is_empty() {
        return Ok(ResultInfo::new("skip"));
    }
    if let Some(mut candidate) = flight.get::<Candidate>()? {
        candidate.narrow();
        if !candidate.pin.unit().has_owner() || candidate.pin.unit().owner() != owner {
            return Err(err("wrong artifact"));
        }
        validate_candidate_languages(&project_languages, &candidate.outputs, &candidate.binding)?;
        let live = candidate.live(ws.root())?;
        if !opts.explicit && (opts.disabled || opts.consumer) {
            return Ok(ResultInfo::new(
                if live == candidate.expected(true) && candidate.pin.current(ws.root()) {
                    "reuse"
                } else {
                    "skip"
                },
            ));
        }
        if live == candidate.before || live == candidate.expected(true) {
            return candidate.publish(ws, false);
        }
        // Unlisted workspace inputs changed. This cached proof cannot be
        // reused, but a new flight may verify the revised live copy.
    }
    if !pin.current(ws.root()) {
        return Err(err("conflict"));
    }

    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(io::Error::other)?
        .as_secs();
    let gate = frequency::observe(
        ws,
        pin,
        decision.state,
        opts,
        now,
        frequency::last_edit(ws, pin)?,
        true,
    )?;
    if gate.action != "build" {
        return Ok(ResultInfo::new(gate.action));
    }
    let old_prompt = if let Some(p) = pending.as_ref() {
        Some(
            p.candidate
                .prior_prompt
                .clone()
                .unwrap_or_else(|| p.candidate.prompt.clone()),
        )
    } else {
        trust
            .receipt
            .as_ref()
            .and_then(Receipt::prompt_text)
            .map(String::from)
    };
    let result = build(ws, pin, old_prompt, opts, adapter, &flight);
    let candidate = match result {
        Ok(c) => c,
        Err(e) => {
            if e.to_string() == "conflict" || !pin.current(ws.root()) {
                return Err(err("conflict"));
            }
            frequency::failure(ws, pin, Some(e.to_string()))?;
            return Err(e);
        }
    };
    flight.put(&candidate)?;
    frequency::failure(ws, pin, None)?;
    candidate.publish(ws, false)
}

fn build(
    ws: &Workspace,
    pin: &Snapshot,
    prior_prompt: Option<String>,
    opts: &Options,
    adapter: &dyn Adapter,
    flight: &Flight,
) -> io::Result<Candidate> {
    let tmp = scratch(ws)?;
    let copy = tmp.path();
    copy_workspace(ws.root(), copy, pin.unit())?;
    let initial = scoped(copy, pin.unit())?;
    if !pin.current(copy) {
        return Err(err("conflict"));
    }
    let mut unit = pin.unit().clone();
    let owner = unit.owner().to_owned();
    let prompt = fs::read_to_string(copy.join(&owner))?;
    let cancel = || fs::read(ws.root().join(&owner)).as_deref().ok() != Some(prompt.as_bytes());
    let mut existing = Files::new();
    let prompt_diff = if !unit.owned().is_empty() && !opts.fresh {
        let old = prior_prompt
            .as_deref()
            .ok_or_else(|| err("missing prompt baseline"))?;
        for path in unit.owned() {
            existing.insert(path.clone(), fs::read_to_string(copy.join(path))?);
        }
        Some(diff(&owner, old, &prompt)?)
    } else {
        None
    };
    let request = Request {
        owner: owner.clone(),
        prompt: prompt.clone(),
        existing,
        prompt_diff,
        model: opts.model.clone(),
        effort: opts.effort.clone(),
        packages_approved: opts.packages_approved,
    };
    let mut generated = adapter.generate(copy, &request, &cancel)?;
    if cancel() {
        return Err(err("conflict"));
    }
    let installs = |argv: &[String]| {
        argv.iter().any(|a| {
            matches!(
                a.as_str(),
                "install" | "add" | "ci" | "npx" | "pip" | "pip3"
            )
        })
    };
    if (generated.needs_package
        || installs(&generated.binding.build)
        || installs(&generated.binding.start))
        && !opts.packages_approved
    {
        return Err(err("package approval required"));
    }
    if scoped(copy, &unit)? != initial {
        return Err(err("builder modified inputs"));
    }
    generated.files.retain(|path, content| {
        let digest = hash(content.as_bytes());
        if initial.get(path) == Some(&digest) {
            return false;
        }
        if safe(path) {
            let existing = copy.join(path);
            if existing.symlink_metadata().is_ok_and(|meta| meta.is_file())
                && fs::read(&existing)
                    .ok()
                    .is_some_and(|bytes| hash(bytes) == digest)
            {
                return false;
            }
        }
        true
    });
    let project_languages = detect_project_languages(copy, Some(&owner), unit.owned())?;
    validate_candidate_languages(&project_languages, &generated.files, &generated.binding)?;
    for (path, content) in &generated.files {
        if !safe(path)
            || path == &owner
            || unit.contracts().contains(path)
            || (path != "pdd.json" && is_protected_output(path))
        {
            return Err(err("unsafe target"));
        }
        if path == "pdd.json" {
            let config = serde_json::from_str::<serde_json::Value>(content)?;
            if copy.join("pdd.json").is_file() {
                let existing_cfg =
                    serde_json::from_slice::<serde_json::Value>(&fs::read(copy.join("pdd.json"))?)?;
                preserve_other_pdd_targets(&existing_cfg, &config, &owner)?;
            }
            if let Some(inputs) = config["code"]["targets"][&owner]["inputs"].as_array() {
                for input in inputs {
                    let path = input
                        .as_str()
                        .filter(|p| safe(p))
                        .ok_or_else(|| err("unsafe target input"))?;
                    if unit.add_input(path.to_owned()) && !generated.files.contains_key(path) {
                        copy_declared(ws.root(), copy, path)?;
                    }
                }
            }
            unit.add_input(path.clone());
        } else {
            if extension_language(path).is_none() {
                return Err(err("unsupported source path"));
            }
            let content_owners = pdd_core::ownership::header_prompts(content);
            if content_owners.iter().any(|p| p != &owner) {
                return Err(err("owned by another prompt"));
            }
            if unit.owned().contains(path) {
                require_ownership_header(path, content, &owner)?;
            } else if let Ok(meta) = copy.join(path).symlink_metadata() {
                if !meta.is_file() {
                    return Err(err("conflict"));
                }
                let existing_text = fs::read_to_string(copy.join(path))?;
                if !pdd_core::ownership::header_prompts(&existing_text).is_empty() {
                    return Err(err("owned by another prompt"));
                }
                if !content_owners.is_empty() {
                    return Err(err("shared file must not include ownership header"));
                }
                // Existing shared/unowned file (for example src/lib.rs): no Prompt header required;
                // track it as a scoped input so its diff is saved as a verified review patch.
                unit.add_input(path.clone());
            } else {
                require_ownership_header(path, content, &owner)?;
                unit.add_owned(path.clone());
            }
        }
    }
    // The generated binding can introduce helpers and destinations unknown at
    // startup. Read their baseline from the copy before installing any output.
    let before = scoped(copy, &unit)?;
    if scoped(ws.root(), &unit)? != before {
        return Err(err("conflict"));
    }
    for (path, content) in &generated.files {
        let dst = copy.join(path);
        fs::create_dir_all(dst.parent().unwrap())?;
        fs::write(dst, content)?;
    }
    if unit.owned().is_empty() {
        return Err(err("no generated code"));
    }
    adapter.validate_binding(copy, &owner, &generated.binding)?;
    let verified = unit.capture(copy).map_err(|d| err(d.reason))?;
    let expected = scoped(copy, &unit)?;
    if cancel() {
        return Err(err("conflict"));
    }
    let answers = directory(flight.dir().join("answers"))?;
    check(
        adapter.verify(&owner, copy, false, &answers, &cancel)?,
        false,
    )?;
    if cancel() || !verified.current(copy) || scoped(copy, &unit)? != expected {
        return Err(err("conflict"));
    }
    Ok(Candidate {
        before,
        outputs: generated.files,
        pin: verified,
        binding: generated.binding,
        prior_prompt,
        prompt,
    })
}

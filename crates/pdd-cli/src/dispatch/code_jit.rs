// Prompt: prompts/cli/code-space-jit-router.prompt.md

use super::RunCliOptions;
use crate::parser::ParsedPlan;
use pdd_core::{
    code_jit::{
        reverse_sync::{Edit, History, Phase},
        *,
    },
    discovery::{discover_project, select_tests, MatchedTest},
    project_entry::resolve_project_entry_in_dir,
    verification_records::scenario_prompts,
};
use pdd_infra::git::git_root;
use pdd_runtime::{
    code_jit::*,
    compiled_test::{
        binding::{load_code_config, validate_command_spec},
        exact_json::ExactValue,
    },
    run_call_captured, CallRequest,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet, VecDeque},
    io::{self, Read, Write},
};

fn command(v: &Value) -> io::Result<Vec<String>> {
    validate_command_spec(v, false).map_err(io::Error::other)
}

fn is_interpret_only(v: &Value) -> bool {
    v["interpret_only"] == true || v["kind"] == "interpret-only"
}

fn is_jit_target(v: &Value) -> bool {
    v.get("start").is_some() || is_interpret_only(v)
}

fn binding(v: &Value) -> io::Result<Binding> {
    let start = v
        .get("start")
        .ok_or_else(|| io::Error::other("missing-binding"))?;
    Ok(Binding {
        kind: v["kind"].as_str().unwrap_or("cli").into(),
        start: command(start)?,
        build: v.get("build").map(command).transpose()?.unwrap_or_default(),
        env: match v.get("env") {
            Some(e) if e.is_array() => serde_json::from_value(e.clone())?,
            _ => vec![],
        },
    })
}

fn surface(plan: &ParsedPlan) -> &'static str {
    let has = |s: &str| plan.options.contains_key(s);
    match plan.local.as_str() {
        "runtime-check" => "test",
        "mcp" => "mcp",
        _ if has("--call") => "--call",
        _ if has("--shell") => "--cli --shell",
        _ if has("--cli") => "--cli",
        _ if has("--serve") => "--serve",
        _ if has("--page") => "--page",
        _ => match plan.operands.first().map(String::as_str) {
            Some(".") | None => "pdd .",
            Some(p) if p.ends_with(".prompt.md") => "prompt",
            _ => "story",
        },
    }
}

fn is_journey_test(test: &MatchedTest, filter: Option<&str>) -> bool {
    let path = test.path();
    let story_path = test.story_path().unwrap_or("");
    let journey_shape = story_path.starts_with("user_stories/journeys/")
        || story_path.contains("/journeys/")
        || path.starts_with("tests/J")
        || path.starts_with("test/J")
        || path.contains("/journeys/");
    if !journey_shape {
        return false;
    }
    match filter.map(str::trim).filter(|f| !f.is_empty()) {
        None => true,
        Some(f) => path.contains(f) || story_path.contains(f) || test.story().contains(f),
    }
}

fn story_step_split(test: &MatchedTest, local: &BTreeMap<String, Required>) -> (bool, bool) {
    let prompt_only: HashSet<&str> = test
        .prompt_only_steps()
        .iter()
        .map(String::as_str)
        .collect();
    if let Some(doc) = test.doc() {
        let default_entry = doc.get("entry_path").and_then(Value::as_str).unwrap_or("");
        if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
            if !steps.is_empty() {
                let mut has_local = false;
                let mut has_hosted = false;
                for (index, step) in steps.iter().enumerate() {
                    let id = step
                        .get("step_id")
                        .or_else(|| step.get("id"))
                        .and_then(Value::as_str)
                        .map(String::from)
                        .unwrap_or_else(|| format!("step-{}", index + 1));
                    let owner = step
                        .get("entry_path")
                        .and_then(Value::as_str)
                        .filter(|s| !s.trim().is_empty())
                        .unwrap_or(default_entry);
                    if !owner.is_empty()
                        && local.contains_key(owner)
                        && !prompt_only.contains(id.as_str())
                    {
                        has_local = true;
                    } else {
                        has_hosted = true;
                    }
                }
                return (has_local, has_hosted);
            }
        }
    }
    let owners = scenario_prompts(test);
    let has_local = owners.iter().any(|o| local.contains_key(o));
    let has_hosted = !prompt_only.is_empty() || owners.iter().any(|o| !local.contains_key(o));
    (has_local, has_hosted)
}

fn parse_hosted_call_outcome(
    exit_code: i32,
    stdout: Option<String>,
) -> io::Result<HostedStepOutcome> {
    let raw = stdout.unwrap_or_default();
    let parsed: Value = serde_json::from_str(raw.trim())
        .map_err(|_| io::Error::other(format!("hosted-step-unavailable (exit {exit_code})")))?;
    let ai_calls = parsed
        .get("usage")
        .and_then(|u| u.get("calls"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let world = parsed.get("world").map(ExactValue::from_serde);
    let calls = parsed.get("calls").map(ExactValue::from_serde);
    let world_available = world.is_some();
    let calls_available = calls.is_some();
    if exit_code == 0 && parsed.get("ok") == Some(&Value::Bool(true)) {
        let result = parsed.get("result").cloned().unwrap_or(Value::Null);
        return Ok(HostedStepOutcome {
            result: Some(ExactValue::from_serde(&result)),
            error: None,
            has_error: false,
            world,
            calls,
            world_available,
            calls_available,
            ai_calls,
        });
    }
    if exit_code == 1
        && parsed.get("ok") == Some(&Value::Bool(false))
        && parsed.get("error").is_some_and(|e| !e.is_null())
    {
        let err_val = &parsed["error"];
        let infra_code = err_val
            .get("code")
            .and_then(Value::as_str)
            .is_some_and(|c| {
                matches!(
                    c,
                    "runtime_unavailable"
                        | "state_dir_unwritable"
                        | "auth_required"
                        | "network_error"
                        | "timeout"
                )
            });
        if !infra_code {
            return Ok(HostedStepOutcome {
                result: None,
                error: Some(ExactValue::from_serde(err_val)),
                has_error: true,
                world,
                calls,
                world_available,
                calls_available,
                ai_calls,
            });
        }
    }
    let msg = parsed
        .get("error")
        .and_then(|e| {
            e.get("message")
                .or_else(|| e.get("code"))
                .and_then(Value::as_str)
                .or_else(|| e.as_str())
        })
        .unwrap_or("hosted step failed");
    Err(io::Error::other(format!("hosted-step-failed: {msg}")))
}

/// None delegates to the hosted bridge. Once a local process starts, every
/// failure is terminal, including a lost reply from a side-effecting operation.
pub(super) fn dispatch(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
) -> Option<i32> {
    dispatch_with_selection(plan, opts, call, None, false)
}

/// Enforce freshness and safety blockers (such as `ci-stale`, `conflict`,
/// `failed-contract`, or `unverified`) for a specific set of test paths without
/// running local code when no blocker fires.
pub(super) fn check_blockers_for_selection(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    selected_paths: &[String],
) -> Option<i32> {
    match route(plan, opts, None, Some(selected_paths), true, true) {
        Ok(_) => None,
        Err(e) => {
            eprintln!("blocked: {e}");
            Some(1)
        }
    }
}

pub(super) fn dispatch_with_selection(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
    selected_paths: Option<&[String]>,
    affected_scoped: bool,
) -> Option<i32> {
    match route(plan, opts, call, selected_paths, affected_scoped, false) {
        Ok(None)
            if plan.command_id == "door.check" || plan.options.contains_key("--door-check") =>
        {
            eprintln!("blocked: local Door required");
            Some(1)
        }
        Ok(code) => code,
        Err(e) => {
            eprintln!("blocked: {e}");
            Some(1)
        }
    }
}

fn route(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
    selected_paths: Option<&[String]>,
    affected_scoped: bool,
    check_blockers_only: bool,
) -> io::Result<Option<i32>> {
    let has = |s: &str| plan.options.contains_key(s);
    let surface = surface(plan);
    let test = surface == "test";
    let forced = has("--no-jit") || has("--interpreter-only");
    if [
        "--read",
        "--retry",
        "--files",
        "--explain-bindings",
        "--reconcile",
        "--reconcile-stale",
        "--stop",
        "--save-last",
        "--live-local",
    ]
    .iter()
    .any(|s| has(s))
        || surface == "mcp"
            && opts
                .env
                .get("PDD_INTERNAL_MCP_SNAPSHOT")
                .is_some_and(|v| v == "1")
    {
        return Ok(None);
    }
    let hosted_selector = check_blockers_only
        || (test && (has("--lf") || has("--step") || has("--journeys") || has("--scenario-only")));
    let requested = plan.options.get("--target").and_then(|t| t.as_str());
    let hosted = || {
        if (test && !has("--target") && !has("--jit") && !hosted_selector) || forced {
            eprintln!("Interpreter");
        }
        Ok(None)
    };
    let Some(root) = git_root(opts.cwd) else {
        return Ok(None);
    };
    let config = load_code_config(&root, None);
    // Only explicit Code-Space JIT targets (build/start or interpret_only) enter
    // the JIT router. Legacy `code.commands` and non-`start` entries stay strictly
    // reserved for explicit `--target code` / `--target both` compiled tests.
    let mut targets = serde_json::Map::new();
    for (k, v) in config.entries.into_iter().chain(config.targets) {
        if is_jit_target(&v) {
            targets.insert(k, v);
        }
    }
    // Keep the complete JIT binding map for the workspace approval fingerprint.
    if surface == "mcp" && !targets.values().any(|target| target["kind"] == "mcp") {
        return Ok(None);
    }
    if targets.is_empty() {
        if requested.is_some() || has("--jit") || hosted_selector {
            return Ok(None);
        }
        return hosted();
    }
    let found =
        discover_project(&root, false).map_err(|e| io::Error::other(e.message().to_owned()))?;
    let mut selected_cases: Vec<&MatchedTest> = Vec::new();
    let mut has_selection_error = false;
    let mut primary_owner: Option<String> = None;
    let mut initial_owners: BTreeSet<String> = BTreeSet::new();
    let mut directly_requested: BTreeSet<String> = BTreeSet::new();
    let selected_owned;
    if test {
        if let Some(paths) = selected_paths {
            let wanted: BTreeSet<&str> = paths.iter().map(String::as_str).collect();
            selected_cases = found
                .tests()
                .iter()
                .filter(|t| wanted.contains(t.path()))
                .collect();
            if selected_cases.is_empty() {
                return Ok(None);
            }
        } else if has("--journeys") && plan.operands.is_empty() {
            let filter = plan.options.get("--journeys").and_then(|v| v.as_str());
            selected_cases = found
                .tests()
                .iter()
                .filter(|t| is_journey_test(t, filter))
                .collect();
            if selected_cases.is_empty() {
                // Journeys may be declared in product/map.md over regular Stories;
                // enforce freshness/safety blockers across discovered Stories before
                // delegating journey resolution to the hosted runner.
                selected_cases = found.tests().iter().collect();
            }
            if selected_cases.is_empty() {
                return Ok(None);
            }
        } else {
            selected_owned = select_tests(&found, &plan.operands);
            has_selection_error =
                !selected_owned.unknown().is_empty() || !selected_owned.untested().is_empty();
            selected_cases = selected_owned.selected().iter().collect();
            if selected_cases.is_empty() {
                if requested.is_some() || has("--jit") || hosted_selector {
                    return Ok(None);
                }
                return hosted();
            }
        }
        for t in &selected_cases {
            for owner in scenario_prompts(t) {
                if targets.contains_key(&owner) {
                    initial_owners.insert(owner.clone());
                    directly_requested.insert(owner);
                }
            }
        }
    } else {
        let mut word = call
            .and_then(|c| c.prompt.clone())
            .or_else(|| plan.operands.first().cloned())
            .unwrap_or_default();
        if word == "." || word.is_empty() {
            let entry = resolve_project_entry_in_dir(&root);
            if !entry.valid && entry.present {
                return Err(io::Error::other("invalid entry"));
            }
            word = entry.entry.unwrap_or_default();
            if word.is_empty() {
                let candidates: Vec<_> = targets
                    .iter()
                    .filter(|(_, v)| surface != "mcp" || v["kind"] == "mcp")
                    .collect();
                if candidates.len() != 1 {
                    return hosted();
                }
                word = candidates[0].0.clone();
            }
        }
        let owner = word.strip_prefix("./").unwrap_or(&word);
        if surface == "mcp"
            && !targets
                .get(owner)
                .is_some_and(|target| target["kind"] == "mcp")
        {
            return Ok(None);
        }
        if targets.contains_key(owner) {
            primary_owner = Some(owner.into());
            initial_owners.insert(owner.into());
            directly_requested.insert(owner.into());
        } else {
            let selected = select_tests(&found, &[word]);
            let owners: BTreeSet<_> = selected
                .selected()
                .iter()
                .flat_map(scenario_prompts)
                .collect();
            if owners.len() > 1 && owners.iter().any(|p| targets.contains_key(p)) {
                return Err(io::Error::other("mixed-session-unavailable"));
            }
            if let Some(owner) = owners.first().filter(|p| targets.contains_key(*p)) {
                primary_owner = Some(owner.clone());
                initial_owners.insert(owner.clone());
                directly_requested.insert(owner.clone());
            }
        }
    }
    if initial_owners.is_empty() {
        if requested.is_some() || has("--jit") || hosted_selector {
            return Ok(None);
        }
        return hosted();
    }
    // Scope `--target both` refusal strictly to selected Stories/owners that use a
    // `start` binding so legacy Stories in the same repo retain strict parity.
    if requested == Some("both")
        && initial_owners
            .iter()
            .any(|o| targets.get(o).is_some_and(|v| v.get("start").is_some()))
    {
        return Err(io::Error::other(
            "strict parity unavailable for build/start bindings",
        ));
    }
    if !forced
        && [
            "--serve-token",
            "--serve-header",
            "--trust-proxy",
            "--allow-origins",
        ]
        .iter()
        .any(|s| has(s))
    {
        return Err(io::Error::other("unsupported local options"));
    }
    let bindings = targets
        .iter()
        .filter(|(_, v)| !is_interpret_only(v))
        .map(|(k, v)| Ok((k.clone(), binding(v)?)))
        .collect::<io::Result<BTreeMap<_, _>>>()?;
    let workspace = Workspace::open(&root, bindings)?;
    if has("--approve-workspace") {
        if forced {
            return Err(io::Error::other(
                "cannot approve during forced interpretation",
            ));
        }
        workspace.approve()?;
    }
    let ci = has("--ci")
        || opts
            .env
            .get("CI")
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    let dev = has("--dev") && !ci && !test;
    let mut local = BTreeMap::new();
    let mut hosted_reasons: BTreeMap<String, &'static str> = BTreeMap::new();
    let mut cold_expand_cases: BTreeMap<&str, &MatchedTest> = BTreeMap::new();
    let mut cold = BTreeSet::new();
    let mut dev_outcome = None;

    let mut queue: VecDeque<String> = initial_owners.iter().cloned().collect();
    let mut seen_owners: BTreeSet<String> = initial_owners;

    while let Some(owner) = queue.pop_front() {
        let target = &targets[&owner];
        let interpret_only = is_interpret_only(target);
        let mut turn = Turn {
            surface: surface.into(),
            ci,
            dev,
            interpret_only,
            no_jit: forced || hosted_selector,
            ..Default::default()
        };
        if interpret_only {
            if !hosted_selector && (requested.is_some() || has("--offline")) {
                return Err(io::Error::other("interpret-only"));
            }
            let d = route_session_turn(State::PromptOnly, &turn);
            hosted_reasons.insert(owner, d.reason);
            continue;
        }
        let b = workspace.binding(&owner)?;
        turn.boundary = Some(b.kind.clone());
        if route_session_turn(State::Ready, &turn).reason == "unsupported" {
            return Err(io::Error::other("unsupported"));
        }
        let paths: Vec<String> =
            serde_json::from_value(target.get("inputs").cloned().unwrap_or(json!([])))?;
        let mut unit = Unit::discover(
            &found,
            &owner,
            paths,
            format!("pdd-{}", env!("CARGO_PKG_VERSION")),
        );
        let unowned = unit.owned().is_empty() && target["unowned"] == true;
        if unowned {
            unit = unit.with_unowned_sources(serde_json::from_value(target["sources"].clone())?);
        }
        let snapshot = unit
            .capture(&root)
            .map_err(|d| io::Error::other(format!("{} {:?}", d.reason, d.paths)))?;
        let policy = Policy {
            declared_unowned: unowned,
            ..Default::default()
        };
        let required = Required {
            stem: owner.clone(),
            snapshot,
            policy,
        };
        let now = &required.snapshot;
        let trust = workspace.workspace_trust(&owner, now)?;
        let history = workspace.history(&owner)?;
        let receipt = trust.receipt.as_ref();
        let baseline = receipt.map(Receipt::baseline);
        let decision = classify_code_unit_freshness(baseline, Ok(now), receipt, policy);
        let mut state = decision.state;
        let mut development = None;
        if receipt.is_some_and(|r| r.failed(now)) {
            turn.failed = true;
        } else if trust.route == Route::Interpreter {
            turn.trust = Some("new".into());
            state = State::Unverified;
            if !hosted_selector {
                eprintln!(
                    "approval-required: review pdd.json and use pdd test --approve-workspace"
                );
            }
        } else if let Some(h) = history
            .as_ref()
            .filter(|h| h.phase == Phase::Blocked || h.failure.is_some())
        {
            turn.failed = true;
            state = h.state;
        } else if decision.reverse || history.as_ref().is_some_and(|h| h.phase != Phase::Idle) {
            let prior = if let Some(h) = history {
                h
            } else {
                let old = baseline.ok_or_else(|| io::Error::other("unknown-baseline"))?;
                History {
                    unit: owner.clone(),
                    callers: vec![],
                    code: old.code_revision(),
                    prompt: old.prompt_hash.clone(),
                    state: State::Ready,
                    phase: Phase::Idle,
                    regular: None,
                    charges: 0,
                    failure: None,
                    held: None,
                }
            };
            if unit_missing(now) {
                return Err(io::Error::other("missing-code"));
            }
            let edit: Edit = serde_json::from_value(
                json!({"prior":prior,"event":"dispatch","bound":true,"granted":dev}),
            )?;
            let outcome =
                workspace.reconcile(edit.observed_files(baseline.unwrap_or(now), now), || false)?;
            state = outcome.snapshot.state;
            turn.dev = outcome.development_allowed(&now.code_revision());
            development = Some(outcome);
        } else if trust.route == Route::Blocked {
            return Err(io::Error::other("intent-required"));
        } else if decision.reason == "unknown-baseline" && !unit_missing(now) && !forced {
            if hosted_selector {
                // Hosted-only selectors (--lf, --step, --journeys, --scenario-only)
                // only enforce freshness/safety blockers and never run cold verification.
                hosted_reasons.insert(owner, "cold");
                continue;
            }
            cold.insert(owner.clone());
            // For non-affected runs of a directly requested owner, expand to the
            // owner's full Story set (and pull in any bound co-owners those Stories
            // require) so the first local receipt verifies every Story for that owner.
            // Affected runs never pull in unrelated Stories.
            if !affected_scoped && directly_requested.contains(&owner) {
                let mut found_for_owner = false;
                for case in found
                    .tests()
                    .iter()
                    .filter(|t| scenario_prompts(t).contains(&owner))
                {
                    found_for_owner = true;
                    cold_expand_cases.insert(case.path(), case);
                    for co in scenario_prompts(case) {
                        if targets.contains_key(&co) && seen_owners.insert(co.clone()) {
                            queue.push_back(co);
                        }
                    }
                }
                if !found_for_owner {
                    return Err(io::Error::other("missing-local-stories"));
                }
            }
            local.insert(owner, required);
            continue;
        } else if decision.reason == "unknown-baseline" && forced {
            state = State::Unverified;
        }
        turn.all_ready = state == State::Ready;
        let d = route_session_turn(state, &turn);
        match d.route {
            "blocked" => {
                return Err(io::Error::other(format!(
                    "{owner}: {} ({})",
                    d.reason, decision.reason
                )))
            }
            "Interpreter" => {
                if !hosted_selector && (requested.is_some() || has("--offline")) {
                    return Err(io::Error::other(d.reason));
                }
                hosted_reasons.insert(owner, d.reason);
            }
            _ => {
                if development.is_some()
                    && (primary_owner.as_deref() == Some(owner.as_str()) || dev_outcome.is_none())
                {
                    dev_outcome = development;
                }
                local.insert(owner, required);
            }
        }
    }

    // Hosted-only selectors and unknown/untested selections delegate once all
    // selected JIT-bound units have passed freshness and safety guards above.
    if hosted_selector || has_selection_error {
        return Ok(None);
    }

    if !test {
        let primary = primary_owner
            .as_deref()
            .ok_or_else(|| io::Error::other("missing-binding"))?;
        if !local.contains_key(primary) {
            if let Some(reason) = hosted_reasons.get(primary) {
                eprintln!("{primary}: Interpreter ({reason})");
            }
            return Ok(None);
        }
    }

    let mut all_cases: BTreeMap<&str, &MatchedTest> = BTreeMap::new();
    if test {
        for case in &selected_cases {
            all_cases.insert(case.path(), *case);
        }
    }
    for (path, case) in cold_expand_cases {
        all_cases.insert(path, case);
    }

    let mut run_cases: Vec<&MatchedTest> = Vec::new();
    let mut hosted_only_tests: Vec<String> = Vec::new();
    for case in all_cases.values().copied() {
        let (has_local, has_hosted) = story_step_split(case, &local);
        if has_local && has_hosted {
            if requested.is_some() || has("--offline") {
                return Err(io::Error::other("mixed-session-unavailable"));
            }
            run_cases.push(case);
        } else if has_local {
            run_cases.push(case);
        } else {
            hosted_only_tests.push(case.path().to_owned());
        }
    }
    hosted_only_tests.sort();
    hosted_only_tests.dedup();

    if !hosted_only_tests.is_empty() && (requested.is_some() || has("--offline")) {
        return Err(io::Error::other("local code unavailable"));
    }
    if local.is_empty() {
        for (owner, reason) in &hosted_reasons {
            eprintln!("{owner}: Interpreter ({reason})");
        }
        return Ok(None);
    }

    let mut summary = RunSummary::default();
    let mut executed_hosted = BTreeSet::new();
    if !run_cases.is_empty() {
        let mut executed_local = BTreeSet::new();
        let max_calls = super::check_options::opt_u64(&plan.options, "--max-calls");
        let no_repo_metadata = has("--no-repo-metadata");
        let result = run_stories_with_hosted(
            &found,
            &run_cases,
            &targets,
            |owner| local.contains_key(owner),
            |owner| {
                let unit = local
                    .get(owner)
                    .ok_or_else(|| io::Error::other("missing-binding"))?
                    .clone();
                if cold.contains(owner) {
                    Executor::stories(workspace.clone(), unit)
                } else if unit.policy.declared_unowned {
                    Executor::unowned(workspace.clone(), unit)
                } else {
                    Executor::verified(workspace.clone(), vec![unit])
                }
            },
            |owner| {
                executed_local.insert(owner.to_owned());
            },
            |owner| {
                executed_hosted.insert(owner.to_owned());
            },
            |owner| {
                let failed = &local[owner];
                if !failed.policy.declared_unowned {
                    workspace.record_failure(owner, &failed.snapshot)?;
                }
                Ok(())
            },
            |_test, owner, op, input, _has_expected_error, new_session| {
                let req = CallRequest {
                    target: owner.to_owned(),
                    operation: op.to_owned(),
                    input: input.to_serde(),
                    prompt: Some(owner.to_owned()),
                    fresh: false,
                    new_session,
                    max_calls,
                    json: true,
                    quiet: true,
                    no_repo_metadata,
                };
                let (code, stdout) = run_call_captured(opts.cwd, &req, opts.env);
                parse_hosted_call_outcome(code, stdout)
            },
        );
        summary = match result {
            Err(err) if !executed_local.is_empty() || !executed_hosted.is_empty() => {
                for owner in executed_local {
                    eprintln!("{owner}: local code (0 AI calls)");
                }
                for owner in executed_hosted {
                    let reason = hosted_reasons.get(&owner).copied().unwrap_or("prompt-only");
                    eprintln!("{owner}: Interpreter ({reason})");
                }
                eprintln!("Story failed: {err}");
                return Ok(Some(1));
            }
            other => other?,
        };
        let ran_paths: BTreeSet<&str> = run_cases.iter().map(|t| t.path()).collect();
        let mut minted = BTreeSet::new();
        for owner in &cold {
            let complete = found
                .tests()
                .iter()
                .filter(|t| scenario_prompts(t).contains(owner))
                .all(|t| ran_paths.contains(t.path()));
            if complete {
                workspace.record_pass(owner, &local[owner].snapshot, Origin::LocalStoryRun)?;
                minted.insert(owner.clone());
            }
        }
        for owner in local.keys() {
            let reason = if minted.contains(owner) {
                "verified Stories"
            } else if cold.contains(owner) {
                "local Stories"
            } else if dev_outcome.is_some() && primary_owner.as_deref() == Some(owner.as_str()) {
                "unverified"
            } else if local[owner].policy.declared_unowned {
                "declared-unowned"
            } else {
                "ready"
            };
            eprintln!("{owner}: local code ({reason}, 0 AI calls)");
        }
    } else {
        for owner in local.keys() {
            let reason =
                if dev_outcome.is_some() && primary_owner.as_deref() == Some(owner.as_str()) {
                    "unverified"
                } else if local[owner].policy.declared_unowned {
                    "declared-unowned"
                } else {
                    "ready"
                };
            eprintln!("{owner}: local code ({reason}, 0 AI calls)");
        }
    }
    for owner in &executed_hosted {
        let reason = hosted_reasons.get(owner).copied().unwrap_or("prompt-only");
        eprintln!("{owner}: Interpreter ({reason})");
    }
    if !test {
        let primary = primary_owner.ok_or_else(|| io::Error::other("missing-binding"))?;
        let required = local
            .remove(&primary)
            .ok_or_else(|| io::Error::other("missing-binding"))?;
        let owner = &required.stem;
        let target = &targets[owner];
        let host = if let Some(outcome) = &dev_outcome {
            Executor::development(workspace.clone(), required.clone(), outcome)?
        } else if required.policy.declared_unowned {
            Executor::unowned(workspace.clone(), required.clone())?
        } else {
            Executor::verified(workspace.clone(), vec![required.clone()])?
        };
        return match workspace.binding(owner)?.kind.as_str() {
            "cli" => {
                let args = plan.operands.get(1..).unwrap_or_default();
                if has("--shell") {
                    return Ok(Some(host.shell(args)?.code().unwrap_or(1)));
                }
                let mut input = vec![];
                if !opts.stdin_is_tty {
                    io::stdin().read_to_end(&mut input)?;
                }
                let output = host.cli(args, &input)?;
                io::stdout().write_all(&output.stdout)?;
                io::stderr().write_all(&output.stderr)?;
                Ok(Some(output.status.code().unwrap_or(1)))
            }
            "mcp" => relay_mcp(host).map(Some),
            "http" => {
                let port = match plan.options.get("--serve") {
                    Some(v) => match v.as_str() {
                        Some(s) => s
                            .parse::<u16>()
                            .map_err(|_| io::Error::other("invalid-serve-port"))?,
                        None => 8080,
                    },
                    None => 0,
                };
                let open_browser =
                    has("--page") && should_open_browser(has("--no-open"), Some(opts.env));
                serve_http_with_options(
                    host,
                    port,
                    target["ready"].as_str().unwrap_or("/"),
                    open_browser,
                    Some(opts.env),
                )
                .map(Some)
            }
            "door" => {
                let req = call.ok_or_else(|| io::Error::other("use --call OP"))?;
                let mut pool = open_door(host, owner, [req.operation.clone()], target)?;
                let invocation = Call {
                    prompt: owner.clone(),
                    op: req.operation.clone(),
                    input: req.input.clone(),
                };
                let result = if has("--door-check") || plan.command_id == "door.check" {
                    pool.door_check(invocation)?
                } else {
                    pool.run(invocation, false)?
                };
                if req.json {
                    println!(
                        "{}",
                        json!({"ok":true,"result":result.result,"engine":"local code","prompt_proven":false,"transaction":result.transaction})
                    )
                } else {
                    println!("{}", result.result)
                }
                Ok(Some(0))
            }
            _ => Err(io::Error::other("unsupported")),
        };
    }
    if !hosted_only_tests.is_empty() {
        for (owner, reason) in &hosted_reasons {
            if !executed_hosted.contains(owner) {
                eprintln!("{owner}: Interpreter ({reason})");
            }
        }
        for path in &hosted_only_tests {
            eprintln!("{path}: Interpreter");
        }
        let mut base = super::build_test_check_options(plan);
        base.affected = false;
        let ext = pdd_runtime::CheckOptionsExt {
            base,
            ..Default::default()
        };
        return Ok(Some(pdd_runtime::run_check_ext(
            opts.cwd,
            &hosted_only_tests,
            &ext,
            opts.env,
        )));
    }
    if has("--json") {
        let engine = if summary.hosted_turns > 0 {
            "mixed"
        } else {
            "local code"
        };
        println!(
            "{}",
            json!({
                "engine": engine,
                "accounting": summarize_session_accounting(
                    summary.local_turns,
                    summary.hosted_turns,
                    summary.hosted_ai_calls
                ),
                "ai_calls": summary.hosted_ai_calls,
                "prompt_proven": false,
                "exit_code": 0
            })
        )
    }
    Ok(Some(0))
}

fn unit_missing(now: &Snapshot) -> bool {
    now.unit().owned().is_empty()
}

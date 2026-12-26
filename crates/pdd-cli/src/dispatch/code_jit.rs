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
    compiled_test::binding::{load_code_config, validate_command_spec},
    CallRequest,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Read, Write},
};

fn command(v: &Value) -> io::Result<Vec<String>> {
    validate_command_spec(v, false).map_err(io::Error::other)
}

fn binding(v: &Value) -> io::Result<Binding> {
    let start = v.get("start").or_else(|| v.get("command")).unwrap_or(v);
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

/// None delegates to the hosted bridge. Once a local process starts, every
/// failure is terminal, including a lost reply from a side-effecting operation.
pub(super) fn dispatch(
    plan: &ParsedPlan,
    opts: &RunCliOptions<'_>,
    call: Option<&CallRequest>,
) -> Option<i32> {
    match route(plan, opts, call) {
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
) -> io::Result<Option<i32>> {
    let has = |s: &str| plan.options.contains_key(s);
    let surface = surface(plan);
    let test = surface == "test";
    let forced = has("--no-jit") || has("--interpreter-only");
    if [
        "--read",
        "--files",
        "--explain-bindings",
        "--scenario-only",
        "--reconcile",
        "--reconcile-stale",
        "--stop",
        "--save-last",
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
    let hosted = || {
        if (test && !has("--target") && !has("--jit")) || forced {
            eprintln!("Interpreter");
        }
        Ok(None)
    };
    let Some(root) = git_root(opts.cwd) else {
        return Ok(None);
    };
    let config = load_code_config(&root, None);
    let mut targets = config.commands;
    targets.extend(config.entries);
    targets.extend(config.targets);
    // Keep the complete binding map for the workspace approval fingerprint.
    if surface == "mcp" && !targets.values().any(|target| target["kind"] == "mcp") {
        return Ok(None);
    }
    let requested = plan.options.get("--target").and_then(|t| t.as_str());
    if requested.is_some() || has("--jit") {
        // Explicit compiled-test commands keep their own legacy manifest,
        // transport and parity reporting. Direct build/start bindings always
        // require the workspace grant and pinned executor.
        if !targets.values().any(|v| v.get("start").is_some()) {
            return Ok(None);
        }
        if requested == Some("both") {
            return Err(io::Error::other(
                "strict parity unavailable for build/start bindings",
            ));
        }
    }
    if targets.is_empty() {
        return hosted();
    }
    let found =
        discover_project(&root, false).map_err(|e| io::Error::other(e.message().to_owned()))?;
    let mut groups: BTreeMap<String, Vec<&MatchedTest>> = BTreeMap::new();
    let mut hosted_tests = Vec::new();
    let selected;
    if test {
        selected = select_tests(&found, &plan.operands);
        if !selected.unknown().is_empty()
            || !selected.untested().is_empty()
            || selected.selected().is_empty()
        {
            return hosted();
        }
        for t in selected.selected() {
            let owners = scenario_prompts(t);
            if owners.iter().any(|p| targets.contains_key(p)) {
                for owner in owners {
                    if targets.contains_key(&owner) {
                        groups.entry(owner).or_default().push(t)
                    } else {
                        hosted_tests.push(t.path().to_owned())
                    }
                }
            } else {
                hosted_tests.push(t.path().to_owned())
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
            groups.entry(owner.into()).or_default();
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
                groups.entry(owner.clone()).or_default();
            }
        }
    }
    if groups.is_empty() {
        return hosted();
    }
    if test
        && !forced
        && [
            "--affected",
            "--step",
            "--lf",
            "--journeys",
            "--retry",
            "--live-local",
        ]
        .iter()
        .any(|s| has(s))
    {
        return Err(io::Error::other("unsupported local selection"));
    }
    if !forced
        && [
            "--serve-token",
            "--serve-header",
            "--trust-proxy",
            "--allow-origins",
            "--live-local",
        ]
        .iter()
        .any(|s| has(s))
    {
        return Err(io::Error::other("unsupported local options"));
    }
    let bindings = targets
        .iter()
        .filter(|(_, v)| v["interpret_only"] != true && v["kind"] != "interpret-only")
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
        || opts.env.get("CI").is_some_and(|v| {
            v == "1"
                || v.eq_ignore_ascii_case("true")
                || v.eq_ignore_ascii_case("yes")
                || v.eq_ignore_ascii_case("on")
        });
    let dev = has("--dev") && !ci && !test;
    let mut local = BTreeMap::new();
    let mut cases = BTreeMap::new();
    let mut cold = BTreeSet::new();
    let mut completed = 0;
    let mut dev_outcome = None;
    for (owner, selected) in groups {
        let target = &targets[&owner];
        let interpret_only = target["interpret_only"] == true || target["kind"] == "interpret-only";
        let mut turn = Turn {
            surface: surface.into(),
            ci,
            dev,
            interpret_only,
            no_jit: forced,
            ..Default::default()
        };
        if interpret_only {
            if requested.is_some() || has("--offline") {
                return Err(io::Error::other("interpret-only"));
            }
            let d = route_session_turn(State::PromptOnly, &turn);
            eprintln!("{owner}: {} ({})", d.route, d.reason);
            hosted_tests.extend(selected.iter().map(|t| t.path().to_owned()));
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
            eprintln!("approval-required: review pdd.json and use pdd test --approve-workspace");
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
            // Delay verification until all selected units have passed policy.
            // A teammate's first local receipt requires the complete Story set.
            cold.insert(owner.clone());
            for case in found
                .tests()
                .iter()
                .filter(|t| scenario_prompts(t).contains(&owner))
            {
                cases.insert(case.path(), case);
            }
            if !cases.values().any(|t| scenario_prompts(t).contains(&owner)) {
                return Err(io::Error::other("missing-local-stories"));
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
                if requested.is_some() || has("--offline") {
                    return Err(io::Error::other(d.reason));
                }
                eprintln!("{owner}: Interpreter ({})", d.reason);
                hosted_tests.extend(selected.iter().map(|t| t.path().to_owned()));
            }
            _ => {
                if test {
                    for case in selected {
                        cases.insert(case.path(), case);
                    }
                }
                if development.is_some() {
                    dev_outcome = development;
                }
                local.insert(owner, required);
            }
        }
    }
    hosted_tests.sort();
    hosted_tests.dedup();
    if !hosted_tests.is_empty() && (requested.is_some() || has("--offline")) {
        return Err(io::Error::other("local code unavailable"));
    }
    if local.is_empty() {
        return Ok(None);
    }
    if cases.values().any(|t| {
        scenario_prompts(t)
            .iter()
            .any(|owner| !local.contains_key(owner))
    }) {
        return Err(io::Error::other("mixed-session-unavailable"));
    }
    if !cases.is_empty() {
        let tests: Vec<_> = cases.values().copied().collect();
        let mut executed = BTreeSet::new();
        let result = run_local_stories(
            &found,
            &tests,
            &targets,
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
                executed.insert(owner.to_owned());
            },
            |owner| {
                let failed = &local[owner];
                if !failed.policy.declared_unowned {
                    workspace.record_failure(owner, &failed.snapshot)?;
                }
                Ok(())
            },
        );
        completed = match result {
            Err(err) if !executed.is_empty() => {
                for owner in executed {
                    eprintln!("{owner}: local code (0 AI calls)");
                }
                eprintln!("Story failed: {err}");
                return Ok(Some(1));
            }
            other => other?,
        };
        for owner in &cold {
            workspace.record_pass(owner, &local[owner].snapshot, Origin::LocalStoryRun)?;
        }
    }
    for owner in local.keys() {
        let reason = if cold.contains(owner) {
            "verified Stories"
        } else if dev_outcome.is_some() {
            "unverified"
        } else if local[owner].policy.declared_unowned {
            "declared-unowned"
        } else {
            "ready"
        };
        eprintln!("{owner}: local code ({reason}, 0 AI calls)");
    }
    if !test {
        let required = local
            .into_values()
            .next()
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
            "http" => serve_http(
                host,
                plan.options
                    .get("--serve")
                    .and_then(|v| v.as_str()?.parse().ok())
                    .unwrap_or(0),
                target["ready"].as_str().unwrap_or("/"),
            )
            .map(Some),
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
    if !hosted_tests.is_empty() {
        for path in &hosted_tests {
            eprintln!("{path}: Interpreter");
        }
        let ext = pdd_runtime::CheckOptionsExt {
            base: super::build_test_check_options(plan),
            ..Default::default()
        };
        return Ok(Some(pdd_runtime::run_check_ext(
            opts.cwd,
            &hosted_tests,
            &ext,
            opts.env,
        )));
    }
    if has("--json") {
        println!(
            "{}",
            json!({"engine":"local code","accounting":summarize_session_accounting(completed as u64,0,0),"ai_calls":0,"prompt_proven":false,"exit_code":0})
        )
    }
    Ok(Some(0))
}
fn unit_missing(now: &Snapshot) -> bool {
    now.unit().owned().is_empty()
}

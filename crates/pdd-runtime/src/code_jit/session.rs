// Prompt: prompts/cli/code-space-jit-router.prompt.md

use super::{executor::error, *};
use crate::compiled_test::{
    checks::{resolve_step_input_refs, PriorStepOutcome, StepObservation},
    exact_json::{BigInt, ExactValue},
    grade_step_checks,
};
use pdd_core::discovery::{
    story_plan::{plan, PlanOptions},
    DiscoveredProject, MatchedTest,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    io::{self, Write},
    net::TcpListener,
    process::{Command, Stdio},
    thread,
};

pub fn loopback_port() -> io::Result<u16> {
    Ok(TcpListener::bind(("127.0.0.1", 0))?.local_addr()?.port())
}

pub fn serve_http(host: Executor, port: u16, ready: &str) -> io::Result<i32> {
    serve_http_with_options(host, port, ready, false, None)
}

pub fn serve_http_with_options(
    host: Executor,
    port: u16,
    ready: &str,
    open_browser: bool,
    env: Option<&BTreeMap<String, String>>,
) -> io::Result<i32> {
    let port = if port == 0 { loopback_port()? } else { port };
    let server = host.http(port, ready)?;
    let url = format!("http://127.0.0.1:{port}");
    println!("{url}");
    io::stdout().flush()?;
    if open_browser {
        let _ = launch_browser(&url, env);
    }
    server.wait()
}

fn lookup_env(env: Option<&BTreeMap<String, String>>, key: &str) -> Option<String> {
    match env {
        Some(map) => map.get(key).cloned(),
        None => std::env::var(key).ok(),
    }
}

pub fn should_open_browser(no_open: bool, env: Option<&BTreeMap<String, String>>) -> bool {
    if no_open {
        return false;
    }
    if lookup_env(env, "PDD_NO_BROWSER")
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
    {
        return false;
    }
    #[cfg(all(unix, not(target_os = "macos")))]
    {
        let display = lookup_env(env, "DISPLAY").unwrap_or_default();
        let wayland = lookup_env(env, "WAYLAND_DISPLAY").unwrap_or_default();
        if display.trim().is_empty() && wayland.trim().is_empty() {
            return false;
        }
    }
    true
}

fn launch_browser(url: &str, env: Option<&BTreeMap<String, String>>) -> io::Result<()> {
    if !should_open_browser(false, env) {
        return Ok(());
    }
    #[cfg(target_os = "macos")]
    let mut cmd = {
        let mut c = Command::new("open");
        c.arg(url);
        c
    };
    #[cfg(target_os = "windows")]
    let mut cmd = {
        let mut c = Command::new("cmd");
        c.args(["/c", "start", "", url]);
        c
    };
    #[cfg(all(unix, not(target_os = "macos")))]
    let mut cmd = {
        let mut c = Command::new("xdg-open");
        c.arg(url);
        c
    };
    if let Some(map) = env {
        cmd.env_clear().envs(map);
    }
    cmd.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    if let Ok(mut child) = cmd.spawn() {
        thread::spawn(move || {
            let _ = child.wait();
        });
    }
    Ok(())
}

pub fn relay_mcp(host: Executor) -> io::Result<i32> {
    host.mcp()?.relay()
}

pub fn target_invokes(target: &Value) -> Vec<(String, String)> {
    let mut out = Vec::new();
    if let Some(invokes) = target.get("invokes").and_then(Value::as_array) {
        for item in invokes {
            if let Some(pair) = item.as_array().filter(|a| a.len() == 2) {
                if let (Some(p), Some(o)) = (pair[0].as_str(), pair[1].as_str()) {
                    out.push((p.to_owned(), o.to_owned()));
                }
            } else if let (Some(p), Some(o)) = (item["prompt"].as_str(), item["op"].as_str()) {
                out.push((p.to_owned(), o.to_owned()));
            }
        }
    }
    out
}

pub fn open_door(
    host: Executor,
    prompt: &str,
    operations: impl IntoIterator<Item = String>,
    target: &Value,
) -> io::Result<DoorPool> {
    let mut config = DoorConfig::default();
    configure_door(&mut config, prompt, operations, target)?;
    let mut pool = DoorPool::new(config, target["seed"].as_str().unwrap_or(""))?;
    pool.bind(prompt.into(), host)?;
    Ok(pool)
}

/// Open a DoorPool for `root_prompt::root_op` along with every transitively declared
/// nested `invokes` callee target so permitted Door-to-Door calls succeed even when
/// the callee is not invoked directly at top level.
pub fn open_door_graph(
    root_prompt: &str,
    root_op: &str,
    targets: &serde_json::Map<String, Value>,
    mut open: impl FnMut(&str) -> io::Result<Executor>,
) -> io::Result<DoorPool> {
    let mut config = DoorConfig::default();
    let mut visited_routes: BTreeSet<(String, String)> = BTreeSet::new();
    let mut worklist: VecDeque<(String, String)> = VecDeque::new();
    let mut door_owners: BTreeSet<String> = BTreeSet::new();
    let mut seeds: BTreeSet<String> = BTreeSet::new();

    visited_routes.insert((root_prompt.to_owned(), root_op.to_owned()));
    worklist.push_back((root_prompt.to_owned(), root_op.to_owned()));

    while let Some((prompt, op)) = worklist.pop_front() {
        let Some(target) = targets.get(&prompt) else {
            if prompt == root_prompt {
                return Err(error("missing-binding"));
            }
            continue;
        };
        if target["kind"].as_str() != Some("door") {
            if prompt == root_prompt {
                return Err(error("unsupported"));
            }
            continue;
        }
        configure_door(&mut config, &prompt, [op], target)?;
        if let Some(seed) = target["seed"].as_str().filter(|s| !s.trim().is_empty()) {
            seeds.insert(seed.to_owned());
        }
        door_owners.insert(prompt);
        for (callee_prompt, callee_op) in target_invokes(target) {
            if targets
                .get(&callee_prompt)
                .is_some_and(|t| t["kind"].as_str() == Some("door"))
            {
                if visited_routes.insert((callee_prompt.clone(), callee_op.clone())) {
                    worklist.push_back((callee_prompt, callee_op));
                }
            } else if !targets.contains_key(&callee_prompt) {
                config.external_invokes.insert((callee_prompt, callee_op));
            }
        }
    }

    let joined_seed = seeds.into_iter().collect::<Vec<_>>().join(
        ";
",
    );
    let mut pool = DoorPool::new(config, &joined_seed)?;
    for owner in door_owners {
        let host = open(&owner)?;
        pool.bind(owner, host)?;
    }
    Ok(pool)
}

fn configure_door(
    config: &mut DoorConfig,
    prompt: &str,
    operations: impl IntoIterator<Item = String>,
    target: &Value,
) -> io::Result<()> {
    let mut setup_errors: BTreeSet<String> = BTreeSet::new();
    if let Some(raw_setup) = target.get("setup") {
        let setup: DoorSetup =
            serde_json::from_value(raw_setup.clone()).map_err(|_| error("door-invalid-setup"))?;
        validate_door_setup(&setup, config.fixed_time.as_deref())?;
        if config.fixed_time.is_none() {
            config.fixed_time = setup.fixed_time.clone();
        }
        for code in &setup.declared_errors {
            if !code.starts_with("door-") {
                setup_errors.insert(code.clone());
            }
        }
        if let Some(module) = setup.modules.get(prompt) {
            for code in module.errors.keys() {
                if !code.starts_with("door-") {
                    setup_errors.insert(code.clone());
                }
            }
        }
    }
    if let Some(ts) = target.get("fixed_time").and_then(Value::as_str) {
        let probe = DoorSetup {
            fixed_time: Some(ts.to_owned()),
            ..Default::default()
        };
        validate_door_setup(&probe, config.fixed_time.as_deref())?;
        if config.fixed_time.is_none() {
            config.fixed_time = Some(ts.to_owned());
        }
    }
    if let Some(statements) = target.get("statements") {
        let statements: BTreeMap<String, String> = serde_json::from_value(statements.clone())?;
        for (name, sql) in statements {
            if config.statements.get(&name).is_some_and(|s| s != &sql) {
                return Err(error("conflicting-statement"));
            }
            config.statements.insert(name, sql);
        }
    }
    for op in operations {
        let mut route = DoorRoute {
            door: prompt.into(),
            ..Default::default()
        };
        if let Some(actions) = target.get("actions") {
            route.actions = serde_json::from_value(actions.clone())?;
        }
        if let Some(errors) = target.get("errors") {
            route.errors = serde_json::from_value(errors.clone())?;
        }
        for code in &setup_errors {
            route.errors.insert(code.clone());
        }
        for (p, o) in target_invokes(target) {
            route.invokes.insert((p, o));
        }
        config.routes.insert((prompt.into(), op), route);
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct HostedStepOutcome {
    pub result: Option<ExactValue>,
    pub error: Option<ExactValue>,
    pub has_error: bool,
    pub world: Option<ExactValue>,
    pub calls: Option<ExactValue>,
    pub world_available: bool,
    pub calls_available: bool,
    pub ai_calls: Option<u64>,
    pub base_world_revision: Option<u64>,
    pub world_revision: Option<u64>,
    pub revision_contradiction: bool,
    pub side_effect_started: bool,
    pub outcome: Outcome,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunSummary {
    pub local_turns: u64,
    pub hosted_turns: u64,
    pub hosted_ai_calls: Option<u64>,
}

impl Default for RunSummary {
    fn default() -> Self {
        Self {
            local_turns: 0,
            hosted_turns: 0,
            hosted_ai_calls: Some(0),
        }
    }
}

struct StepOutput {
    result: Option<ExactValue>,
    error: Option<ExactValue>,
    has_error: bool,
    retained_writes: bool,
    world: Option<ExactValue>,
    calls: Option<ExactValue>,
    world_available: bool,
    calls_available: bool,
}

enum Session {
    Cli(Executor),
    Http(Http),
    Mcp(Mcp),
    Door(DoorPool),
}

fn mcp_error_value(reply: &Value) -> ExactValue {
    if let Some(err_obj) = reply.get("error").and_then(Value::as_object) {
        let code = err_obj
            .get("code")
            .map(|c| {
                c.as_str()
                    .map(String::from)
                    .unwrap_or_else(|| c.to_string())
            })
            .unwrap_or_else(|| "tool-error".to_string());
        let message = err_obj
            .get("message")
            .and_then(Value::as_str)
            .unwrap_or("MCP error")
            .to_string();
        let mut entries = vec![
            ("code".to_string(), ExactValue::String(code)),
            ("message".to_string(), ExactValue::String(message)),
        ];
        if let Some(data) = err_obj.get("data") {
            entries.push(("data".to_string(), ExactValue::from_serde(data)));
        }
        return ExactValue::Object(entries);
    }
    let result = &reply["result"];
    let text = result
        .get("content")
        .and_then(Value::as_array)
        .and_then(|arr| arr.first())
        .and_then(|item| item.get("text"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let code = result
        .get("structuredContent")
        .and_then(|s| s.get("code"))
        .and_then(Value::as_str)
        .unwrap_or("tool-error");
    let message = result
        .get("structuredContent")
        .and_then(|s| s.get("message"))
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .unwrap_or(if text.is_empty() {
            "MCP tool returned isError: true"
        } else {
            text
        });
    ExactValue::Object(vec![
        ("code".to_string(), ExactValue::String(code.to_string())),
        (
            "message".to_string(),
            ExactValue::String(message.to_string()),
        ),
    ])
}

fn http_error_value(status: u16, body: &Value) -> ExactValue {
    if let Some(err_val) = body.get("error") {
        if err_val.is_object() {
            return ExactValue::from_serde(err_val);
        }
        if let Some(code) = err_val.as_str() {
            let msg = body.get("message").and_then(Value::as_str).unwrap_or(code);
            return ExactValue::Object(vec![
                ("code".to_string(), ExactValue::String(code.to_string())),
                ("message".to_string(), ExactValue::String(msg.to_string())),
                (
                    "status".to_string(),
                    ExactValue::Int(BigInt::from_i64(status as i64)),
                ),
            ]);
        }
    }
    let code = body
        .get("code")
        .and_then(Value::as_str)
        .map(String::from)
        .unwrap_or_else(|| status.to_string());
    let msg = body
        .get("message")
        .and_then(Value::as_str)
        .map(String::from)
        .unwrap_or_else(|| format!("HTTP {status}"));
    ExactValue::Object(vec![
        ("code".to_string(), ExactValue::String(code)),
        ("message".to_string(), ExactValue::String(msg)),
        (
            "status".to_string(),
            ExactValue::Int(BigInt::from_i64(status as i64)),
        ),
    ])
}

impl Session {
    fn invoke(
        &mut self,
        owner: &str,
        op: &str,
        input: Value,
        has_expected_error: bool,
        expected_world_revision: u64,
        mut observed: impl FnMut(&str),
    ) -> io::Result<StepOutput> {
        match self {
            Self::Cli(host) => {
                let args: Vec<String> =
                    serde_json::from_value(input.get("argv").cloned().unwrap_or(json!([])))?;
                let stdin = match input.get("stdin") {
                    None => "",
                    Some(v) => v.as_str().ok_or_else(|| error("invalid-stdin"))?,
                };
                let out = host.cli(&args, stdin.as_bytes())?;
                observed(owner);
                let val = json!({
                    "stdout": String::from_utf8_lossy(&out.stdout),
                    "stderr": String::from_utf8_lossy(&out.stderr),
                    "exit_code": out.status.code(),
                });
                Ok(StepOutput {
                    result: Some(ExactValue::from_serde(&val)),
                    error: None,
                    has_error: false,
                    retained_writes: true,
                    world: None,
                    calls: None,
                    world_available: false,
                    calls_available: false,
                })
            }
            Self::Door(pool) => {
                let step = pool.run_step_at(
                    Call {
                        prompt: owner.into(),
                        op: op.into(),
                        input,
                    },
                    false,
                    expected_world_revision,
                )?;
                observed(owner);
                for (callee, _) in &step.invoked {
                    observed(callee);
                }
                let error_exact = step
                    .error
                    .as_ref()
                    .map(|e| ExactValue::from_serde(&json!(e)));
                let result_exact = step.result.as_ref().map(ExactValue::from_serde);
                Ok(StepOutput {
                    result: result_exact,
                    error: error_exact,
                    has_error: step.error.is_some(),
                    retained_writes: step.transaction == "retain",
                    world: Some(ExactValue::from_serde(&step.world)),
                    calls: Some(ExactValue::from_serde(&step.calls)),
                    world_available: true,
                    calls_available: true,
                })
            }
            Self::Mcp(client) => {
                let reply = client.request("tools/call", json!({"name":op,"arguments":input}))?;
                observed(owner);
                if reply.get("error").is_some() || reply["result"]["isError"] == true {
                    if has_expected_error {
                        return Ok(StepOutput {
                            result: None,
                            error: Some(mcp_error_value(&reply)),
                            has_error: true,
                            retained_writes: false,
                            world: None,
                            calls: None,
                            world_available: false,
                            calls_available: false,
                        });
                    }
                    return Err(error("tool-error"));
                }
                let val = reply["result"]
                    .get("structuredContent")
                    .unwrap_or(&reply["result"]);
                Ok(StepOutput {
                    result: Some(ExactValue::from_serde(val)),
                    error: None,
                    has_error: false,
                    retained_writes: true,
                    world: None,
                    calls: None,
                    world_available: false,
                    calls_available: false,
                })
            }
            Self::Http(server) => {
                if has_expected_error {
                    let (status, body) = server.request_raw(&format!("/{op}"), Some(&input))?;
                    observed(owner);
                    if status >= 400 {
                        return Ok(StepOutput {
                            result: None,
                            error: Some(http_error_value(status, &body)),
                            has_error: true,
                            retained_writes: false,
                            world: None,
                            calls: None,
                            world_available: false,
                            calls_available: false,
                        });
                    }
                    return Ok(StepOutput {
                        result: Some(ExactValue::from_serde(&body)),
                        error: None,
                        has_error: false,
                        retained_writes: true,
                        world: None,
                        calls: None,
                        world_available: false,
                        calls_available: false,
                    });
                }
                let val = server.request(&format!("/{op}"), Some(&input))?;
                observed(owner);
                Ok(StepOutput {
                    result: Some(ExactValue::from_serde(&val)),
                    error: None,
                    has_error: false,
                    retained_writes: true,
                    world: None,
                    calls: None,
                    world_available: false,
                    calls_available: false,
                })
            }
        }
    }
}

fn expected_error_matches(step: &ExactValue, error_val: Option<&ExactValue>) -> bool {
    let Some(want) = step
        .get("expected_error")
        .and_then(ExactValue::as_str)
        .filter(|s| !s.is_empty())
    else {
        return true;
    };
    match error_val {
        Some(ExactValue::String(actual)) => actual == want,
        Some(obj) => obj
            .get("code")
            .and_then(ExactValue::as_str)
            .is_some_and(|actual| actual == want),
        None => false,
    }
}

/// A fresh process group and scratch database per scenario. Grade using the same
/// canonical Story document, references and check operators as --target code.
pub fn run_local_stories(
    found: &DiscoveredProject,
    tests: &[&MatchedTest],
    targets: &serde_json::Map<String, Value>,
    open: impl FnMut(&str) -> io::Result<Executor>,
    observed: impl FnMut(&str),
    failed: impl FnMut(&str) -> io::Result<()>,
) -> io::Result<usize> {
    let summary = run_stories_with_hosted(
        found,
        tests,
        targets,
        |_| true,
        open,
        observed,
        |_| {},
        failed,
        |_, _, _, _, _, _, _, _| Err(error("mixed-session-unavailable")),
    )?;
    Ok(summary.local_turns as usize)
}

/// Execute Stories whose steps may run locally, on the hosted Interpreter, or a mix
/// of both within a single Story while preserving `$step_result` chaining, session
/// revision continuity, world/calls/error grading, and contract failure invalidation.
#[allow(clippy::too_many_arguments)]
pub fn run_stories_with_hosted(
    found: &DiscoveredProject,
    tests: &[&MatchedTest],
    targets: &serde_json::Map<String, Value>,
    mut is_local_owner: impl FnMut(&str) -> bool,
    mut open: impl FnMut(&str) -> io::Result<Executor>,
    mut observed_local: impl FnMut(&str),
    mut observed_hosted: impl FnMut(&str),
    mut failed: impl FnMut(&str) -> io::Result<()>,
    mut invoke_hosted: impl FnMut(
        &MatchedTest,
        &str,
        &str,
        &ExactValue,
        &Value,
        u64,
        bool,
        bool,
    ) -> io::Result<HostedStepOutcome>,
) -> io::Result<RunSummary> {
    if tests.is_empty() {
        return Err(error("missing-local-stories"));
    }
    let stories = plan(
        found,
        tests,
        PlanOptions {
            include_documents: true,
            explicit_file: false,
        },
    );
    let mut summary = RunSummary::default();
    for test in tests {
        let file = stories
            .files
            .get(test.path())
            .ok_or_else(|| error("missing-scenario"))?;
        if let Some(problem) = file.inspection.refusals().first() {
            return Err(error(problem.message()));
        }
        if let Some(problem) = stories.coverage_problem(test.story_path().unwrap_or(test.story())) {
            return Err(error(problem.message()));
        }
        let doc = file
            .exact_document()
            .ok_or_else(|| error("invalid-scenario"))?;
        let steps = doc
            .get("steps")
            .and_then(ExactValue::as_array)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| error("missing-steps"))?;
        let prompt_only_steps: HashSet<&str> = test
            .prompt_only_steps()
            .iter()
            .map(String::as_str)
            .collect();
        let mut operations = BTreeMap::<String, BTreeSet<String>>::new();
        let mut door_worklist: VecDeque<(String, String)> = VecDeque::new();
        let mut visited_door_routes: BTreeSet<(String, String)> = BTreeSet::new();
        for step in steps {
            let id = step
                .get("step_id")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-step-id"))?;
            let owner = step
                .get("entry_path")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-entry"))?;
            let op = step
                .get("operation")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-operation"))?;
            if is_local_owner(owner) && !prompt_only_steps.contains(id) {
                operations
                    .entry(owner.to_owned())
                    .or_default()
                    .insert(op.into());
                if targets
                    .get(owner)
                    .is_some_and(|t| t["kind"].as_str() == Some("door"))
                    && visited_door_routes.insert((owner.to_owned(), op.to_owned()))
                {
                    door_worklist.push_back((owner.to_owned(), op.to_owned()));
                }
            }
        }
        // Expand transitively declared Door `invokes` callees so permitted nested
        // Door calls are registered and bound even when not top-level Story steps.
        while let Some((caller, _op)) = door_worklist.pop_front() {
            if let Some(target) = targets.get(&caller) {
                for (callee, callee_op) in target_invokes(target) {
                    if is_local_owner(&callee)
                        && targets
                            .get(&callee)
                            .is_some_and(|t| t["kind"].as_str() == Some("door"))
                    {
                        operations
                            .entry(callee.clone())
                            .or_default()
                            .insert(callee_op.clone());
                        if visited_door_routes.insert((callee.clone(), callee_op.clone())) {
                            door_worklist.push_back((callee, callee_op));
                        }
                    }
                }
            }
        }
        let mut sessions = HashMap::new();
        let mut doors = Vec::new();
        let mut config = DoorConfig {
            record: true,
            ..DoorConfig::default()
        };
        let mut seeds = BTreeSet::new();
        for (owner, ops) in operations {
            let target = targets
                .get(&owner)
                .ok_or_else(|| error("missing-binding"))?;
            let host = match open(&owner) {
                Ok(h) => h,
                Err(err) => {
                    let _ = failed(&owner);
                    return Err(err);
                }
            };
            let session = match target["kind"].as_str().unwrap_or("cli") {
                "cli" => Session::Cli(host),
                "door" => {
                    configure_door(&mut config, &owner, ops, target)?;
                    if let Some(seed) = target["seed"].as_str().filter(|s| !s.trim().is_empty()) {
                        seeds.insert(seed.to_owned());
                    }
                    doors.push((owner, host));
                    continue;
                }
                "mcp" => {
                    let mut client = match host.mcp() {
                        Ok(c) => c,
                        Err(err) => {
                            observed_local(&owner);
                            let _ = failed(&owner);
                            return Err(err);
                        }
                    };
                    let init = match client.request(
                        "initialize",
                        json!({"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"pdd","version":env!("CARGO_PKG_VERSION")}}),
                    ) {
                        Ok(v) => v,
                        Err(err) => {
                            observed_local(&owner);
                            let _ = failed(&owner);
                            return Err(err);
                        }
                    };
                    if init.get("error").is_some() {
                        observed_local(&owner);
                        let _ = failed(&owner);
                        return Err(error("initialize-failed"));
                    }
                    if let Err(err) = client.notify("notifications/initialized", json!({})) {
                        observed_local(&owner);
                        let _ = failed(&owner);
                        return Err(err);
                    }
                    Session::Mcp(client)
                }
                "http" => {
                    match host.http(loopback_port()?, target["ready"].as_str().unwrap_or("/")) {
                        Ok(server) => Session::Http(server),
                        Err(err) => {
                            observed_local(&owner);
                            let _ = failed(&owner);
                            return Err(err);
                        }
                    }
                }
                _ => return Err(error("unsupported")),
            };
            sessions.insert(owner, session);
        }
        // Mark declared `invokes` targets that belong to prompt-only modules (not bound
        // in `targets`) as external invokes so calling them signals `door-callee-interpreter`
        // for clean Interpreter fallback rather than `door-invoke-denied`.
        let external_targets: Vec<Target> = config
            .routes
            .values()
            .flat_map(|r| r.invokes.iter())
            .filter(|t| !config.routes.contains_key(*t) && !targets.contains_key(&t.0))
            .cloned()
            .collect();
        config.external_invokes.extend(external_targets);
        // All doors in this Story share the same transactional port state.
        let mut door = if doors.is_empty() {
            None
        } else {
            let mut pool =
                DoorPool::new(config, &seeds.into_iter().collect::<Vec<_>>().join(";\n"))?;
            for (owner, host) in doors {
                if let Err(err) = pool.bind(owner.clone(), host) {
                    observed_local(&owner);
                    let _ = failed(&owner);
                    return Err(err);
                }
            }
            Some(Session::Door(pool))
        };
        let mut prior = HashMap::new();
        let mut checked = false;
        let authored_initial_world = doc
            .get("initial_world")
            .filter(|v| !matches!(v, ExactValue::Null))
            .map(ExactValue::to_serde);
        let mut session_world: Value = if let Some(Session::Door(pool)) = door.as_mut() {
            if let Some(init_w) = authored_initial_world.as_ref() {
                pool.sync_hosted_state(Some(init_w), 0)?;
            }
            pool.current_world()?
        } else {
            authored_initial_world.unwrap_or(Value::Null)
        };
        let mut world_revision: u64 = 0;
        let mut door_needs_world_sync = false;
        let mut hosted_started = false;
        for step in steps {
            let id = step
                .get("step_id")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-step-id"))?;
            let op = step
                .get("operation")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-operation"))?;
            let input =
                resolve_step_input_refs(step.get("input").unwrap_or(&ExactValue::Null), &prior)
                    .map_err(io::Error::other)?;
            let owner = step
                .get("entry_path")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-entry"))?;
            let has_expected_error = step.has_key("expected_error");
            let step_is_local = is_local_owner(owner) && !prompt_only_steps.contains(id);
            let (
                step_out,
                hosted_ai,
                reply_expected_revision,
                reply_side_effect_started,
                reply_outcome,
            ) = if step_is_local {
                let session = sessions
                    .get_mut(owner)
                    .or(door.as_mut())
                    .ok_or_else(|| error("missing-session"))?;
                if let Session::Door(pool) = session {
                    if door_needs_world_sync {
                        pool.sync_hosted_state(
                            (!session_world.is_null()).then_some(&session_world),
                            world_revision,
                        )?;
                        door_needs_world_sync = false;
                    } else if pool.revision() != world_revision {
                        pool.advance_revision_only(world_revision)?;
                    }
                }
                let out = match session.invoke(
                    owner,
                    op,
                    input.to_serde(),
                    has_expected_error,
                    world_revision,
                    |p| observed_local(p),
                ) {
                    Ok(out) => out,
                    Err(err) => {
                        if err.to_string() == "door-callee-interpreter" {
                            return Err(err);
                        }
                        // A transport, MCP tool, or Door failure ran against this local
                        // binding and must invalidate any warm passing receipt, including
                        // any nested Door callees invoked before the failure.
                        observed_local(owner);
                        let _ = failed(owner);
                        if let Session::Door(pool) = session {
                            for callee in pool.take_last_failed_invoked() {
                                if callee != owner {
                                    observed_local(&callee);
                                    let _ = failed(&callee);
                                }
                            }
                        }
                        return Err(err);
                    }
                };
                let local_outcome = if out.has_error && !out.retained_writes {
                    Outcome::DomainError
                } else {
                    Outcome::Returned
                };
                (out, Some(0u64), world_revision, false, local_outcome)
            } else {
                let out = invoke_hosted(
                    test,
                    owner,
                    op,
                    &input,
                    &session_world,
                    world_revision,
                    has_expected_error,
                    !hosted_started,
                )?;
                hosted_started = true;
                observed_hosted(owner);
                if !out.revision_contradiction
                    && out.base_world_revision.is_none()
                    && out.world_revision.is_none()
                    && !out.side_effect_started
                    && !matches!(out.outcome, Outcome::Unknown)
                {
                    // Hosted reply omitted state revision completely (with no uncertain
                    // side effect); let the router fall back to running this Story wholly
                    // on the Interpreter instead of failing with `revision-mismatch`.
                    return Err(error("hosted-revision-omitted"));
                }
                let expected_post = if matches!(out.outcome, Outcome::Returned) {
                    world_revision.saturating_add(1)
                } else {
                    world_revision
                };
                let reply_expected_revision = if out.revision_contradiction {
                    world_revision.wrapping_add(1)
                } else {
                    match (out.base_world_revision, out.world_revision) {
                        (Some(base_rev), Some(post_rev)) => {
                            if base_rev == world_revision && post_rev == expected_post {
                                world_revision
                            } else {
                                world_revision.wrapping_add(1)
                            }
                        }
                        (Some(base_rev), None) => base_rev,
                        (None, Some(post_rev)) => {
                            if post_rev == expected_post {
                                world_revision
                            } else {
                                world_revision.wrapping_add(1)
                            }
                        }
                        (None, None) => {
                            // Every hosted reply in a mixed session must carry explicit
                            // revision evidence (`base_world_revision`, `expected_world_revision`,
                            // or `world_revision`) so delayed replies cannot advance later turns.
                            world_revision.wrapping_add(1)
                        }
                    }
                };
                (
                    StepOutput {
                        result: out.result,
                        error: out.error,
                        has_error: out.has_error,
                        retained_writes: !out.has_error,
                        world: out.world,
                        calls: out.calls,
                        world_available: out.world_available,
                        calls_available: out.calls_available,
                    },
                    out.ai_calls,
                    reply_expected_revision,
                    out.side_effect_started,
                    out.outcome,
                )
            };
            let next_world = step_out.world.as_ref().map(ExactValue::to_serde);
            let hosted_mutated_world = !step_is_local
                && matches!(reply_outcome, Outcome::Returned)
                && next_world.as_ref().is_some_and(|w| !w.is_null());
            let advance = advance_session_turn(Transition {
                world: session_world.clone(),
                world_revision,
                expected_world_revision: reply_expected_revision,
                outcome: reply_outcome,
                side_effect_started: reply_side_effect_started,
                next_world,
            });
            if !advance.accepted {
                if step_is_local {
                    let _ = failed(owner);
                }
                return Err(error(advance.error_code.unwrap_or("revision-mismatch")));
            }
            session_world = advance.world;
            world_revision = advance.world_revision;
            if hosted_mutated_world {
                if let Some(Session::Door(pool)) = door.as_mut() {
                    pool.sync_hosted_state(
                        (!session_world.is_null()).then_some(&session_world),
                        world_revision,
                    )?;
                    session_world = pool.current_world()?;
                    door_needs_world_sync = false;
                } else {
                    door_needs_world_sync = true;
                }
            }
            // Always grade world checks against the post-transition authoritative
            // `session_world` so a rolled-back `DomainError` cannot pass against
            // rejected `next_world` mutations.
            let authoritative_world = if step_out.world_available {
                Some(ExactValue::from_serde(&session_world))
            } else {
                None
            };
            let grade = grade_step_checks(
                step,
                &StepObservation {
                    result: step_out.result.as_ref(),
                    error: step_out.error.as_ref(),
                    has_error: step_out.has_error,
                    input: &input,
                    world: authoritative_world.as_ref(),
                    calls: step_out.calls.as_ref(),
                    world_available: step_out.world_available,
                    calls_available: step_out.calls_available,
                },
            );
            let error_code_ok =
                !has_expected_error || expected_error_matches(step, step_out.error.as_ref());
            if grade.get("status").and_then(ExactValue::as_str) != Some("passed") || !error_code_ok
            {
                if step_is_local {
                    failed(owner)?;
                }
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("failed-contract {} {id}", test.path()),
                ));
            }
            checked |= has_expected_error
                || step
                    .get("checks")
                    .and_then(ExactValue::as_array)
                    .is_some_and(|a| !a.is_empty());
            if step_out.has_error {
                prior.insert(
                    id.into(),
                    PriorStepOutcome::Error(step_out.error.unwrap_or(ExactValue::Null)),
                );
            } else {
                prior.insert(
                    id.into(),
                    PriorStepOutcome::Result(step_out.result.unwrap_or(ExactValue::Null)),
                );
            }
            if step_is_local {
                summary.local_turns += 1;
            } else {
                summary.hosted_turns += 1;
                summary.hosted_ai_calls = match (summary.hosted_ai_calls, hosted_ai) {
                    (Some(acc), Some(n)) => Some(acc.saturating_add(n)),
                    _ => None,
                };
            }
        }
        if !checked {
            return Err(error("missing-checks"));
        }
    }
    Ok(summary)
}

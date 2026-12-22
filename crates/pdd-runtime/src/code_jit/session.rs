// Prompt: prompts/cli/code-space-jit-router.prompt.md

use super::{executor::error, *};
use crate::compiled_test::{
    checks::{resolve_step_input_refs, PriorStepOutcome, StepObservation},
    exact_json::ExactValue,
    grade_step_checks,
};
use pdd_core::discovery::{
    story_plan::{plan, PlanOptions},
    DiscoveredProject, MatchedTest,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    io::{self, BufRead, Write},
    net::TcpListener,
    time::Duration,
};

pub fn loopback_port() -> io::Result<u16> {
    Ok(TcpListener::bind(("127.0.0.1", 0))?.local_addr()?.port())
}

pub fn serve_http(host: Executor, port: u16, ready: &str) -> io::Result<i32> {
    let port = if port == 0 { loopback_port()? } else { port };
    let mut server = host.http(port, ready)?;
    println!("http://127.0.0.1:{port}");
    io::stdout().flush()?;
    loop {
        if let Some(status) = server.child.0.try_wait()? {
            return Ok(status.code().unwrap_or(1));
        }
        server.host.check()?;
        std::thread::sleep(Duration::from_millis(250));
    }
}

pub fn relay_mcp(host: Executor) -> io::Result<i32> {
    let mut client = host.mcp()?;
    for line in io::stdin().lock().lines() {
        let frame: Value = serde_json::from_str(&line?)?;
        let method = frame["method"]
            .as_str()
            .filter(|_| frame["jsonrpc"] == "2.0")
            .ok_or_else(|| error("invalid-json-rpc"))?;
        if let Some(id) = frame.get("id") {
            let mut reply = client.request(method, frame["params"].clone())?;
            reply["id"] = id.clone();
            println!("{reply}");
            io::stdout().flush()?;
        } else {
            client.notify(method, frame["params"].clone())?
        }
    }
    Ok(0)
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

fn configure_door(
    config: &mut DoorConfig,
    prompt: &str,
    operations: impl IntoIterator<Item = String>,
    target: &Value,
) -> io::Result<()> {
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
        config.routes.insert((prompt.into(), op), route);
    }
    Ok(())
}

enum Session {
    Cli(Executor),
    Http(Http),
    Mcp(Mcp),
    Door(DoorPool),
}
impl Session {
    fn invoke(
        &mut self,
        owner: &str,
        op: &str,
        input: Value,
        observed: impl FnOnce(),
    ) -> io::Result<Value> {
        match self {
            Self::Cli(host) => {
                let args: Vec<String> =
                    serde_json::from_value(input.get("argv").cloned().unwrap_or(json!([])))?;
                let stdin = match input.get("stdin") {
                    None => "",
                    Some(v) => v.as_str().ok_or_else(|| error("invalid-stdin"))?,
                };
                let out = host.cli(&args, stdin.as_bytes())?;
                Ok(
                    json!({"stdout":String::from_utf8_lossy(&out.stdout),"stderr":String::from_utf8_lossy(&out.stderr),"exit_code":out.status.code()}),
                )
            }
            Self::Door(pool) => Ok(pool
                .run(
                    Call {
                        prompt: owner.into(),
                        op: op.into(),
                        input,
                    },
                    false,
                )?
                .result),
            Self::Mcp(client) => {
                let reply = client.request("tools/call", json!({"name":op,"arguments":input}))?;
                if reply.get("error").is_some() || reply["result"]["isError"] == true {
                    // An error reply still confirms that the tool ran.
                    observed();
                    return Err(error("tool-error"));
                }
                Ok(reply["result"]
                    .get("structuredContent")
                    .unwrap_or(&reply["result"])
                    .clone())
            }
            Self::Http(server) => server.request(&format!("/{op}"), Some(&input)),
        }.inspect(|_| observed())
    }
}

/// A fresh process group and scratch database per scenario. Grade using the same
/// canonical Story document, references and check operators as --target code.
pub fn run_local_stories(
    found: &DiscoveredProject,
    tests: &[&MatchedTest],
    targets: &serde_json::Map<String, Value>,
    mut open: impl FnMut(&str) -> io::Result<Executor>,
    mut observed: impl FnMut(&str),
    mut failed: impl FnMut(&str) -> io::Result<()>,
) -> io::Result<usize> {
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
    let mut turns = 0;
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
        if !test.prompt_only_steps().is_empty() {
            return Err(error("mixed-session-unavailable"));
        }
        let mut operations = BTreeMap::<&str, BTreeSet<String>>::new();
        for step in steps {
            let owner = step
                .get("entry_path")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-entry"))?;
            let op = step
                .get("operation")
                .and_then(ExactValue::as_str)
                .ok_or_else(|| error("missing-operation"))?;
            operations.entry(owner).or_default().insert(op.into());
        }
        let mut sessions = HashMap::new();
        let mut doors = Vec::new();
        let mut config = DoorConfig::default();
        let mut seeds = BTreeSet::new();
        for (owner, ops) in operations {
            let target = targets.get(owner).ok_or_else(|| error("missing-binding"))?;
            let host = open(owner)?;
            let session = match target["kind"].as_str().unwrap_or("cli") {
                "cli" => Session::Cli(host),
                "door" => {
                    configure_door(&mut config, owner, ops, target)?;
                    if let Some(seed) = target["seed"].as_str() {
                        seeds.insert(seed);
                    }
                    doors.push((owner, host));
                    continue;
                }
                "mcp" => {
                    let mut client = host.mcp()?;
                    let init=client.request("initialize",json!({"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"pdd","version":env!("CARGO_PKG_VERSION")}}))?;
                    if init.get("error").is_some() {
                        return Err(error("initialize-failed"));
                    }
                    client.notify("notifications/initialized", json!({}))?;
                    Session::Mcp(client)
                }
                "http" => Session::Http(
                    host.http(loopback_port()?, target["ready"].as_str().unwrap_or("/"))?,
                ),
                _ => return Err(error("unsupported")),
            };
            sessions.insert(owner, session);
        }
        // All doors in this Story share the same transactional port state.
        let mut door = if doors.is_empty() {
            None
        } else {
            let mut pool =
                DoorPool::new(config, &seeds.into_iter().collect::<Vec<_>>().join(";\n"))?;
            for (owner, host) in doors {
                pool.bind(owner.into(), host)?
            }
            Some(Session::Door(pool))
        };
        let mut prior = HashMap::new();
        let mut checked = false;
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
            let session = sessions
                .get_mut(owner)
                .or(door.as_mut())
                .ok_or_else(|| error("missing-session"))?;
            let result =
                ExactValue::from_serde(
                    &session.invoke(owner, op, input.to_serde(), || observed(owner))?,
                );
            let grade = grade_step_checks(
                step,
                &StepObservation {
                    result: Some(&result),
                    error: None,
                    has_error: false,
                    input: &input,
                    world: None,
                    calls: None,
                    world_available: false,
                    calls_available: false,
                },
            );
            if grade.get("status").and_then(ExactValue::as_str) != Some("passed") {
                failed(owner)?;
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("failed-contract {} {id}", test.path()),
                ));
            }
            checked |= step
                .get("checks")
                .and_then(ExactValue::as_array)
                .is_some_and(|a| !a.is_empty());
            prior.insert(id.into(), PriorStepOutcome::Result(result));
            turns += 1;
        }
        if !checked {
            return Err(error("missing-checks"));
        }
    }
    Ok(turns)
}

// Prompt: prompts/cli/code-space-jit-router.prompt.md

use super::{
    door::{
        validate_door_setup, Call, DoorConfig, DoorError, DoorPool, DoorRoute, DoorSetup, Target,
    },
    door_sql::{DatabaseResource, DbGrants},
    executor::{error, Executor},
    session::{loopback_port, target_invokes},
};
use crate::{
    bridge::{RealCodeHandoff, RealCodeUnit},
    compiled_test::binding::load_code_config,
};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
};

pub const HOST_EXEC_REAL_ARG: &str = "__pdd-host-exec-real";
const MAX_LINE_BYTES: usize = 4 * 1024 * 1024;

#[derive(Debug, Deserialize)]
struct DbResourceReq {
    #[serde(default)]
    seed: String,
    #[serde(default)]
    source_path: Option<String>,
    #[serde(default)]
    grants: Option<DbGrants>,
}

#[derive(Debug, Deserialize)]
struct ExecCallReq {
    prompt: String,
    op: String,
    #[serde(default)]
    input: Value,
}

#[derive(Debug, Deserialize)]
struct ExecRequest {
    #[serde(default)]
    v: Option<String>,
    #[serde(rename = "type")]
    kind: String,
    #[serde(default)]
    handoff: Option<RealCodeHandoff>,
    #[serde(default)]
    allow_unverified: bool,
    #[serde(default)]
    call: Option<ExecCallReq>,
    #[serde(default)]
    world: Option<Value>,
    #[serde(default)]
    clock: Option<String>,
    #[serde(default)]
    local_test_mode: Option<bool>,
    #[serde(default)]
    comparison_only: bool,
    #[serde(default)]
    databases: BTreeMap<String, DbResourceReq>,
    #[serde(default)]
    actions: Vec<String>,
    #[serde(default)]
    statements: BTreeMap<String, String>,
    #[serde(default)]
    errors: Vec<String>,
    #[serde(default)]
    invokes: Vec<Value>,
}

struct ActiveDoorSession {
    key: String,
    pool: DoorPool,
    worktree: PathBuf,
    targets: serde_json::Map<String, Value>,
    local_test_mode: bool,
    default_actions: BTreeSet<String>,
    default_errors: BTreeSet<String>,
    default_invokes: BTreeSet<Target>,
    default_db_grants: BTreeMap<String, DbGrants>,
}

fn read_bounded_line(reader: &mut impl BufRead) -> io::Result<Option<String>> {
    let mut buf = Vec::new();
    let mut total = 0usize;
    loop {
        let available = reader.fill_buf()?;
        if available.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            break;
        }
        if let Some(pos) = available.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if total + take > MAX_LINE_BYTES {
                return Err(error("host-exec-frame-too-large"));
            }
            buf.extend_from_slice(&available[..take]);
            reader.consume(take);
            break;
        }
        let len = available.len();
        if total + len > MAX_LINE_BYTES {
            return Err(error("host-exec-frame-too-large"));
        }
        buf.extend_from_slice(available);
        total += len;
        reader.consume(len);
    }
    String::from_utf8(buf)
        .map(Some)
        .map_err(|_| error("host-exec-invalid-utf8"))
}

fn write_json_line(out: &mut impl Write, val: &Value) -> io::Result<()> {
    serde_json::to_writer(&mut *out, val).map_err(io::Error::other)?;
    out.write_all(b"\n")?;
    out.flush()
}

fn parse_invoke_list(items: &[Value]) -> Vec<Target> {
    let mut out = Vec::new();
    for item in items {
        if let Some(pair) = item.as_array().filter(|a| a.len() == 2) {
            if let (Some(p), Some(o)) = (pair[0].as_str(), pair[1].as_str()) {
                out.push((p.to_owned(), o.to_owned()));
            }
        } else if let (Some(p), Some(o)) = (item["prompt"].as_str(), item["op"].as_str()) {
            out.push((p.to_owned(), o.to_owned()));
        }
    }
    out
}

fn load_worktree_targets(worktree: &Path) -> serde_json::Map<String, Value> {
    let config = load_code_config(worktree, None);
    let mut targets = serde_json::Map::new();
    if config.present && config.valid {
        for (k, v) in config.entries {
            targets.insert(k, v);
        }
        for (k, v) in config.targets {
            targets.insert(k, v);
        }
    }
    targets
}

fn resolve_db_source_path(worktree: &Path, raw: &str) -> io::Result<PathBuf> {
    if raw.is_empty() || raw.contains('\0') || raw.split(['/', '\\']).any(|seg| seg == "..") {
        return Err(error("door-resource-denied"));
    }
    let p = Path::new(raw);
    let full = if p.is_absolute() {
        p.to_path_buf()
    } else {
        worktree.join(p)
    };
    let canon_root = fs::canonicalize(worktree)?;
    let canon = fs::canonicalize(&full).map_err(|_| error("door-resource-denied"))?;
    if !canon.starts_with(&canon_root) || !canon.is_file() {
        return Err(error("door-resource-denied"));
    }
    Ok(canon)
}

fn parse_target_databases(
    worktree: &Path,
    target: &Value,
    out: &mut BTreeMap<String, DatabaseResource>,
) -> io::Result<()> {
    let Some(map) = target.get("databases").and_then(Value::as_object) else {
        return Ok(());
    };
    for (name, raw) in map {
        let seed = raw
            .get("seed")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let source_path = match raw.get("source_path").and_then(Value::as_str) {
            Some(s) if !s.trim().is_empty() => Some(resolve_db_source_path(worktree, s)?),
            _ => None,
        };
        let grants = match raw.get("grants") {
            Some(g) => serde_json::from_value::<DbGrants>(g.clone())
                .map_err(|_| error("door-invalid-setup"))?,
            None => DbGrants {
                read: true,
                write: true,
            },
        };
        out.insert(
            name.clone(),
            DatabaseResource {
                seed,
                source_path,
                grants,
            },
        );
    }
    Ok(())
}

fn collect_setup_db_resources(setup: &DoorSetup) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for sub in setup.substitutions.values() {
        if sub.kind == "database" {
            if let Some(res) = sub.resource.as_deref() {
                names.insert(res.to_owned());
            }
        }
    }
    for m in setup.modules.values() {
        if let Some(sub) = m.swap.as_ref().filter(|s| s.kind == "database") {
            if let Some(res) = sub.resource.as_deref() {
                names.insert(res.to_owned());
            }
        }
    }
    names
}

fn collect_setup_prompt_invokes(setup: &DoorSetup) -> BTreeSet<Target> {
    let mut out = BTreeSet::new();
    for sub in setup.substitutions.values() {
        if sub.kind == "prompt" {
            if let Some(prompt) = sub.prompt.as_deref() {
                if let Some(m) = setup.modules.get(prompt) {
                    for op in m.operations.keys() {
                        out.insert((prompt.to_owned(), op.clone()));
                    }
                }
            }
        }
    }
    for (prompt, m) in &setup.modules {
        if let Some(sub) = m.swap.as_ref().filter(|s| s.kind == "prompt") {
            let target_prompt = sub.prompt.as_deref().unwrap_or(prompt.as_str());
            for op in m.operations.keys() {
                out.insert((target_prompt.to_owned(), op.clone()));
            }
        }
    }
    out
}

fn collect_setup_errors(prompt: &str, setup: &DoorSetup) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for code in &setup.declared_errors {
        if !code.starts_with("door-") {
            out.insert(code.clone());
        }
    }
    if let Some(m) = setup.modules.get(prompt) {
        for code in m.errors.keys() {
            if !code.starts_with("door-") {
                out.insert(code.clone());
            }
        }
    }
    out
}

fn build_door_route(
    owner: &str,
    unit: &RealCodeUnit,
    target: Option<&Value>,
    req_actions: &BTreeSet<String>,
    req_errors: &BTreeSet<String>,
    req_invokes: &BTreeSet<Target>,
    db_grants: &BTreeMap<String, DbGrants>,
    local_test_mode: bool,
) -> io::Result<DoorRoute> {
    let mut route = DoorRoute {
        door: owner.to_owned(),
        ..Default::default()
    };
    if let Some(t) = target {
        if let Some(actions) = t.get("actions") {
            let parsed: BTreeSet<String> = serde_json::from_value(actions.clone())?;
            route.actions.extend(parsed);
        }
        if let Some(errors) = t.get("errors") {
            let parsed: BTreeSet<String> = serde_json::from_value(errors.clone())?;
            route.errors.extend(parsed);
        }
        for pair in target_invokes(t) {
            route.invokes.insert(pair);
        }
    }
    route.actions.extend(req_actions.iter().cloned());
    route.errors.extend(req_errors.iter().cloned());
    route.invokes.extend(req_invokes.iter().cloned());
    if let Some(setup) = unit.setup.as_ref() {
        route.errors.extend(collect_setup_errors(owner, setup));
        route.invokes.extend(collect_setup_prompt_invokes(setup));
        let setup_dbs = collect_setup_db_resources(setup);
        if !setup_dbs.is_empty() && local_test_mode {
            route.actions.insert("sql.local_query".into());
        }
    }
    if local_test_mode && !db_grants.is_empty() {
        route.actions.insert("sql.local_query".into());
    }
    if !db_grants.is_empty() {
        route.db_grants = db_grants.clone();
    }
    Ok(route)
}

fn session_key(
    handoff: &RealCodeHandoff,
    clock: Option<&str>,
    local_test_mode: bool,
    databases: &BTreeMap<String, DbResourceReq>,
    statements: &BTreeMap<String, String>,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(handoff.commit.as_bytes());
    hasher.update(b"\0");
    hasher.update(handoff.worktree.as_bytes());
    hasher.update(b"\0");
    if let Ok(units_bytes) = serde_json::to_vec(&handoff.units) {
        hasher.update(&units_bytes);
    }
    hasher.update(b"\0");
    hasher.update(clock.unwrap_or("").as_bytes());
    hasher.update(b"\0");
    hasher.update([u8::from(local_test_mode)]);
    for (name, db) in databases {
        hasher.update(name.as_bytes());
        hasher.update(b"=");
        hasher.update(db.seed.as_bytes());
        hasher.update(b":");
        hasher.update(db.source_path.as_deref().unwrap_or("").as_bytes());
        hasher.update(b":");
        if let Some(g) = db.grants {
            hasher.update([u8::from(g.read), u8::from(g.write)]);
        }
        hasher.update(b"\0");
    }
    for (k, v) in statements {
        hasher.update(k.as_bytes());
        hasher.update(b"=");
        hasher.update(v.as_bytes());
        hasher.update(b"\0");
    }
    hex::encode(hasher.finalize())
}

fn open_door_session(
    key: String,
    handoff: &RealCodeHandoff,
    req: &ExecRequest,
    call: &ExecCallReq,
    worktree: &Path,
) -> io::Result<ActiveDoorSession> {
    let targets = load_worktree_targets(worktree);
    let mut databases = BTreeMap::<String, DatabaseResource>::new();
    let mut seeds = BTreeSet::<String>::new();
    let mut statements = req.statements.clone();
    let mut fixed_time = req.clock.clone();
    let mut has_setup_db = false;

    for (owner, unit) in &handoff.units {
        if unit.kind != "door" {
            continue;
        }
        if let Some(t) = targets.get(owner) {
            parse_target_databases(worktree, t, &mut databases)?;
            if let Some(seed) = t.get("seed").and_then(Value::as_str) {
                if !seed.trim().is_empty() {
                    seeds.insert(seed.to_owned());
                }
            }
            if let Some(stmts) = t.get("statements").and_then(Value::as_object) {
                for (k, v) in stmts {
                    if let Some(s) = v.as_str() {
                        statements.entry(k.clone()).or_insert_with(|| s.to_owned());
                    }
                }
            }
            if fixed_time.is_none() {
                fixed_time = t
                    .get("fixed_time")
                    .and_then(Value::as_str)
                    .map(String::from);
            }
        }
        if let Some(setup) = unit.setup.as_ref() {
            validate_door_setup(setup, fixed_time.as_deref())?;
            if fixed_time.is_none() {
                fixed_time = setup.fixed_time.clone();
            }
            let setup_dbs = collect_setup_db_resources(setup);
            if !setup_dbs.is_empty() {
                has_setup_db = true;
            }
            for res_name in setup_dbs {
                databases
                    .entry(res_name)
                    .or_insert_with(|| DatabaseResource {
                        seed: String::new(),
                        source_path: None,
                        grants: DbGrants {
                            read: true,
                            write: true,
                        },
                    });
            }
        }
    }

    for (name, db_req) in &req.databases {
        let source_path = match db_req.source_path.as_deref() {
            Some(s) if !s.trim().is_empty() => Some(resolve_db_source_path(worktree, s)?),
            _ => None,
        };
        let grants = db_req.grants.unwrap_or(DbGrants {
            read: true,
            write: true,
        });
        databases.insert(
            name.clone(),
            DatabaseResource {
                seed: db_req.seed.clone(),
                source_path,
                grants,
            },
        );
    }

    let local_test_mode = req
        .local_test_mode
        .unwrap_or(has_setup_db || !databases.is_empty());

    let db_grants: BTreeMap<String, DbGrants> = databases
        .iter()
        .map(|(k, v)| (k.clone(), v.grants))
        .collect();
    let req_actions: BTreeSet<String> = req.actions.iter().cloned().collect();
    let req_errors: BTreeSet<String> = req.errors.iter().cloned().collect();
    let req_invokes: BTreeSet<Target> = parse_invoke_list(&req.invokes).into_iter().collect();

    let mut config = DoorConfig {
        statements,
        databases,
        local_test_mode,
        fixed_time,
        record: true,
        ..DoorConfig::default()
    };

    let mut door_units: Vec<(&String, &RealCodeUnit)> = Vec::new();
    for (owner, unit) in &handoff.units {
        if unit.kind != "door" {
            continue;
        }
        let target = targets.get(owner);
        let route = build_door_route(
            owner,
            unit,
            target,
            &req_actions,
            &req_errors,
            &req_invokes,
            &db_grants,
            local_test_mode,
        )?;
        let mut ops: BTreeSet<String> = unit.operations.iter().cloned().collect();
        if owner == &call.prompt {
            ops.insert(call.op.clone());
        }
        for op in ops {
            config.routes.insert((owner.clone(), op), route.clone());
        }
        door_units.push((owner, unit));
    }

    let joined_seed = seeds.into_iter().collect::<Vec<_>>().join(";\n");
    let mut pool = DoorPool::new(config, &joined_seed)?;
    for (owner, unit) in door_units {
        let exec = Executor::from_handoff(worktree, unit)?;
        if let Some(setup) = unit.setup.clone() {
            pool.bind_with_setup(owner.clone(), exec, setup)?;
        } else {
            pool.bind(owner.clone(), exec)?;
        }
    }

    Ok(ActiveDoorSession {
        key,
        pool,
        worktree: worktree.to_path_buf(),
        targets,
        local_test_mode,
        default_actions: req_actions,
        default_errors: req_errors,
        default_invokes: req_invokes,
        default_db_grants: db_grants,
    })
}

fn classify_host_error_status(code: &str) -> &'static str {
    match code {
        "real-code-identity"
        | "real-code-unit-not-authorized"
        | "real-code-operation-not-authorized"
        | "door-hash-mismatch"
        | "permission"
        | "wrong-boundary"
        | "unsupported"
        | "indirect-start"
        | "door-resource-denied"
        | "door-sql-grant-denied"
        | "door-action-denied"
        | "door-statement-denied"
        | "door-invoke-denied"
        | "door-invalid-action"
        | "door-local-test-only"
        | "door-invalid-setup"
        | "door-cycle"
        | "door-depth-limit" => "refused",
        _ => "unknown",
    }
}

fn run_non_door_exec(
    worktree: &Path,
    unit: &RealCodeUnit,
    call: &ExecCallReq,
) -> io::Result<Value> {
    let exec = Executor::from_handoff(worktree, unit)?;
    match unit.kind.as_str() {
        "cli" => {
            let args: Vec<String> = serde_json::from_value(
                call.input.get("argv").cloned().unwrap_or_else(|| json!([])),
            )?;
            let stdin = match call.input.get("stdin") {
                None | Some(Value::Null) => "",
                Some(v) => v.as_str().ok_or_else(|| error("invalid-stdin"))?,
            };
            let out = exec.cli(&args, stdin.as_bytes())?;
            Ok(json!({
                "type": "done",
                "status": "returned",
                "result": {
                    "stdout": String::from_utf8_lossy(&out.stdout),
                    "stderr": String::from_utf8_lossy(&out.stderr),
                    "exit_code": out.status.code(),
                }
            }))
        }
        "mcp" => {
            let mut client = exec.mcp()?;
            let init = client.request(
                "initialize",
                json!({
                    "protocolVersion": "2024-11-05",
                    "capabilities": {},
                    "clientInfo": {"name": "pdd", "version": env!("CARGO_PKG_VERSION")}
                }),
            )?;
            if init.get("error").is_some() {
                return Err(error("initialize-failed"));
            }
            client.notify("notifications/initialized", json!({}))?;
            let reply = client.request(
                "tools/call",
                json!({"name": call.op, "arguments": call.input}),
            )?;
            if reply.get("error").is_some() || reply["result"]["isError"] == true {
                let code = reply
                    .pointer("/error/code")
                    .or_else(|| reply.pointer("/result/structuredContent/code"))
                    .and_then(|v| v.as_str().map(String::from).or_else(|| Some(v.to_string())))
                    .unwrap_or_else(|| "tool-error".into());
                let msg = reply
                    .pointer("/error/message")
                    .or_else(|| reply.pointer("/result/structuredContent/message"))
                    .and_then(Value::as_str)
                    .map(String::from);
                return Ok(json!({
                    "type": "done",
                    "status": "domain-error",
                    "error": {
                        "code": code,
                        "declared": true,
                        "message": msg,
                    }
                }));
            }
            let val = reply["result"]
                .get("structuredContent")
                .unwrap_or(&reply["result"]);
            Ok(json!({
                "type": "done",
                "status": "returned",
                "result": val
            }))
        }
        "http" => {
            let targets = load_worktree_targets(worktree);
            let ready = targets
                .get(&unit.prompt)
                .and_then(|t| t.get("ready"))
                .and_then(Value::as_str)
                .unwrap_or("/");
            let server = exec.http(loopback_port()?, ready)?;
            let (status, body) = server.request_raw(&format!("/{}", call.op), Some(&call.input))?;
            if status >= 400 {
                let code = body
                    .pointer("/error/code")
                    .or_else(|| body.get("code"))
                    .and_then(Value::as_str)
                    .map(String::from)
                    .unwrap_or_else(|| status.to_string());
                let msg = body
                    .pointer("/error/message")
                    .or_else(|| body.get("message"))
                    .and_then(Value::as_str)
                    .map(String::from);
                return Ok(json!({
                    "type": "done",
                    "status": "domain-error",
                    "error": {
                        "code": code,
                        "declared": true,
                        "message": msg,
                    }
                }));
            }
            Ok(json!({
                "type": "done",
                "status": "returned",
                "result": body
            }))
        }
        _ => Err(error("unsupported")),
    }
}

/// Internal NDJSON host bridge invoked by `runtime-jit/execute-real.mjs` (`executeReal`)
/// so `@promptdriven/runtime-client` runs local code exclusively through PDD's single shared Host
/// (supporting Door `setup` frames, `sql.local_query`, SQL transactions, and nested prompt invokes).
pub fn run_host_exec_real_cli() -> io::Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    let mut active_door: Option<ActiveDoorSession> = None;
    let mut invoke_seq: u64 = 0;

    while let Some(line) = read_bounded_line(&mut reader)? {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let req: ExecRequest = match serde_json::from_str(trimmed) {
            Ok(r) => r,
            Err(_) => {
                write_json_line(
                    &mut writer,
                    &json!({
                        "type": "done",
                        "status": "refused",
                        "error": {"code": "host-exec-invalid-frame", "reason": "Malformed host-exec request."}
                    }),
                )?;
                continue;
            }
        };
        if req.kind == "close" {
            if let Some(mut sess) = active_door.take() {
                sess.pool.shutdown();
            }
            break;
        }
        if req.kind != "exec"
            || req
                .v
                .as_deref()
                .is_some_and(|v| v != "pdd.host-exec-real.v1")
        {
            write_json_line(
                &mut writer,
                &json!({
                    "type": "done",
                    "status": "refused",
                    "error": {"code": "host-exec-invalid-frame", "reason": "Unsupported host-exec request."}
                }),
            )?;
            continue;
        }

        let Some(handoff) = req.handoff.as_ref() else {
            write_json_line(
                &mut writer,
                &json!({
                    "type": "done",
                    "status": "refused",
                    "error": {"code": "real-code-identity", "reason": "Missing RealCodeHandoff."}
                }),
            )?;
            continue;
        };
        if !handoff.is_valid(req.allow_unverified) {
            write_json_line(
                &mut writer,
                &json!({
                    "type": "done",
                    "status": "refused",
                    "error": {"code": "real-code-identity", "reason": "Invalid RealCodeHandoff."}
                }),
            )?;
            continue;
        }
        let Some(call_req) = req.call.as_ref() else {
            write_json_line(
                &mut writer,
                &json!({
                    "type": "done",
                    "status": "refused",
                    "error": {"code": "host-exec-invalid-frame", "reason": "Missing call payload."}
                }),
            )?;
            continue;
        };
        let Some(unit) = handoff.units.get(&call_req.prompt) else {
            write_json_line(
                &mut writer,
                &json!({
                    "type": "done",
                    "status": "refused",
                    "error": {
                        "code": "real-code-unit-not-authorized",
                        "reason": format!("Prompt {} is not authorized in RealCodeHandoff.", call_req.prompt)
                    }
                }),
            )?;
            continue;
        };
        if !unit.operations.is_empty() && !unit.operations.contains(&call_req.op) {
            write_json_line(
                &mut writer,
                &json!({
                    "type": "done",
                    "status": "refused",
                    "error": {
                        "code": "real-code-operation-not-authorized",
                        "reason": format!("Operation {}#{} is not authorized in RealCodeHandoff.", call_req.prompt, call_req.op)
                    }
                }),
            )?;
            continue;
        }

        let worktree = PathBuf::from(&handoff.worktree);
        if unit.kind != "door" {
            let reply = match run_non_door_exec(&worktree, unit, call_req) {
                Ok(val) => val,
                Err(err) => {
                    let code = err.to_string();
                    json!({
                        "type": "done",
                        "status": classify_host_error_status(&code),
                        "error": {"code": code, "reason": err.to_string()}
                    })
                }
            };
            write_json_line(&mut writer, &reply)?;
            continue;
        }

        let local_test_mode = req.local_test_mode.unwrap_or(true);
        let key = session_key(
            handoff,
            req.clock.as_deref(),
            local_test_mode,
            &req.databases,
            &req.statements,
        );
        let need_reopen = active_door
            .as_ref()
            .is_none_or(|sess| sess.key != key || sess.worktree != worktree);
        if need_reopen {
            if let Some(mut old) = active_door.take() {
                old.pool.shutdown();
            }
            match open_door_session(key, handoff, &req, call_req, &worktree) {
                Ok(sess) => active_door = Some(sess),
                Err(err) => {
                    let code = err.to_string();
                    write_json_line(
                        &mut writer,
                        &json!({
                            "type": "done",
                            "status": classify_host_error_status(&code),
                            "error": {"code": code, "reason": err.to_string()}
                        }),
                    )?;
                    continue;
                }
            }
        }

        let sess = active_door.as_mut().unwrap();
        let route_key = (call_req.prompt.clone(), call_req.op.clone());
        let route = match build_door_route(
            &call_req.prompt,
            unit,
            sess.targets.get(&call_req.prompt),
            &sess.default_actions,
            &sess.default_errors,
            &sess.default_invokes,
            &sess.default_db_grants,
            sess.local_test_mode,
        ) {
            Ok(r) => r,
            Err(err) => {
                let code = err.to_string();
                write_json_line(
                    &mut writer,
                    &json!({
                        "type": "done",
                        "status": classify_host_error_status(&code),
                        "error": {"code": code, "reason": err.to_string()}
                    }),
                )?;
                continue;
            }
        };
        sess.pool.ensure_route(route_key, route);

        if let Some(world) = req.world.as_ref().filter(|w| !w.is_null()) {
            let rev = sess.pool.revision();
            if let Err(err) = sess.pool.sync_hosted_state(Some(world), rev) {
                let code = err.to_string();
                write_json_line(
                    &mut writer,
                    &json!({
                        "type": "done",
                        "status": classify_host_error_status(&code),
                        "error": {"code": code, "reason": err.to_string()}
                    }),
                )?;
                continue;
            }
        }

        let call = Call {
            prompt: call_req.prompt.clone(),
            op: call_req.op.clone(),
            input: call_req.input.clone(),
        };
        let mut ext_handler = |nested: &Call| -> io::Result<Result<Value, DoorError>> {
            invoke_seq = invoke_seq.saturating_add(1);
            let id = invoke_seq;
            write_json_line(
                &mut writer,
                &json!({
                    "type": "invoke",
                    "id": id,
                    "prompt": nested.prompt,
                    "op": nested.op,
                    "input": nested.input,
                }),
            )?;
            let Some(reply_line) = read_bounded_line(&mut reader)? else {
                return Err(error("nested-invoke-eof"));
            };
            let parsed: Value = serde_json::from_str(reply_line.trim())
                .map_err(|_| error("nested-invoke-invalid-reply"))?;
            if parsed.get("type").and_then(Value::as_str) != Some("invoke_reply")
                || parsed.get("id").and_then(Value::as_u64) != Some(id)
            {
                return Err(error("nested-invoke-invalid-reply"));
            }
            let outcome = &parsed["outcome"];
            match outcome.get("status").and_then(Value::as_str) {
                Some("returned") => Ok(Ok(outcome.get("result").cloned().unwrap_or(Value::Null))),
                Some("domain-error") => {
                    let err_obj = &outcome["error"];
                    let code = err_obj
                        .get("code")
                        .and_then(Value::as_str)
                        .unwrap_or("domain-error")
                        .to_owned();
                    let message = err_obj
                        .get("message")
                        .or_else(|| err_obj.get("reason"))
                        .and_then(Value::as_str)
                        .map(String::from);
                    let details = err_obj.get("details").cloned();
                    Ok(Err(DoorError {
                        code,
                        declared: true,
                        message,
                        details,
                    }))
                }
                Some("refused" | "cancelled") => {
                    let code = outcome
                        .pointer("/error/code")
                        .and_then(Value::as_str)
                        .unwrap_or("door-invoke-denied");
                    Err(error(code))
                }
                _ => Err(error("nested-invoke-unresolved")),
            }
        };

        let step_res =
            sess.pool
                .run_step_with_external_invoke(call, req.comparison_only, &mut ext_handler);
        let reply = match step_res {
            Ok(step) => {
                if let Some(door_err) = step.error {
                    json!({
                        "type": "done",
                        "status": "domain-error",
                        "error": door_err,
                        "world": step.world,
                        "transaction": step.transaction,
                        "actions": step.actions,
                        "invoked": step.invoked,
                        "recording": step.recording,
                    })
                } else {
                    json!({
                        "type": "done",
                        "status": "returned",
                        "result": step.result.unwrap_or(Value::Null),
                        "world": step.world,
                        "transaction": step.transaction,
                        "actions": step.actions,
                        "invoked": step.invoked,
                        "recording": step.recording,
                    })
                }
            }
            Err(err) => {
                // Drop broken/uncertain pool so subsequent calls never reuse corrupted state.
                if let Some(mut old) = active_door.take() {
                    old.pool.shutdown();
                }
                let code = err.to_string();
                json!({
                    "type": "done",
                    "status": classify_host_error_status(&code),
                    "error": {"code": code, "reason": err.to_string()}
                })
            }
        };
        write_json_line(&mut writer, &reply)?;
    }

    if let Some(mut sess) = active_door.take() {
        sess.pool.shutdown();
    }
    Ok(())
}

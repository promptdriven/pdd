// Prompt: prompts/cli/code-space-jit.prompt.md

use super::{
    executor::{error, Executor, Wire},
    router::{advance_session_turn, Outcome, Transition},
};
use rusqlite::{
    types::{Value as Sql, ValueRef},
    Connection,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    io,
};

pub type Target = (String, String);
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Call {
    pub prompt: String,
    pub op: String,
    pub input: Value,
}
#[derive(Clone, Default)]
pub struct DoorRoute {
    pub door: String,
    pub invokes: BTreeSet<Target>,
    pub actions: BTreeSet<String>,
    pub errors: BTreeSet<String>,
}
#[derive(Default)]
pub struct DoorConfig {
    pub routes: BTreeMap<Target, DoorRoute>,
    /// Trusted host statements only. The wire can name a statement, never provide SQL.
    pub statements: BTreeMap<String, String>,
    pub compute: BTreeMap<String, fn(&Value) -> io::Result<Value>>,
}
#[derive(Debug, Default, Serialize)]
pub struct Check {
    pub result: Value,
    pub invoked: Vec<Target>,
    pub actions: Vec<String>,
    pub transaction: &'static str,
}
pub struct DoorPool {
    db: Connection,
    config: DoorConfig,
    doors: BTreeMap<String, Wire>,
    sequence: u64,
    revision: u64,
    uncertain: bool,
    state: State,
}
#[derive(Default, Clone)]
struct State {
    values: BTreeMap<String, Value>,
    collections: BTreeMap<String, BTreeMap<String, Value>>,
    next: u64,
}
impl DoorPool {
    pub fn new(config: DoorConfig, seed: &str) -> io::Result<Self> {
        let db = Connection::open_in_memory().map_err(io::Error::other)?;
        db.execute_batch(seed).map_err(io::Error::other)?;
        Ok(Self {
            db,
            config,
            doors: BTreeMap::new(),
            sequence: 0,
            revision: 0,
            uncertain: false,
            state: State::default(),
        })
    }
    pub fn bind(&mut self, name: String, executor: Executor) -> io::Result<()> {
        self.doors.insert(name, Wire::new(executor, "door")?);
        Ok(())
    }
    pub fn door_check(&mut self, call: Call) -> io::Result<Check> {
        self.run(call, true)
    }
    pub fn run(&mut self, call: Call, comparison_only: bool) -> io::Result<Check> {
        self.run_at(call, comparison_only, self.revision)
    }
    pub fn revision(&self) -> u64 {
        self.revision
    }
    pub fn run_at(
        &mut self,
        call: Call,
        comparison_only: bool,
        expected_world_revision: u64,
    ) -> io::Result<Check> {
        if self.uncertain {
            return Err(error("uncertain-effect"));
        }
        if self.revision != expected_world_revision || self.revision == u64::MAX {
            return Err(error("revision-mismatch"));
        }
        let tx = self.db.transaction().map_err(io::Error::other)?;
        let mut staged = self.state.clone();
        let mut turn = Turn {
            db: &tx,
            config: &self.config,
            doors: &mut self.doors,
            sequence: &mut self.sequence,
            state: &mut staged,
            stack: vec![],
            frames: 0,
            failed: None,
            report: Check::default(),
        };
        let reply = turn.invoke(call);
        let side_effect_started = turn.report.actions.iter().any(|a| {
            !matches!(
                a.as_str(),
                "key-value.get" | "clock.now" | "collection.list"
            )
        });
        let outcome = match &reply {
            Err(_) => Outcome::Unknown,
            Ok(Err(_)) => Outcome::DomainError,
            Ok(Ok(_)) if turn.failed.is_some() || comparison_only => Outcome::DomainError,
            Ok(Ok(_)) => Outcome::Returned,
        };
        // The staged SQLite transaction and port state remain private until the
        // revision guard accepts the reply. A lost effect poisons this session.
        let advance = advance_session_turn(Transition {
            world: Value::Null,
            world_revision: self.revision,
            expected_world_revision,
            outcome,
            side_effect_started,
            next_world: None,
        });
        if advance.error_code == Some("uncertain-effect") {
            self.uncertain = true;
            return Err(error("uncertain-effect"));
        }
        let result = reply?.map_err(|code| error(&code))?;
        if let Some(code) = turn.failed {
            return Err(error(&code));
        }
        if let Some(code) = advance.error_code {
            return Err(error(code));
        }
        let mut report = turn.report;
        report.result = result;
        if comparison_only {
            tx.rollback().map_err(io::Error::other)?;
            report.transaction = "rollback"
        } else {
            tx.commit().map_err(io::Error::other)?;
            self.state = staged;
            self.revision = advance.world_revision;
            report.transaction = "retain"
        }
        Ok(report)
    }
}

type Reply = Result<Value, String>;
struct Turn<'a> {
    failed: Option<String>,
    db: &'a Connection,
    config: &'a DoorConfig,
    doors: &'a mut BTreeMap<String, Wire>,
    sequence: &'a mut u64,
    state: &'a mut State,
    stack: Vec<Target>,
    frames: usize,
    report: Check,
}
impl Turn<'_> {
    fn invoke(&mut self, call: Call) -> io::Result<Reply> {
        let target = (call.prompt.clone(), call.op.clone());
        if self.stack.contains(&target) {
            return Err(error("door-cycle"));
        }
        if self.stack.len() > 8 {
            return Err(error("door-depth-limit"));
        }
        let route = self
            .config
            .routes
            .get(&target)
            .ok_or_else(|| error("door-invoke-denied"))?
            .clone();
        // An active channel cannot consume another call until its final reply.
        let mut wire = self
            .doors
            .remove(&route.door)
            .ok_or_else(|| error("door-transport-busy"))?;
        self.stack.push(target);
        let result = self.exchange(&mut wire, &route, call);
        self.stack.pop();
        // Never reuse a channel left waiting for an intermediate response.
        if result.is_ok() {
            self.doors.insert(route.door, wire);
        }
        result
    }
    fn exchange(&mut self, wire: &mut Wire, route: &DoorRoute, call: Call) -> io::Result<Reply> {
        *self.sequence += 1;
        let id = *self.sequence;
        if id > 9_007_199_254_740_991 {
            return Err(error("door-id-limit"));
        }
        wire.send(json!({"v":"pdd.door.v2","id":id,"call":call}))?;
        loop {
            self.frames += 1;
            if self.frames > 256 {
                return Err(error("door-frame-limit"));
            }
            let frame = wire.read()?;
            if frame["id"].as_u64() != Some(id) || frame.as_object().is_none_or(|m| m.len() != 2) {
                return Err(error("door-invalid-frame"));
            }
            if let Some(result) = frame.get("result") {
                return Ok(Ok(result.clone()));
            }
            if let Some(failure) = frame.get("error") {
                let code = failure["code"]
                    .as_str()
                    .filter(|s| !s.is_empty() && s.len() <= 128)
                    .ok_or_else(|| error("door-invalid-frame"))?;
                return Ok(Err(if route.errors.contains(code) {
                    code
                } else {
                    "door-application-error"
                }
                .to_owned()));
            }
            if let Some(invoke) = frame.get("invoke") {
                let nested: Call = serde_json::from_value(invoke.clone())
                    .map_err(|_| error("door-invalid-frame"))?;
                let target = (nested.prompt.clone(), nested.op.clone());
                if self.stack.contains(&target) {
                    return Err(error("door-cycle"));
                }
                if !route.invokes.contains(&target) {
                    return Err(error("door-invoke-denied"));
                }
                self.report.invoked.push(target);
                match self.invoke(nested)? {
                    Ok(result) => wire.send(json!({"id":id,"invoke_result":result}))?,
                    Err(code) => {
                        self.failed = Some(code.clone());
                        wire.send(json!({"id":id,"error":{"code":code}}))?;
                    }
                }
            } else if let Some(action) = frame.get("port") {
                let result = self.port(route, action)?;
                wire.send(json!({"id":id,"reply":result}))?;
            } else {
                return Err(error("door-invalid-frame"));
            }
        }
    }

    fn port(&mut self, route: &DoorRoute, action: &Value) -> io::Result<Value> {
        let op = action["op"].as_str().ok_or_else(invalid)?;
        let args = &action["args"];
        let fields: &[&str] = match op {
            "key-value.get" | "key-value.delete" => &["key"],
            "key-value.set" => &["key", "value"],
            "collection.list" => &["collection"],
            "collection.put" => &["collection", "key", "value"],
            "collection.delete" => &["collection", "key"],
            "collection.append" => &["collection", "value"],
            "clock.now" => &[],
            "compute" => &["name", "input"],
            "sql.execute" => &["statement", "params"],
            _ => return Err(invalid()),
        };
        if action.as_object().is_none_or(|m| m.len() != 2)
            || args.as_object().is_none_or(|m| m.len() != fields.len())
            || fields.iter().any(|k| args.get(k).is_none())
        {
            return Err(invalid());
        }
        let text = |key: &str| {
            args[key]
                .as_str()
                .filter(|s| !s.is_empty() && s.len() <= 256 && !s.contains('\0'))
                .ok_or_else(invalid)
        };
        let key = if fields.contains(&"key") {
            text("key")?
        } else {
            ""
        };
        let collection = if fields.contains(&"collection") {
            text("collection")?
        } else {
            ""
        };
        if !route.actions.contains(op) {
            return Err(error("door-action-denied"));
        }
        let value = &args["value"];
        let state = &mut self.state;
        let result = match op {
            "key-value.get" => state.values.get(key).cloned().unwrap_or_default(),
            "key-value.set" => {
                state.values.insert(key.into(), value.clone());
                Value::Null
            }
            "key-value.delete" => json!(state.values.remove(key).is_some()),
            "collection.list" => json!(state
                .collections
                .get(collection)
                .into_iter()
                .flat_map(|c| c.values())
                .collect::<Vec<_>>()),
            "collection.put" => {
                state
                    .collections
                    .entry(collection.into())
                    .or_default()
                    .insert(key.into(), value.clone());
                Value::Null
            }
            "collection.delete" => json!(state
                .collections
                .entry(collection.into())
                .or_default()
                .remove(key)
                .is_some()),
            "collection.append" => {
                let items = state.collections.entry(collection.into()).or_default();
                loop {
                    state.next += 1;
                    let id = format!("{:020}", state.next);
                    if !items.contains_key(&id) {
                        items.insert(id.clone(), value.clone());
                        break json!(id);
                    }
                }
            }
            "clock.now" => json!(chrono::Utc::now().to_rfc3339()),
            "compute" => {
                self.config
                    .compute
                    .get(identifier(text("name")?)?)
                    .ok_or_else(|| error("door-action-denied"))?(&args["input"])?
            }
            "sql.execute" => {
                let name = identifier(text("statement")?)?;
                let params = &args["params"];
                if !params.is_array() && !params.is_object() {
                    return Err(invalid());
                }
                let sql = self
                    .config
                    .statements
                    .get(name)
                    .ok_or_else(|| error("door-statement-denied"))?;
                execute(self.db, sql, params)?
            }
            _ => return Err(invalid()),
        };
        self.report.actions.push(op.into());
        Ok(result)
    }
}
fn invalid() -> io::Error {
    error("door-invalid-action")
}
fn identifier(s: &str) -> io::Result<&str> {
    if s.len() > 128
        || matches!(s, "constructor" | "prototype" | "__proto__")
        || !s.starts_with(|c: char| c.is_ascii_alphanumeric())
        || !s
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
    {
        return Err(invalid());
    }
    Ok(s)
}
fn execute(db: &Connection, sql: &str, params: &Value) -> io::Result<Value> {
    let fail = |_: rusqlite::Error| error("door-db-operation-failed");
    let mut stmt = db.prepare(sql).map_err(fail)?;
    let count = stmt.parameter_count();
    if count
        != params
            .as_array()
            .map_or_else(|| params.as_object().unwrap().len(), Vec::len)
    {
        return Err(invalid());
    }
    for i in 1..=count {
        let param = if params.is_array() {
            &params[i - 1]
        } else {
            let name = stmt.parameter_name(i).ok_or_else(invalid)?;
            params
                .get(name)
                .or_else(|| params.get(&name[1..]))
                .ok_or_else(invalid)?
        };
        let value = match param {
            Value::Null => Sql::Null,
            Value::Bool(b) => Sql::Integer((*b).into()),
            Value::String(s) => Sql::Text(s.clone()),
            Value::Number(n) if n.is_i64() => Sql::Integer(n.as_i64().unwrap()),
            Value::Number(n) if n.is_f64() => Sql::Real(n.as_f64().unwrap()),
            _ => return Err(invalid()),
        };
        stmt.raw_bind_parameter(i, value).map_err(fail)?;
    }
    if stmt.column_count() == 0 {
        return Ok(json!({"affectedRows":stmt.raw_execute().map_err(fail)?}));
    }
    let names: Vec<_> = stmt.column_names().into_iter().map(String::from).collect();
    let mut rows = stmt.raw_query();
    let mut result = vec![];
    while let Some(row) = rows.next().map_err(fail)? {
        let mut item = json!({});
        for (i, name) in names.iter().enumerate() {
            item[name] = match row.get_ref(i).map_err(fail)? {
                ValueRef::Null => Value::Null,
                ValueRef::Integer(n) => json!(n),
                ValueRef::Real(n) => json!(n),
                ValueRef::Text(s) => json!(std::str::from_utf8(s).map_err(|_| invalid())?),
                ValueRef::Blob(b) => json!(b),
            }
        }
        result.push(item)
    }
    Ok(Value::Array(result))
}

// Prompt: prompts/cli/code-space-jit.prompt.md

use super::{
    door_sql::{
        execute_sql, identifier, invalid_action, parse_fixed_time, DatabaseResource, DbGrants,
        DbPool, SqlExecOptions, TableSnapshots,
    },
    executor::{error, Executor, Wire},
    router::{advance_session_turn, Outcome, Transition},
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    io,
    time::Duration,
};

pub type Target = (String, String);

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Call {
    pub prompt: String,
    pub op: String,
    pub input: Value,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Substitution {
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prompt: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource: Option<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DoorSetup {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub export: Option<String>,
    #[serde(default)]
    pub params: Vec<String>,
    #[serde(default)]
    pub imports: BTreeMap<String, String>,
    #[serde(default)]
    pub substitutions: BTreeMap<String, Substitution>,
    #[serde(default)]
    pub file_hashes: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_time: Option<String>,
    #[serde(default)]
    pub record: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DoorError {
    pub code: String,
    pub declared: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub details: Option<Value>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RecordedCall {
    pub prompt: String,
    pub op: String,
    pub input: Value,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<DoorError>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RecordedDbCall {
    pub resource: String,
    pub action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub statement: Option<String>,
    pub sql: String,
    pub params: Value,
    pub rows: Vec<Value>,
    pub row_count: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub affected_rows: Option<usize>,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct ExecutionRecording {
    pub calls: Vec<RecordedCall>,
    pub db_calls: Vec<RecordedDbCall>,
    pub before_tables: TableSnapshots,
    pub after_tables: TableSnapshots,
}

#[derive(Clone, Default)]
pub struct DoorRoute {
    pub door: String,
    pub invokes: BTreeSet<Target>,
    pub actions: BTreeSet<String>,
    pub errors: BTreeSet<String>,
    /// Per-resource SQL read/write grants for this route. When empty, only the `"default"`
    /// database is accessible under its own resource grants (for single-DB compatibility).
    pub db_grants: BTreeMap<String, DbGrants>,
}

#[derive(Default)]
pub struct DoorConfig {
    pub routes: BTreeMap<Target, DoorRoute>,
    /// Trusted host statements only. The wire can name a statement, never provide SQL.
    pub statements: BTreeMap<String, String>,
    pub compute: BTreeMap<String, fn(&Value) -> io::Result<Value>>,
    /// Per-door startup setup metadata sent once before the first call.
    pub setups: BTreeMap<String, DoorSetup>,
    /// Named isolated test databases mounted for this Host session.
    pub databases: BTreeMap<String, DatabaseResource>,
    /// Local-test mode flag required to enable `sql.local_query`.
    pub local_test_mode: bool,
    /// Optional RFC 3339 UTC fixed timestamp applied to setup, `clock.now`, and SQLite clocks.
    pub fixed_time: Option<String>,
    /// Opt-in detailed capture recording (nested calls, DB calls, before/after tables).
    pub record: bool,
    /// Optional per-frame read timeout override (defaults to 5 seconds).
    pub timeout: Option<Duration>,
}

#[derive(Debug, Default, Serialize)]
pub struct Check {
    pub result: Value,
    pub invoked: Vec<Target>,
    pub actions: Vec<String>,
    pub transaction: &'static str,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub recording: Option<ExecutionRecording>,
}

#[derive(Debug, Serialize)]
pub struct CaseReport {
    pub steps: Vec<Check>,
    pub transaction: &'static str,
}

/// Rich outcome of a single Door step execution, including declared domain errors,
/// post-turn world state (committed or rolled-back), and observed port/nested calls.
#[derive(Debug, Serialize)]
pub struct DoorStepResult {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<DoorError>,
    pub invoked: Vec<Target>,
    pub actions: Vec<String>,
    pub transaction: &'static str,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub recording: Option<ExecutionRecording>,
    pub world: Value,
    pub calls: Value,
}

pub struct DoorPool {
    dbs: DbPool,
    config: DoorConfig,
    setups: BTreeMap<String, DoorSetup>,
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
        let fixed_dt = match config.fixed_time.as_deref() {
            Some(raw) => Some(parse_fixed_time(raw)?),
            None => None,
        };
        for setup in config.setups.values() {
            validate_setup(setup, config.fixed_time.as_deref())?;
        }
        let dbs = DbPool::open(
            &config.databases,
            seed,
            fixed_dt,
            config.fixed_time.as_deref(),
        )?;
        Ok(Self {
            dbs,
            config,
            setups: BTreeMap::new(),
            doors: BTreeMap::new(),
            sequence: 0,
            revision: 0,
            uncertain: false,
            state: State::default(),
        })
    }

    pub fn bind(&mut self, name: String, executor: Executor) -> io::Result<()> {
        let timeout = self.config.timeout.unwrap_or(Duration::from_secs(5));
        self.doors
            .insert(name, Wire::with_timeout(executor, "door", timeout)?);
        Ok(())
    }

    pub fn bind_with_setup(
        &mut self,
        name: String,
        executor: Executor,
        setup: DoorSetup,
    ) -> io::Result<()> {
        validate_setup(&setup, self.config.fixed_time.as_deref())?;
        self.setups.insert(name.clone(), setup);
        self.bind(name, executor)
    }

    pub fn door_pid(&self, name: &str) -> Option<u32> {
        self.doors.get(name).map(Wire::pid)
    }

    pub fn shutdown(&mut self) {
        self.doors.clear();
    }

    pub fn door_check(&mut self, call: Call) -> io::Result<Check> {
        self.run(call, true)
    }

    pub fn run(&mut self, call: Call, comparison_only: bool) -> io::Result<Check> {
        self.run_at(call, comparison_only, self.revision)
    }

    pub fn run_step(&mut self, call: Call, comparison_only: bool) -> io::Result<DoorStepResult> {
        self.run_step_at(call, comparison_only, self.revision)
    }

    fn world_snapshot(&self, tables: &TableSnapshots) -> Value {
        let mut root = serde_json::Map::new();
        let default_tables = tables.get("default").cloned().unwrap_or_default();
        for (table, rows) in &default_tables {
            root.insert(table.clone(), Value::Array(rows.clone()));
        }
        let mut collections = serde_json::Map::new();
        for (name, entries) in &self.state.collections {
            let items: Vec<Value> = entries.values().cloned().collect();
            collections.insert(name.clone(), Value::Array(items.clone()));
            root.entry(name.clone()).or_insert(Value::Array(items));
        }
        for (k, v) in &self.state.values {
            root.entry(k.clone()).or_insert_with(|| v.clone());
        }
        root.insert(
            "values".into(),
            serde_json::to_value(&self.state.values).unwrap_or_else(|_| json!({})),
        );
        root.insert("collections".into(), Value::Object(collections));
        root.insert(
            "tables".into(),
            serde_json::to_value(&default_tables).unwrap_or_else(|_| json!({})),
        );
        root.insert(
            "databases".into(),
            serde_json::to_value(tables).unwrap_or_else(|_| json!({})),
        );
        Value::Object(root)
    }

    pub fn run_step_at(
        &mut self,
        call: Call,
        comparison_only: bool,
        expected_world_revision: u64,
    ) -> io::Result<DoorStepResult> {
        if self.uncertain {
            return Err(error("uncertain-effect"));
        }
        if self.revision != expected_world_revision || self.revision == u64::MAX {
            return Err(error("revision-mismatch"));
        }
        let owner = call.prompt.clone();
        let route_actions = self
            .config
            .routes
            .get(&(call.prompt.clone(), call.op.clone()))
            .map(|r| r.actions.clone())
            .unwrap_or_default();
        let before_tables = if self.config.record {
            Some(self.dbs.snapshot_tables()?)
        } else {
            None
        };
        self.dbs.savepoint_begin("pdd_turn")?;
        let mut staged = self.state.clone();
        let recording = before_tables.map(|bt| ExecutionRecording {
            before_tables: bt,
            ..Default::default()
        });
        let outcome = {
            let mut turn = Turn {
                dbs: &self.dbs,
                config: &self.config,
                setups: &self.setups,
                doors: &mut self.doors,
                sequence: &mut self.sequence,
                state: &mut staged,
                stack: vec![],
                frames: 0,
                failed: None,
                report: Check::default(),
                recording,
                nested_counter: 0,
            };
            let result = turn.invoke(call);
            (result, turn.failed, turn.report, turn.recording)
        };

        let (result, failed, report, mut recording) = outcome;
        let side_effect_started = report.actions.iter().any(|a| {
            !matches!(
                a.as_str(),
                "key-value.get" | "clock.now" | "collection.list"
            )
        });
        let turn_outcome = match &result {
            Err(_) => Outcome::Unknown,
            Ok(Err(_)) => Outcome::DomainError,
            Ok(Ok(_)) if failed.is_some() || comparison_only => Outcome::DomainError,
            Ok(Ok(_)) => Outcome::Returned,
        };
        let advance = advance_session_turn(Transition {
            world: Value::Null,
            world_revision: self.revision,
            expected_world_revision,
            outcome: turn_outcome,
            side_effect_started,
            next_world: None,
        });
        if advance.error_code == Some("uncertain-effect") {
            let _ = self.dbs.savepoint_rollback("pdd_turn");
            self.uncertain = true;
            if let Err(err) = result {
                if err.to_string() == "door-timeout" {
                    return Err(err);
                }
            }
            return Err(error("uncertain-effect"));
        }
        match result {
            Ok(Ok(val)) => {
                if let Some(code) = failed {
                    self.rollback_savepoint("pdd_turn");
                    return Err(error(&code));
                }
                if let Some(code) = advance.error_code {
                    self.rollback_savepoint("pdd_turn");
                    return Err(error(code));
                }
                let after_tables = match self.dbs.snapshot_tables() {
                    Ok(tables) => tables,
                    Err(err) => {
                        self.rollback_savepoint("pdd_turn");
                        return Err(err);
                    }
                };
                if let Some(rec) = recording.as_mut() {
                    rec.after_tables = after_tables.clone();
                }
                let transaction = if comparison_only {
                    if let Err(err) = self.dbs.savepoint_rollback("pdd_turn") {
                        self.uncertain = true;
                        return Err(err);
                    }
                    "rollback"
                } else {
                    if let Err(err) = self.dbs.savepoint_release("pdd_turn") {
                        self.uncertain = true;
                        return Err(err);
                    }
                    self.state = staged;
                    self.revision = advance.world_revision;
                    "retain"
                };
                let effective_tables = if comparison_only {
                    self.dbs.snapshot_tables()?
                } else {
                    after_tables
                };
                let world = self.world_snapshot(&effective_tables);
                let calls = build_door_calls(&owner, &route_actions, &report, recording.as_ref());
                Ok(DoorStepResult {
                    result: Some(val),
                    error: None,
                    invoked: report.invoked,
                    actions: report.actions,
                    transaction,
                    recording,
                    world,
                    calls,
                })
            }
            Ok(Err(door_err)) => {
                if let Err(err) = self.dbs.savepoint_rollback("pdd_turn") {
                    self.uncertain = true;
                    return Err(err);
                }
                if !door_err.declared {
                    return Err(error(&door_err.code));
                }
                if let Some(code) = failed {
                    return Err(error(&code));
                }
                if let Some(code) = advance.error_code {
                    return Err(error(code));
                }
                let after_tables = self.dbs.snapshot_tables()?;
                if let Some(rec) = recording.as_mut() {
                    rec.after_tables = after_tables.clone();
                }
                let world = self.world_snapshot(&after_tables);
                let calls = build_door_calls(&owner, &route_actions, &report, recording.as_ref());
                Ok(DoorStepResult {
                    result: None,
                    error: Some(door_err),
                    invoked: report.invoked,
                    actions: report.actions,
                    transaction: "rollback",
                    recording,
                    world,
                    calls,
                })
            }
            Err(err) => {
                self.rollback_savepoint("pdd_turn");
                Err(err)
            }
        }
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    fn rollback_savepoint(&mut self, name: &str) {
        if self.dbs.savepoint_rollback(name).is_err() {
            self.uncertain = true;
        }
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
        let before_tables = if self.config.record {
            Some(self.dbs.snapshot_tables()?)
        } else {
            None
        };
        self.dbs.savepoint_begin("pdd_turn")?;
        let mut staged = self.state.clone();
        let recording = before_tables.map(|bt| ExecutionRecording {
            before_tables: bt,
            ..Default::default()
        });
        let outcome = {
            let mut turn = Turn {
                dbs: &self.dbs,
                config: &self.config,
                setups: &self.setups,
                doors: &mut self.doors,
                sequence: &mut self.sequence,
                state: &mut staged,
                stack: vec![],
                frames: 0,
                failed: None,
                report: Check::default(),
                recording,
                nested_counter: 0,
            };
            let result = turn.invoke(call);
            (result, turn.failed, turn.report, turn.recording)
        };

        let (result, failed, mut report, mut recording) = outcome;
        let side_effect_started = report.actions.iter().any(|a| {
            !matches!(
                a.as_str(),
                "key-value.get" | "clock.now" | "collection.list"
            )
        });
        let turn_outcome = match &result {
            Err(_) => Outcome::Unknown,
            Ok(Err(_)) => Outcome::DomainError,
            Ok(Ok(_)) if failed.is_some() || comparison_only => Outcome::DomainError,
            Ok(Ok(_)) => Outcome::Returned,
        };
        // The staged SQLite savepoint and port state remain private until the
        // revision guard accepts the reply. A lost effect poisons this session.
        let advance = advance_session_turn(Transition {
            world: Value::Null,
            world_revision: self.revision,
            expected_world_revision,
            outcome: turn_outcome,
            side_effect_started,
            next_world: None,
        });
        if advance.error_code == Some("uncertain-effect") {
            let _ = self.dbs.savepoint_rollback("pdd_turn");
            self.uncertain = true;
            if let Err(err) = result {
                if err.to_string() == "door-timeout" {
                    return Err(err);
                }
            }
            return Err(error("uncertain-effect"));
        }
        let value = match result {
            Ok(Ok(val)) => val,
            Ok(Err(door_err)) => {
                self.rollback_savepoint("pdd_turn");
                return Err(error(&door_err.code));
            }
            Err(err) => {
                self.rollback_savepoint("pdd_turn");
                return Err(err);
            }
        };
        if let Some(code) = failed {
            self.rollback_savepoint("pdd_turn");
            return Err(error(&code));
        }
        if let Some(code) = advance.error_code {
            self.rollback_savepoint("pdd_turn");
            return Err(error(code));
        }

        if let Some(rec) = recording.as_mut() {
            rec.after_tables = match self.dbs.snapshot_tables() {
                Ok(tables) => tables,
                Err(err) => {
                    self.rollback_savepoint("pdd_turn");
                    return Err(err);
                }
            };
        }
        report.result = value;
        report.recording = recording;

        if comparison_only {
            if let Err(err) = self.dbs.savepoint_rollback("pdd_turn") {
                self.uncertain = true;
                return Err(err);
            }
            report.transaction = "rollback";
        } else {
            if let Err(err) = self.dbs.savepoint_release("pdd_turn") {
                self.uncertain = true;
                return Err(err);
            }
            self.state = staged;
            self.revision = advance.world_revision;
            report.transaction = "retain";
        }
        Ok(report)
    }

    /// Run sequential steps of a case against the same persistent door processes.
    /// Sends `setup` once per door process, preserves in-memory module state and
    /// intermediate database/state mutations across steps, and tears down all
    /// door child processes cleanly before returning.
    pub fn run_case(&mut self, steps: Vec<Call>, comparison_only: bool) -> io::Result<CaseReport> {
        let initial_state = self.state.clone();
        let initial_revision = self.revision;
        self.dbs.savepoint_begin("pdd_case")?;
        let mut reports = Vec::with_capacity(steps.len());
        for step in steps {
            match self.run(step, false) {
                Ok(check) => reports.push(check),
                Err(err) => {
                    self.rollback_savepoint("pdd_case");
                    self.state = initial_state;
                    self.revision = initial_revision;
                    self.shutdown();
                    return Err(err);
                }
            }
        }
        let transaction = if comparison_only {
            if let Err(err) = self.dbs.savepoint_rollback("pdd_case") {
                self.uncertain = true;
                self.state = initial_state;
                self.revision = initial_revision;
                self.shutdown();
                return Err(err);
            }
            self.state = initial_state;
            self.revision = initial_revision;
            "rollback"
        } else {
            if let Err(err) = self.dbs.savepoint_release("pdd_case") {
                self.uncertain = true;
                self.shutdown();
                return Err(err);
            }
            "retain"
        };
        self.shutdown();
        Ok(CaseReport {
            steps: reports,
            transaction,
        })
    }
}

type Reply = Result<Value, DoorError>;

struct Turn<'a> {
    failed: Option<String>,
    dbs: &'a DbPool,
    config: &'a DoorConfig,
    setups: &'a BTreeMap<String, DoorSetup>,
    doors: &'a mut BTreeMap<String, Wire>,
    sequence: &'a mut u64,
    state: &'a mut State,
    stack: Vec<Target>,
    frames: usize,
    report: Check,
    recording: Option<ExecutionRecording>,
    nested_counter: u64,
}

impl Turn<'_> {
    fn ensure_setup(&self, door_name: &str, wire: &mut Wire) -> io::Result<()> {
        if wire.is_setup_done() {
            return Ok(());
        }
        let mut setup = self
            .setups
            .get(door_name)
            .or_else(|| self.config.setups.get(door_name))
            .cloned()
            .unwrap_or_default();
        if setup.fixed_time.is_none() {
            setup.fixed_time = self.config.fixed_time.clone();
        }
        if !setup.record {
            setup.record = self.config.record;
        }
        validate_setup(&setup, self.config.fixed_time.as_deref())?;
        wire.send(json!({"v": "pdd.door.v2", "setup": setup}))?;
        let ack = wire.read()?;
        validate_setup_ack(&ack)?;
        wire.mark_setup_done();
        Ok(())
    }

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
        let result = self
            .ensure_setup(&route.door, &mut wire)
            .and_then(|()| self.exchange(&mut wire, &route, call));
        self.stack.pop();
        // Never reuse a channel left waiting for an intermediate response or broken on setup/timeout.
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
        wire.send(json!({"v": "pdd.door.v2", "id": id, "call": call}))?;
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
                let door_err = parse_door_error(failure, route)?;
                return Ok(Err(door_err));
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
                self.nested_counter += 1;
                let sp = format!("pdd_nested_{}", self.nested_counter);
                let saved_state = self.state.clone();
                self.dbs.savepoint_begin(&sp)?;
                let nested_input = nested.input.clone();
                let nested_prompt = nested.prompt.clone();
                let nested_op = nested.op.clone();
                match self.invoke(nested) {
                    Ok(Ok(result)) => {
                        self.dbs.savepoint_release(&sp)?;
                        if let Some(rec) = self.recording.as_mut() {
                            rec.calls.push(RecordedCall {
                                prompt: nested_prompt,
                                op: nested_op,
                                input: nested_input,
                                output: Some(result.clone()),
                                error: None,
                            });
                        }
                        wire.send(json!({"id": id, "invoke_result": result}))?;
                    }
                    Ok(Err(door_err)) => {
                        self.dbs.savepoint_rollback(&sp)?;
                        *self.state = saved_state;
                        if let Some(rec) = self.recording.as_mut() {
                            rec.calls.push(RecordedCall {
                                prompt: nested_prompt,
                                op: nested_op,
                                input: nested_input,
                                output: None,
                                error: Some(door_err.clone()),
                            });
                        }
                        if door_err.declared {
                            wire.send(json!({"id": id, "error": door_err}))?;
                        } else {
                            self.failed = Some(door_err.code.clone());
                            wire.send(json!({
                                "id": id,
                                "error": {"code": door_err.code, "declared": false}
                            }))?;
                        }
                    }
                    Err(err) => {
                        self.dbs.savepoint_rollback(&sp)?;
                        *self.state = saved_state;
                        return Err(err);
                    }
                }
            } else if let Some(action) = frame.get("port") {
                let result = self.port(route, action)?;
                wire.send(json!({"id": id, "reply": result}))?;
            } else {
                return Err(error("door-invalid-frame"));
            }
        }
    }

    fn resolve_db(
        &self,
        route: &DoorRoute,
        resource: &str,
    ) -> io::Result<(&rusqlite::Connection, DbGrants)> {
        let mounted = self
            .dbs
            .dbs
            .get(resource)
            .ok_or_else(|| error("door-resource-denied"))?;
        let grants = if let Some(route_grant) = route.db_grants.get(resource) {
            DbGrants {
                read: route_grant.read && mounted.grants.read,
                write: route_grant.write && mounted.grants.write,
            }
        } else if route.db_grants.is_empty() && resource == "default" {
            mounted.grants
        } else {
            return Err(error("door-resource-denied"));
        };
        Ok((&mounted.conn, grants))
    }

    fn port(&mut self, route: &DoorRoute, action: &Value) -> io::Result<Value> {
        let op = action["op"].as_str().ok_or_else(invalid_action)?;
        let args = &action["args"];
        let args_obj = args.as_object().ok_or_else(invalid_action)?;
        if action.as_object().is_none_or(|m| m.len() != 2) {
            return Err(invalid_action());
        }

        let valid_shape = match op {
            "key-value.get" | "key-value.delete" => exact_keys(args_obj, &["key"]),
            "key-value.set" => exact_keys(args_obj, &["key", "value"]),
            "collection.list" => exact_keys(args_obj, &["collection"]),
            "collection.put" => exact_keys(args_obj, &["collection", "key", "value"]),
            "collection.delete" => exact_keys(args_obj, &["collection", "key"]),
            "collection.append" => exact_keys(args_obj, &["collection", "value"]),
            "clock.now" => args_obj.is_empty(),
            "compute" => exact_keys(args_obj, &["name", "input"]),
            "sql.execute" => {
                exact_keys(args_obj, &["statement", "params"])
                    || exact_keys(args_obj, &["resource", "statement", "params"])
            }
            "sql.local_query" => exact_keys(args_obj, &["resource", "sql", "params"]),
            _ => false,
        };
        if !valid_shape {
            return Err(invalid_action());
        }

        let text = |key: &str| {
            args[key]
                .as_str()
                .filter(|s| !s.is_empty() && s.len() <= 256 && !s.contains('\0'))
                .ok_or_else(invalid_action)
        };

        if op == "sql.local_query" && !self.config.local_test_mode {
            return Err(error("door-local-test-only"));
        }
        if !route.actions.contains(op) {
            return Err(error("door-action-denied"));
        }

        let key = if args_obj.contains_key("key") {
            text("key")?
        } else {
            ""
        };
        let collection = if args_obj.contains_key("collection") {
            text("collection")?
        } else {
            ""
        };
        let value = &args["value"];
        let result = match op {
            "key-value.get" => self.state.values.get(key).cloned().unwrap_or_default(),
            "key-value.set" => {
                self.state.values.insert(key.into(), value.clone());
                Value::Null
            }
            "key-value.delete" => json!(self.state.values.remove(key).is_some()),
            "collection.list" => json!(self
                .state
                .collections
                .get(collection)
                .into_iter()
                .flat_map(|c| c.values())
                .collect::<Vec<_>>()),
            "collection.put" => {
                self.state
                    .collections
                    .entry(collection.into())
                    .or_default()
                    .insert(key.into(), value.clone());
                Value::Null
            }
            "collection.delete" => json!(self
                .state
                .collections
                .entry(collection.into())
                .or_default()
                .remove(key)
                .is_some()),
            "collection.append" => {
                let items = self.state.collections.entry(collection.into()).or_default();
                loop {
                    self.state.next += 1;
                    let id = format!("{:020}", self.state.next);
                    if !items.contains_key(&id) {
                        items.insert(id.clone(), value.clone());
                        break json!(id);
                    }
                }
            }
            "clock.now" => match &self.config.fixed_time {
                Some(ts) => json!(ts),
                None => json!(chrono::Utc::now().to_rfc3339()),
            },
            "compute" => {
                let compute_name = identifier(text("name")?)?;
                self.config
                    .compute
                    .get(compute_name)
                    .ok_or_else(|| error("door-action-denied"))?(&args["input"])?
            }
            "sql.execute" => {
                let resource = if args_obj.contains_key("resource") {
                    identifier(text("resource")?)?
                } else {
                    "default"
                };
                let name = identifier(text("statement")?)?;
                let params = &args["params"];
                if !params.is_array() && !params.is_object() {
                    return Err(invalid_action());
                }
                let (conn, grants) = self.resolve_db(route, resource)?;
                let sql = self
                    .config
                    .statements
                    .get(name)
                    .ok_or_else(|| error("door-statement-denied"))?;
                let timeout = self.config.timeout.unwrap_or(Duration::from_secs(5));
                let exec = execute_sql(
                    conn,
                    sql,
                    params,
                    SqlExecOptions {
                        fixed_time: self.dbs.fixed_time.as_ref(),
                        grants,
                        enforce_single_stmt: false,
                        local_query: false,
                        timeout,
                    },
                )?;
                if let Some(rec) = self.recording.as_mut() {
                    rec.db_calls.push(RecordedDbCall {
                        resource: resource.to_owned(),
                        action: "sql.execute".into(),
                        statement: Some(name.to_owned()),
                        sql: sql.clone(),
                        params: params.clone(),
                        row_count: exec.rows.len(),
                        rows: exec.rows,
                        affected_rows: exec.affected_rows,
                    });
                }
                exec.wire_value
            }
            "sql.local_query" => {
                let resource = identifier(text("resource")?)?;
                let sql = args["sql"]
                    .as_str()
                    .filter(|s| !s.is_empty() && s.len() <= 32 * 1024 && !s.contains('\0'))
                    .ok_or_else(invalid_action)?;
                let params = &args["params"];
                if !params.is_array() && !params.is_object() {
                    return Err(invalid_action());
                }
                let (conn, grants) = self.resolve_db(route, resource)?;
                let timeout = self.config.timeout.unwrap_or(Duration::from_secs(5));
                let exec = execute_sql(
                    conn,
                    sql,
                    params,
                    SqlExecOptions {
                        fixed_time: self.dbs.fixed_time.as_ref(),
                        grants,
                        enforce_single_stmt: true,
                        local_query: true,
                        timeout,
                    },
                )?;
                if let Some(rec) = self.recording.as_mut() {
                    rec.db_calls.push(RecordedDbCall {
                        resource: resource.to_owned(),
                        action: "sql.local_query".into(),
                        statement: None,
                        sql: sql.to_owned(),
                        params: params.clone(),
                        row_count: exec.rows.len(),
                        rows: exec.rows,
                        affected_rows: exec.affected_rows,
                    });
                }
                exec.wire_value
            }
            _ => return Err(invalid_action()),
        };
        self.report.actions.push(op.into());
        Ok(result)
    }
}

fn prompt_stem(path: &str) -> &str {
    let base = path.rsplit(['/', '\\']).next().unwrap_or(path);
    base.strip_suffix(".prompt.md").unwrap_or(base)
}

fn action_resource_key(stem: &str, action: &str) -> String {
    if let Some((a, b)) = action.split_once('.') {
        format!("{stem}-{a}-{b}")
    } else {
        format!("{stem}-{action}")
    }
}

fn build_door_calls(
    owner: &str,
    route_actions: &BTreeSet<String>,
    report: &Check,
    recording: Option<&ExecutionRecording>,
) -> Value {
    const STANDARD_ACTIONS: &[&str] = &[
        "sql.execute",
        "sql.local_query",
        "key-value.get",
        "key-value.set",
        "key-value.delete",
        "collection.list",
        "collection.put",
        "collection.delete",
        "collection.append",
        "clock.now",
        "compute",
    ];
    let stem = prompt_stem(owner);
    let mut actions = BTreeMap::<String, u64>::new();
    let mut resources = BTreeMap::<String, u64>::new();
    let mut statements = BTreeMap::<String, u64>::new();
    let mut internal = BTreeMap::<String, u64>::new();
    for action in STANDARD_ACTIONS
        .iter()
        .copied()
        .chain(route_actions.iter().map(String::as_str))
    {
        actions.entry(action.to_owned()).or_insert(0);
        resources
            .entry(action_resource_key(stem, action))
            .or_insert(0);
    }
    for action in &report.actions {
        *actions.entry(action.clone()).or_insert(0) += 1;
        *resources
            .entry(action_resource_key(stem, action))
            .or_insert(0) += 1;
    }
    if let Some(rec) = recording {
        for db_call in &rec.db_calls {
            if let Some(stmt) = &db_call.statement {
                *statements.entry(stmt.clone()).or_insert(0) += 1;
                *resources.entry(format!("{stem}-sql-{stmt}")).or_insert(0) += 1;
            }
        }
    }
    for (nested_prompt, nested_op) in &report.invoked {
        let nested_stem = prompt_stem(nested_prompt);
        *internal.entry(nested_stem.to_owned()).or_insert(0) += 1;
        *internal
            .entry(format!("{nested_stem}.{nested_op}"))
            .or_insert(0) += 1;
        *resources
            .entry(format!("{stem}-{nested_stem}-{nested_op}"))
            .or_insert(0) += 1;
    }
    let mut obj = serde_json::Map::new();
    for (act, cnt) in &actions {
        obj.insert(act.clone(), json!(cnt));
    }
    obj.insert("actions".into(), json!(actions));
    obj.insert("resources".into(), json!(resources));
    obj.insert("statements".into(), json!(statements));
    obj.insert("internal".into(), json!(internal));
    Value::Object(obj)
}

fn exact_keys(map: &serde_json::Map<String, Value>, expected: &[&str]) -> bool {
    map.len() == expected.len() && expected.iter().all(|k| map.contains_key(*k))
}

fn is_valid_error_code(code: &str) -> bool {
    !code.is_empty()
        && code.len() <= 128
        && code
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
}

fn parse_door_error(failure: &Value, route: &DoorRoute) -> io::Result<DoorError> {
    let obj = failure
        .as_object()
        .ok_or_else(|| error("door-invalid-frame"))?;
    for key in obj.keys() {
        if !matches!(key.as_str(), "code" | "message" | "details" | "declared") {
            return Err(error("door-invalid-frame"));
        }
    }
    let code = obj
        .get("code")
        .and_then(Value::as_str)
        .filter(|s| is_valid_error_code(s))
        .ok_or_else(|| error("door-invalid-frame"))?;
    if let Some(d) = obj.get("declared") {
        if !d.is_boolean() {
            return Err(error("door-invalid-frame"));
        }
    }
    let message = match obj.get("message") {
        None => None,
        Some(v) => {
            let s = v.as_str().ok_or_else(|| error("door-invalid-frame"))?;
            if s.len() > 1024 {
                return Err(error("door-invalid-frame"));
            }
            Some(s.to_owned())
        }
    };
    let details = obj.get("details").cloned();
    if route.errors.contains(code) {
        Ok(DoorError {
            code: code.to_owned(),
            declared: true,
            message,
            details,
        })
    } else {
        Ok(DoorError {
            code: "door-application-error".into(),
            declared: false,
            message: None,
            details: None,
        })
    }
}

fn validate_setup(setup: &DoorSetup, config_fixed_time: Option<&str>) -> io::Result<()> {
    if let Some(ts) = setup.fixed_time.as_deref() {
        parse_fixed_time(ts)?;
        if config_fixed_time != Some(ts) {
            return Err(error("door-invalid-setup"));
        }
    }
    for (path, hash) in &setup.file_hashes {
        if path.is_empty()
            || path.contains('\0')
            || hash.len() != 64
            || !hash.bytes().all(|b| b.is_ascii_hexdigit())
        {
            return Err(error("door-invalid-setup"));
        }
    }
    for (spec, sub) in &setup.substitutions {
        if spec.is_empty() || spec.contains('\0') {
            return Err(error("door-invalid-setup"));
        }
        match sub.kind.as_str() {
            "prompt" => {
                if sub.prompt.as_deref().is_none_or(str::is_empty) || sub.resource.is_some() {
                    return Err(error("door-invalid-setup"));
                }
            }
            "database" => {
                if sub
                    .resource
                    .as_deref()
                    .is_none_or(|r| identifier(r).is_err())
                    || sub.prompt.is_some()
                {
                    return Err(error("door-invalid-setup"));
                }
            }
            _ => return Err(error("door-invalid-setup")),
        }
    }
    Ok(())
}

fn validate_setup_ack(ack: &Value) -> io::Result<()> {
    let obj = ack.as_object().ok_or_else(|| error("door-invalid-frame"))?;
    if let Some(v) = obj.get("v") {
        if v.as_str() != Some("pdd.door.v2") {
            return Err(error("door-invalid-frame"));
        }
    }
    if obj.get("id").is_some() {
        return Err(error("door-invalid-frame"));
    }
    if obj.get("setup_ok") == Some(&Value::Bool(true))
        || obj.get("ready") == Some(&Value::Bool(true))
    {
        return Ok(());
    }
    if let Some(err_val) = obj.get("error") {
        let code = err_val["code"]
            .as_str()
            .filter(|s| is_valid_error_code(s))
            .ok_or_else(|| error("door-invalid-frame"))?;
        return Err(error(code));
    }
    Err(error("door-invalid-frame"))
}

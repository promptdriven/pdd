// Prompt: prompts/cli/code-space-jit.prompt.md

use super::{
    door_sql::{
        execute_sql, identifier, invalid_action, parse_fixed_time, validate_database_configs,
        DatabaseResource, DbGrants, DbPool, SqlExecOptions, TableSnapshots,
    },
    executor::{error, Executor, Wire},
    router::{advance_session_turn, Outcome, Transition},
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    io,
    path::Path,
    time::{Duration, Instant},
};

const MAX_SESSION_STATE_BYTES: usize = 4 * 1024 * 1024;
const MAX_TURN_RECORDING_BYTES: usize = 4 * 1024 * 1024;
const MAX_CASE_RECORDING_BYTES: usize = 16 * 1024 * 1024;

pub type Target = (String, String);

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Call {
    pub prompt: String,
    pub op: String,
    pub input: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum DbReturnShape {
    Named(String),
    Object(BTreeMap<String, String>),
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Substitution {
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prompt: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub returns: BTreeMap<String, DbReturnShape>,
}

/// One module that a program answers for, or that a prompt or a database answers for it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DoorModule {
    pub file: String,
    /// Function name to its parameter names, in order.
    #[serde(default)]
    pub operations: BTreeMap<String, Vec<String>>,
    /// Set when a prompt or a database answers instead of this file.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub swap: Option<Substitution>,
    /// Error code to what the code raises and its callers catch, as `file#name`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub errors: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DoorSetup {
    /// Every module of the case, by prompt path, so that one program can run them all.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub modules: BTreeMap<String, DoorModule>,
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub file_hashes: Option<BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_time: Option<String>,
    #[serde(default)]
    pub record: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub declared_errors: Vec<String>,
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
    #[serde(default)]
    pub columns: Vec<String>,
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
    /// Optional per-frame read/write timeout override (defaults to 5 seconds).
    pub timeout: Option<Duration>,
    /// Declared `invokes` targets that belong to prompt-only / Interpreter-routed modules
    /// (no local Door binding). Invoking one without an external invoke handler returns
    /// `door-callee-interpreter` so callers can fall back cleanly without failing contract proof.
    pub external_invokes: BTreeSet<Target>,
}

pub type ExternalInvokeFn<'a> = &'a mut dyn FnMut(&Call) -> io::Result<Result<Value, DoorError>>;

#[derive(Debug, Default, Serialize)]
pub struct Check {
    pub result: Value,
    /// The expected error that ended the call. What the code wrote before it stays written.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<DoorError>,
    pub invoked: Vec<Target>,
    pub actions: Vec<String>,
    pub transaction: &'static str,
    pub setup_sent: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clock: Option<String>,
    pub recorded: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub declared_error: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub recording: Option<ExecutionRecording>,
}

#[derive(Debug, Serialize)]
pub struct CaseReport {
    pub steps: Vec<Check>,
    pub transaction: &'static str,
    pub persistent_process: bool,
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
    dbs: Option<DbPool>,
    seed: String,
    config: DoorConfig,
    fixed_time: Option<String>,
    has_executed: bool,
    setups: BTreeMap<String, DoorSetup>,
    doors: BTreeMap<String, Wire>,
    sequence: u64,
    revision: u64,
    uncertain: bool,
    state: State,
    extra_world: BTreeMap<String, Value>,
    last_failed_invoked: Vec<String>,
}

#[derive(Default, Clone)]
struct State {
    values: BTreeMap<String, Value>,
    collections: BTreeMap<String, BTreeMap<String, Value>>,
    pruned_extra: BTreeSet<String>,
    next: u64,
    approx_bytes: usize,
}

impl State {
    fn value_bytes(val: &Value) -> usize {
        fn walk(v: &Value) -> usize {
            match v {
                Value::Null | Value::Bool(_) | Value::Number(_) => 32,
                Value::String(s) => 32usize.saturating_add(s.len()),
                Value::Array(items) => items
                    .iter()
                    .fold(48usize, |acc, it| acc.saturating_add(walk(it))),
                Value::Object(map) => map.iter().fold(64usize, |acc, (k, val)| {
                    acc.saturating_add(48)
                        .saturating_add(k.len())
                        .saturating_add(walk(val))
                }),
            }
        }
        walk(val)
    }

    fn set_kv(&mut self, key: &str, value: Value) -> io::Result<()> {
        let new_bytes = key.len().saturating_add(Self::value_bytes(&value));
        let old_bytes = self
            .values
            .get(key)
            .map_or(0, |v| key.len().saturating_add(Self::value_bytes(v)));
        let next_total = self
            .approx_bytes
            .saturating_sub(old_bytes)
            .saturating_add(new_bytes);
        if next_total > MAX_SESSION_STATE_BYTES {
            return Err(error("door-result-limit"));
        }
        self.values.insert(key.into(), value);
        self.approx_bytes = next_total;
        Ok(())
    }

    fn delete_kv(&mut self, key: &str) -> bool {
        if let Some(old) = self.values.remove(key) {
            let old_bytes = key.len().saturating_add(Self::value_bytes(&old));
            self.approx_bytes = self.approx_bytes.saturating_sub(old_bytes);
            true
        } else {
            false
        }
    }

    fn put_collection(&mut self, collection: &str, key: String, value: Value) -> io::Result<()> {
        let new_bytes = collection
            .len()
            .saturating_add(key.len())
            .saturating_add(Self::value_bytes(&value));
        let old_bytes = self
            .collections
            .get(collection)
            .and_then(|c| c.get(&key))
            .map_or(0, |v| {
                collection
                    .len()
                    .saturating_add(key.len())
                    .saturating_add(Self::value_bytes(v))
            });
        let next_total = self
            .approx_bytes
            .saturating_sub(old_bytes)
            .saturating_add(new_bytes);
        if next_total > MAX_SESSION_STATE_BYTES {
            return Err(error("door-result-limit"));
        }
        self.collections
            .entry(collection.into())
            .or_default()
            .insert(key, value);
        self.approx_bytes = next_total;
        Ok(())
    }

    fn delete_collection(&mut self, collection: &str, key: &str) -> bool {
        let Some(map) = self.collections.get_mut(collection) else {
            return false;
        };
        let Some(old) = map.remove(key) else {
            return false;
        };
        let empty = map.is_empty();
        if empty {
            self.collections.remove(collection);
        }
        let old_bytes = collection
            .len()
            .saturating_add(key.len())
            .saturating_add(Self::value_bytes(&old));
        self.approx_bytes = self.approx_bytes.saturating_sub(old_bytes);
        true
    }
}

impl DoorPool {
    pub fn new(config: DoorConfig, seed: &str) -> io::Result<Self> {
        let mut effective_fixed_time = config.fixed_time.clone();
        if let Some(raw) = effective_fixed_time.as_deref() {
            parse_fixed_time(raw)?;
        }
        for setup in config.setups.values() {
            validate_setup(setup, effective_fixed_time.as_deref())?;
            if effective_fixed_time.is_none() {
                if let Some(ts) = setup.fixed_time.as_deref() {
                    effective_fixed_time = Some(ts.to_owned());
                }
            }
        }
        validate_database_configs(&config.databases)?;
        let timeout = config.timeout.unwrap_or(Duration::from_secs(5));
        // When fixed_time is already known (or no custom DB/seed needs deferred clock binding),
        // open databases eagerly; otherwise defer seeding until bind_with_setup or first run
        // so a setup-only fixed_time binds the SQLite clock BEFORE seed SQL executes.
        let dbs = if let Some(raw) = effective_fixed_time.as_deref() {
            let dt = parse_fixed_time(raw)?;
            Some(DbPool::open(
                &config.databases,
                seed,
                Some(dt),
                Some(raw),
                timeout,
            )?)
        } else if config.databases.is_empty() && seed.is_empty() {
            Some(DbPool::open(&config.databases, seed, None, None, timeout)?)
        } else {
            None
        };
        Ok(Self {
            dbs,
            seed: seed.to_owned(),
            config,
            fixed_time: effective_fixed_time,
            has_executed: false,
            setups: BTreeMap::new(),
            doors: BTreeMap::new(),
            sequence: 0,
            revision: 0,
            uncertain: false,
            state: State::default(),
            extra_world: BTreeMap::new(),
            last_failed_invoked: Vec::new(),
        })
    }

    fn timeout(&self) -> Duration {
        self.config.timeout.unwrap_or(Duration::from_secs(5))
    }

    fn ensure_dbs(&mut self) -> io::Result<&mut DbPool> {
        if self.dbs.is_none() {
            let dt = match self.fixed_time.as_deref() {
                Some(raw) => Some(parse_fixed_time(raw)?),
                None => None,
            };
            let opened = DbPool::open(
                &self.config.databases,
                &self.seed,
                dt,
                self.fixed_time.as_deref(),
                self.timeout(),
            )?;
            self.dbs = Some(opened);
        }
        Ok(self.dbs.as_mut().expect("dbs initialized"))
    }

    fn record_enabled(&self) -> bool {
        self.config.record
            || self.setups.values().any(|s| s.record)
            || self
                .config
                .setups
                .iter()
                .any(|(name, s)| !self.setups.contains_key(name) && s.record)
    }

    pub fn bind(&mut self, name: String, executor: Executor) -> io::Result<()> {
        let cfg_setup = self.config.setups.get(&name).cloned();
        let exec_setup = executor.setup().cloned();
        match (exec_setup, cfg_setup) {
            (Some(built), Some(configured)) => {
                if build_relevant_setup(&built) != build_relevant_setup(&configured) {
                    return Err(error("door-invalid-setup"));
                }
                return self.bind_with_setup(name, executor, configured);
            }
            (Some(setup), None) | (None, Some(setup)) => {
                return self.bind_with_setup(name, executor, setup);
            }
            (None, None) => {}
        }
        let wire = Wire::with_timeout(executor, "door", self.timeout())?;
        self.setups.remove(&name);
        self.doors.insert(name, wire);
        Ok(())
    }

    pub fn ensure_route(&mut self, target: Target, route: DoorRoute) {
        self.config.routes.entry(target).or_insert(route);
    }

    pub fn bind_with_setup(
        &mut self,
        name: String,
        mut executor: Executor,
        setup: DoorSetup,
    ) -> io::Result<()> {
        validate_setup(&setup, self.fixed_time.as_deref())?;
        if let Some(built) = executor.setup() {
            if build_relevant_setup(built) != build_relevant_setup(&setup) {
                return Err(error("door-invalid-setup"));
            }
        } else if executor.has_build() && build_relevant_setup(&setup) != DoorSetup::default() {
            return Err(error("door-invalid-setup"));
        }
        // Stage DB clock re-seeding and child process startup BEFORE mutating pool state so
        // a failed bind never leaves stale setup or clock configuration behind. Never allow
        // introducing a fixed clock after any turn has executed (would wipe retained DB state).
        let staged_clock = if let Some(ts) = setup.fixed_time.as_deref() {
            if self.fixed_time.is_none() {
                if self.has_executed || self.doors.values().any(Wire::is_setup_done) {
                    return Err(error("door-invalid-setup"));
                }
                let dt = parse_fixed_time(ts)?;
                let new_dbs = DbPool::open(
                    &self.config.databases,
                    &self.seed,
                    Some(dt),
                    Some(ts),
                    self.timeout(),
                )?;
                Some((ts.to_owned(), new_dbs))
            } else {
                None
            }
        } else {
            None
        };
        // Compute the effective runtime setup ONCE (with inherited fixed_time, record, and
        // non-module route declared_errors) so PDD_DOOR_SETUP on disk and the wire setup frame
        // are guaranteed identical.
        let eff_fixed_time = setup
            .fixed_time
            .clone()
            .or_else(|| staged_clock.as_ref().map(|(ts, _)| ts.clone()))
            .or_else(|| self.fixed_time.clone());
        let effective_setup = finalize_runtime_setup(
            &self.config,
            &name,
            setup,
            eff_fixed_time.as_deref(),
            self.config.record,
        );
        validate_setup(&effective_setup, eff_fixed_time.as_deref())?;
        executor.update_runtime_setup(&effective_setup)?;
        let wire = Wire::with_timeout(executor, "door", self.timeout())?;
        if let Some((ts, new_dbs)) = staged_clock {
            self.dbs = Some(new_dbs);
            self.fixed_time = Some(ts);
        }
        self.setups.insert(name.clone(), effective_setup);
        self.doors.insert(name, wire);
        Ok(())
    }

    pub fn door_pid(&self, name: &str) -> Option<u32> {
        self.doors.get(name).map(Wire::pid)
    }

    pub fn shutdown(&mut self) {
        self.doors.clear();
        self.setups.clear();
    }

    pub fn door_check(&mut self, call: Call) -> io::Result<Check> {
        self.run(call, true)
    }

    /// Runs one call. An expected error is an `Err` here, so no caller can take it for an answer.
    pub fn run(&mut self, call: Call, comparison_only: bool) -> io::Result<Check> {
        self.run_at(call, comparison_only, self.revision)
    }

    /// Runs one call and reports an expected error in the `Check`, together with its record.
    pub fn turn(&mut self, call: Call, comparison_only: bool) -> io::Result<Check> {
        self.turn_at(call, comparison_only, self.revision)
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn take_last_failed_invoked(&mut self) -> Vec<String> {
        std::mem::take(&mut self.last_failed_invoked)
    }

    pub fn current_world(&mut self) -> io::Result<Value> {
        let tables = self.ensure_dbs()?.snapshot_tables()?;
        Ok(self.world_snapshot(&tables))
    }

    /// Advance only the session revision after a pure hosted turn that did not mutate
    /// the authoritative world, avoiding unnecessary SQLite/collection reloads.
    pub fn advance_revision_only(&mut self, revision: u64) -> io::Result<()> {
        if self.uncertain {
            return Err(error("uncertain-effect"));
        }
        self.revision = revision;
        Ok(())
    }

    /// Synchronize authoritative world state and revision from a hosted turn back
    /// into this local DoorPool before executing the next local Door turn.
    pub fn sync_hosted_state(&mut self, world: Option<&Value>, revision: u64) -> io::Result<()> {
        if self.uncertain {
            return Err(error("uncertain-effect"));
        }
        let mut staged_state: Option<State> = None;
        let mut staged_extra: Option<BTreeMap<String, Value>> = None;
        if let Some(world_val) = world {
            let Some(map) = world_val.as_object() else {
                return Err(error("door-db-operation-failed"));
            };
            let current_tables = self.ensure_dbs()?.snapshot_tables()?;
            let current_default = current_tables.get("default");
            let mounted_default_tables: BTreeSet<String> = current_default
                .map(|m| m.keys().cloned().collect())
                .unwrap_or_default();
            let mut next = State {
                next: self.state.next,
                ..Default::default()
            };
            let raw_values = match map.get("values") {
                Some(Value::Object(vals)) => Some(vals),
                Some(_) => return Err(error("door-db-operation-failed")),
                None => None,
            };
            let raw_entries = match map.get("collection_entries") {
                Some(Value::Object(obj)) => Some(obj),
                Some(_) => return Err(error("door-db-operation-failed")),
                None => None,
            };
            let raw_colls = match map.get("collections") {
                Some(Value::Object(obj)) => Some(obj),
                Some(_) => return Err(error("door-db-operation-failed")),
                None => None,
            };
            let mut known_collections: BTreeSet<String> =
                self.state.collections.keys().cloned().collect();
            if let Some(obj) = raw_entries {
                known_collections.extend(obj.keys().cloned());
            }
            if let Some(obj) = raw_colls {
                known_collections.extend(obj.keys().cloned());
            }
            // Reconcile `values.<k>` and top-level `<k>` diff-aware against `self.state.values`
            // so a hosted turn that mutates only the top-level alias (e.g. `world.disk = "B"`)
            // updates KV state instead of being overwritten by the echoed `values.disk`.
            let mut all_kv_keys: BTreeSet<String> = self.state.values.keys().cloned().collect();
            if let Some(vals) = raw_values {
                all_kv_keys.extend(vals.keys().cloned());
            }
            let mut deleted_kv_keys: BTreeSet<String> = BTreeSet::new();
            for k in all_kv_keys {
                let cur = self.state.values.get(&k);
                let top_eligible = !matches!(
                    k.as_str(),
                    "values" | "collections" | "collection_entries" | "tables" | "databases"
                ) && !mounted_default_tables.contains(&k)
                    && !known_collections.contains(&k);
                let from_top = if top_eligible { map.get(&k) } else { None };
                if let Some(vals) = raw_values {
                    match (vals.get(&k), from_top) {
                        (Some(v_val), Some(t_val)) => {
                            let v_changed = cur != Some(v_val);
                            let t_changed = cur != Some(t_val);
                            let chosen = match (v_changed, t_changed) {
                                (true, false) | (false, false) => v_val,
                                (false, true) => t_val,
                                (true, true) => {
                                    if v_val != t_val {
                                        return Err(error("door-db-operation-failed"));
                                    }
                                    v_val
                                }
                            };
                            next.set_kv(&k, chosen.clone())?;
                        }
                        (Some(v_val), None) => {
                            next.set_kv(&k, v_val.clone())?;
                        }
                        (None, Some(t_val)) => {
                            if cur != Some(t_val) {
                                return Err(error("door-db-operation-failed"));
                            }
                            deleted_kv_keys.insert(k);
                        }
                        (None, None) => {
                            deleted_kv_keys.insert(k);
                        }
                    }
                } else if let Some(t_val) = from_top {
                    next.set_kv(&k, t_val.clone())?;
                } else if let Some(cur_val) = cur {
                    next.set_kv(&k, cur_val.clone())?;
                }
            }

            let map_array_preserving_keys = |items: &[Value],
                                             cur_map: Option<&BTreeMap<String, Value>>,
                                             seq: &mut u64|
             -> io::Result<BTreeMap<String, Value>> {
                let cur_entries: Vec<(&String, &Value)> =
                    cur_map.map(|m| m.iter().collect()).unwrap_or_default();
                let mut consumed = vec![false; cur_entries.len()];
                let mut used_keys: BTreeSet<String> = BTreeSet::new();
                let mut assigned: Vec<Option<String>> = vec![None; items.len()];
                for (idx, item) in items.iter().enumerate() {
                    if let Some(pos) = cur_entries
                        .iter()
                        .enumerate()
                        .position(|(i, (_, v))| !consumed[i] && *v == item)
                    {
                        consumed[pos] = true;
                        let existing_key = cur_entries[pos].0.clone();
                        if let Ok(parsed) = existing_key.parse::<u64>() {
                            if parsed > *seq {
                                *seq = parsed;
                            }
                        }
                        used_keys.insert(existing_key.clone());
                        assigned[idx] = Some(existing_key);
                    }
                }
                // If the hosted array explicitly reordered existing items or inserted before an
                // existing item, re-key sequentially so `BTreeMap` iteration preserves order.
                let matched_keys: Vec<&str> =
                    assigned.iter().filter_map(|k| k.as_deref()).collect();
                let inserted_before_existing = assigned.iter().enumerate().any(|(i, k)| {
                    k.is_none() && assigned[i + 1..].iter().any(|later| later.is_some())
                });
                let reordered =
                    inserted_before_existing || matched_keys.windows(2).any(|w| w[0] > w[1]);
                let has_named_matched = matched_keys
                    .iter()
                    .any(|k| k.len() != 20 || !k.bytes().all(|b| b.is_ascii_digit()));
                let mut out = BTreeMap::new();
                if reordered {
                    for item in items {
                        *seq = seq
                            .checked_add(1)
                            .ok_or_else(|| error("door-db-operation-failed"))?;
                        out.insert(format!("{:020}", *seq), item.clone());
                    }
                } else {
                    for (idx, item) in items.iter().enumerate() {
                        let key = match assigned[idx].take() {
                            Some(existing) => existing,
                            None => loop {
                                *seq = seq
                                    .checked_add(1)
                                    .ok_or_else(|| error("door-db-operation-failed"))?;
                                let cand = if has_named_matched {
                                    format!("~{:020}", *seq)
                                } else {
                                    format!("{:020}", *seq)
                                };
                                if used_keys.insert(cand.clone()) {
                                    break cand;
                                }
                            },
                        };
                        out.insert(key, item.clone());
                    }
                }
                Ok(out)
            };

            let mut deleted_collection_keys: BTreeSet<String> = BTreeSet::new();
            let mut all_cnames = known_collections.clone();
            if raw_entries.is_none() && raw_colls.is_none() {
                for cname in all_cnames {
                    let cur_map = self.state.collections.get(&cname);
                    let top_eligible = !matches!(
                        cname.as_str(),
                        "values" | "collections" | "collection_entries" | "tables" | "databases"
                    ) && !mounted_default_tables.contains(&cname);
                    let chosen = if top_eligible {
                        match map.get(&cname) {
                            Some(Value::Array(items)) => {
                                map_array_preserving_keys(items, cur_map, &mut next.next)?
                            }
                            Some(Value::Object(obj)) => {
                                obj.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
                            }
                            Some(_) => return Err(error("door-db-operation-failed")),
                            None => cur_map.cloned().unwrap_or_default(),
                        }
                    } else {
                        cur_map.cloned().unwrap_or_default()
                    };
                    for (k, v) in chosen {
                        next.put_collection(&cname, k, v)?;
                    }
                }
            } else {
                // Reconcile `collection_entries` (keyed map), `collections` (array/map), and
                // top-level `<cname>` alias diff-aware against `self.state.collections` while
                // preserving existing entry keys for unchanged array items.
                if let Some(obj) = raw_entries {
                    all_cnames.extend(obj.keys().cloned());
                }
                if let Some(obj) = raw_colls {
                    all_cnames.extend(obj.keys().cloned());
                }
                for cname in all_cnames {
                    let cur_map = self.state.collections.get(&cname);
                    let cur_values: Vec<Value> = cur_map
                        .map(|m| m.values().cloned().collect())
                        .unwrap_or_default();

                    let entries_parsed: Option<BTreeMap<String, Value>> =
                        match raw_entries.and_then(|o| o.get(&cname)) {
                            None => None,
                            Some(Value::Object(obj)) => {
                                Some(obj.iter().map(|(k, v)| (k.clone(), v.clone())).collect())
                            }
                            Some(_) => return Err(error("door-db-operation-failed")),
                        };
                    type ParsedCollection = (BTreeMap<String, Value>, Vec<Value>);
                    let mut colls_seq = next.next;
                    let mut top_seq = next.next;
                    let parse_coll_val =
                        |val: Option<&Value>,
                         seq: &mut u64|
                         -> io::Result<Option<ParsedCollection>> {
                            match val {
                                None => Ok(None),
                                Some(Value::Object(obj)) => {
                                    let m: BTreeMap<String, Value> =
                                        obj.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
                                    let vals: Vec<Value> = m.values().cloned().collect();
                                    Ok(Some((m, vals)))
                                }
                                Some(Value::Array(items)) => Ok(Some((
                                    map_array_preserving_keys(items, cur_map, seq)?,
                                    items.clone(),
                                ))),
                                Some(_) => Err(error("door-db-operation-failed")),
                            }
                        };
                    let colls_parsed =
                        parse_coll_val(raw_colls.and_then(|o| o.get(&cname)), &mut colls_seq)?;
                    let top_eligible = !matches!(
                        cname.as_str(),
                        "values" | "collections" | "collection_entries" | "tables" | "databases"
                    ) && !mounted_default_tables.contains(&cname);
                    let top_parsed = if top_eligible {
                        parse_coll_val(map.get(&cname), &mut top_seq)?
                    } else {
                        None
                    };

                    // Collect every alias that mutated relative to `cur_map` / `cur_values`.
                    let mut mutated: Vec<(bool, BTreeMap<String, Value>, Vec<Value>)> = Vec::new();
                    if let Some(e_map) = &entries_parsed {
                        let e_changed =
                            cur_map.map_or(!e_map.is_empty(), |existing| existing != e_map);
                        if e_changed {
                            let e_vals: Vec<Value> = e_map.values().cloned().collect();
                            mutated.push((true, e_map.clone(), e_vals));
                        }
                    } else if raw_entries.is_some() && cur_map.is_some_and(|m| !m.is_empty()) {
                        mutated.push((true, BTreeMap::new(), Vec::new()));
                    }
                    if let Some((c_map, c_vals)) = &colls_parsed {
                        if c_vals != &cur_values {
                            mutated.push((false, c_map.clone(), c_vals.clone()));
                        }
                    } else if raw_colls.is_some() && cur_map.is_some_and(|m| !m.is_empty()) {
                        mutated.push((false, BTreeMap::new(), Vec::new()));
                    }
                    if let Some((t_map, t_vals)) = &top_parsed {
                        if t_vals != &cur_values {
                            mutated.push((false, t_map.clone(), t_vals.clone()));
                        }
                    }

                    let chosen = if mutated.is_empty() {
                        if let Some(e_map) = entries_parsed {
                            e_map
                        } else if let Some((c_map, _)) = colls_parsed {
                            c_map
                        } else if let Some((t_map, _)) = top_parsed {
                            t_map
                        } else {
                            BTreeMap::new()
                        }
                    } else {
                        let first_vals = &mutated[0].2;
                        if mutated.iter().any(|(_, _, vals)| vals != first_vals) {
                            return Err(error("door-db-operation-failed"));
                        }
                        // Prefer explicit keyed `collection_entries` when consistent.
                        if let Some((_, e_map, _)) =
                            mutated.iter().find(|(is_entries, _, _)| *is_entries)
                        {
                            e_map.clone()
                        } else {
                            mutated.into_iter().next().unwrap().1
                        }
                    };
                    if chosen.is_empty() {
                        deleted_collection_keys.insert(cname);
                    } else {
                        for (k, v) in chosen {
                            if let Ok(parsed) = k.parse::<u64>() {
                                if parsed > next.next {
                                    next.next = parsed;
                                }
                            }
                            next.put_collection(&cname, k, v)?;
                        }
                    }
                }
            }
            let mut snapshots: TableSnapshots = BTreeMap::new();
            // Validate & collect non-default named databases directly from `world.databases`.
            match map.get("databases") {
                Some(Value::Object(dbs)) => {
                    for (res, res_val) in dbs {
                        let Some(tbl_obj) = res_val.as_object() else {
                            return Err(error("door-db-operation-failed"));
                        };
                        if res == "default" {
                            continue;
                        }
                        let mut tbl_map = BTreeMap::new();
                        for (tname, rows_val) in tbl_obj {
                            let Some(rows) = rows_val.as_array() else {
                                return Err(error("door-db-operation-failed"));
                            };
                            tbl_map.insert(tname.clone(), rows.clone());
                        }
                        if !tbl_map.is_empty() {
                            snapshots.insert(res.clone(), tbl_map);
                        }
                    }
                }
                Some(_) => return Err(error("door-db-operation-failed")),
                None => {}
            }
            if let Some(tbls_val) = map.get("tables") {
                if !tbls_val.is_object() {
                    return Err(error("door-db-operation-failed"));
                }
            }

            let mut default_candidates: BTreeMap<String, Vec<Vec<Value>>> = BTreeMap::new();
            if let Some(tbl_obj) = map
                .get("databases")
                .and_then(Value::as_object)
                .and_then(|dbs| dbs.get("default"))
                .and_then(Value::as_object)
            {
                for (tname, rows_val) in tbl_obj {
                    let Some(rows) = rows_val.as_array() else {
                        return Err(error("door-db-operation-failed"));
                    };
                    default_candidates
                        .entry(tname.clone())
                        .or_default()
                        .push(rows.clone());
                }
            }
            if let Some(tbl_obj) = map.get("tables").and_then(Value::as_object) {
                for (tname, rows_val) in tbl_obj {
                    let Some(rows) = rows_val.as_array() else {
                        return Err(error("door-db-operation-failed"));
                    };
                    default_candidates
                        .entry(tname.clone())
                        .or_default()
                        .push(rows.clone());
                }
            }
            for (k, v) in map {
                if matches!(
                    k.as_str(),
                    "values" | "collections" | "collection_entries" | "tables" | "databases"
                ) {
                    continue;
                }
                let is_mounted_table = current_default.is_some_and(|m| m.contains_key(k));
                if is_mounted_table {
                    let Some(rows) = v.as_array() else {
                        // A mounted SQLite table key with a non-array value (e.g. `null`)
                        // is a malformed hosted snapshot and must fail closed.
                        return Err(error("door-db-operation-failed"));
                    };
                    default_candidates
                        .entry(k.clone())
                        .or_default()
                        .push(rows.clone());
                } else if let Some(rows) = v.as_array() {
                    if !map.contains_key("databases") && !map.contains_key("tables") {
                        default_candidates
                            .entry(k.clone())
                            .or_default()
                            .push(rows.clone());
                    }
                }
            }
            let mut default_tbl_map: BTreeMap<String, Vec<Value>> = BTreeMap::new();
            for (tname, candidates) in default_candidates {
                let cur = current_default.and_then(|m| m.get(&tname));
                let mutated: Vec<&Vec<Value>> = candidates
                    .iter()
                    .filter(|cand| cur.is_none_or(|existing| existing != *cand))
                    .collect();
                let chosen = if mutated.is_empty() {
                    candidates[0].clone()
                } else {
                    if mutated.iter().any(|m| *m != mutated[0]) {
                        return Err(error("door-db-operation-failed"));
                    }
                    mutated[0].clone()
                };
                default_tbl_map.insert(tname, chosen);
            }
            if !default_tbl_map.is_empty() {
                snapshots.insert("default".into(), default_tbl_map);
            }
            let mut next_extra = BTreeMap::new();
            for (k, v) in map {
                if matches!(
                    k.as_str(),
                    "values" | "collections" | "collection_entries" | "tables" | "databases"
                ) || mounted_default_tables.contains(k)
                    || next.values.contains_key(k)
                    || deleted_kv_keys.contains(k)
                    || next.collections.contains_key(k)
                    || deleted_collection_keys.contains(k)
                {
                    continue;
                }
                next_extra.insert(k.clone(), v.clone());
            }
            if !snapshots.is_empty() {
                self.ensure_dbs()?.apply_table_snapshots(&snapshots)?;
            }
            staged_state = Some(next);
            staged_extra = Some(next_extra);
        }
        if let Some(next) = staged_state {
            self.state = next;
        }
        if let Some(extra) = staged_extra {
            self.extra_world = extra;
        }
        self.revision = revision;
        Ok(())
    }

    fn rollback_savepoint(&mut self, name: &str) {
        if self.dbs.as_mut().is_some_and(|dbs| {
            dbs.savepoint_rollback(name).is_err() || dbs.ensure_healthy().is_err()
        }) {
            self.uncertain = true;
        }
    }

    fn is_deterministic_host_error(err: &io::Error) -> bool {
        matches!(
            err.to_string().as_str(),
            "door-result-limit"
                | "door-action-denied"
                | "door-statement-denied"
                | "door-resource-denied"
                | "door-local-test-only"
                | "door-db-operation-failed"
                | "door-sql-denied"
                | "door-sql-read-only"
                | "door-sql-write-only"
                | "door-sql-timeout"
                | "door-invalid-action"
                | "door-invoke-denied"
                | "door-callee-interpreter"
                | "door-depth-limit"
                | "door-frame-limit"
                | "door-invalid-setup"
                | "door-compute-denied"
                | "door-application-error"
        )
    }

    pub fn run_at(
        &mut self,
        call: Call,
        comparison_only: bool,
        expected_world_revision: u64,
    ) -> io::Result<Check> {
        let check = self.turn_at(call, comparison_only, expected_world_revision)?;
        match &check.error {
            Some(expected) => Err(error(&expected.code)),
            None => Ok(check),
        }
    }

    pub fn turn_at(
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
        self.ensure_dbs()?.ensure_healthy()?;
        self.has_executed = true;
        let record_enabled = self.record_enabled();
        let mut recording_bytes = 0usize;
        let before_tables = if record_enabled {
            let bt = self
                .dbs
                .as_ref()
                .expect("dbs initialized")
                .snapshot_tables()?;
            let bt_bytes = estimate_snapshots_bytes(&bt, MAX_TURN_RECORDING_BYTES)
                .ok_or_else(|| error("door-result-limit"))?;
            recording_bytes = recording_bytes.saturating_add(bt_bytes);
            Some(bt)
        } else {
            None
        };
        self.dbs
            .as_mut()
            .expect("dbs initialized")
            .savepoint_begin("pdd_turn")?;
        let mut staged = self.state.clone();
        let recording = before_tables.map(|bt| ExecutionRecording {
            before_tables: bt,
            ..Default::default()
        });
        let outcome = {
            let mut turn = Turn {
                dbs: self.dbs.as_mut().expect("dbs initialized"),
                config: &self.config,
                fixed_time: self.fixed_time.as_deref(),
                setups: &self.setups,
                doors: &mut self.doors,
                sequence: &mut self.sequence,
                state: &mut staged,
                stack: vec![],
                frames: 0,
                failed: None,
                report: Check::default(),
                recording,
                recording_bytes,
                nested_counter: 0,
                side_effect_started: false,
                external_invoke: None,
            };
            let result = turn.invoke(call);
            (
                result,
                turn.failed,
                turn.report,
                turn.recording,
                turn.recording_bytes,
                turn.side_effect_started,
            )
        };

        let (result, failed, mut report, mut recording, mut recording_bytes, side_effect_started) =
            outcome;
        let turn_outcome = match &result {
            Err(err) if Self::is_deterministic_host_error(err) => Outcome::DomainError,
            Err(_) => Outcome::Unknown,
            // What the code wrote before an expected error stays, so the world has a new revision.
            Ok(Err(e)) if e.declared && failed.is_none() && !comparison_only => Outcome::Returned,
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
            let _ = self
                .dbs
                .as_mut()
                .expect("dbs initialized")
                .savepoint_rollback("pdd_turn");
            self.uncertain = true;
            return Err(error("uncertain-effect"));
        }
        let value = match result {
            Ok(Ok(val)) => val,
            Ok(Err(door_err)) if door_err.declared && failed.is_none() => {
                report
                    .declared_error
                    .get_or_insert_with(|| door_err.code.clone());
                report.error = Some(door_err);
                Value::Null
            }
            Ok(Err(door_err)) => {
                self.rollback_savepoint("pdd_turn");
                if let Some(code) = failed {
                    return Err(error(&code));
                }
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

        if let Err(err) = self
            .dbs
            .as_mut()
            .expect("dbs initialized")
            .rollback_uncommitted_user_transactions()
        {
            self.rollback_savepoint("pdd_turn");
            return Err(err);
        }

        if let Some(rec) = recording.as_mut() {
            let after_tables = match self
                .dbs
                .as_ref()
                .expect("dbs initialized")
                .snapshot_tables()
            {
                Ok(tables) => tables,
                Err(err) => {
                    self.rollback_savepoint("pdd_turn");
                    return Err(err);
                }
            };
            let rem = MAX_TURN_RECORDING_BYTES.saturating_sub(recording_bytes);
            let Some(after_bytes) = estimate_snapshots_bytes(&after_tables, rem) else {
                self.rollback_savepoint("pdd_turn");
                return Err(error("door-result-limit"));
            };
            recording_bytes = recording_bytes.saturating_add(after_bytes);
            let _ = recording_bytes;
            rec.after_tables = after_tables;
        }
        report.result = value;
        report.clock = self.fixed_time.clone();
        report.recorded = record_enabled;
        report.recording = recording;

        if comparison_only {
            let dbs = self.dbs.as_mut().expect("dbs initialized");
            let validation = dbs.validate_outermost_constraints();
            if let Err(err) = dbs.savepoint_rollback("pdd_turn") {
                self.uncertain = true;
                return Err(err);
            }
            validation?;
            report.transaction = "rollback";
        } else {
            let dbs = self.dbs.as_mut().expect("dbs initialized");
            if let Err(err) = dbs.savepoint_release("pdd_turn") {
                if dbs.ensure_healthy().is_err() {
                    self.uncertain = true;
                }
                return Err(err);
            }
            for k in &staged.pruned_extra {
                self.extra_world.remove(k);
            }
            staged.pruned_extra.clear();
            self.state = staged;
            self.revision = advance.world_revision;
            report.transaction = "retain";
        }
        Ok(report)
    }

    pub fn run_step(&mut self, call: Call, comparison_only: bool) -> io::Result<DoorStepResult> {
        self.run_step_at(call, comparison_only, self.revision)
    }

    pub fn run_step_with_external_invoke(
        &mut self,
        call: Call,
        comparison_only: bool,
        external_invoke: ExternalInvokeFn<'_>,
    ) -> io::Result<DoorStepResult> {
        self.run_step_at_inner(call, comparison_only, self.revision, Some(external_invoke))
    }

    fn world_snapshot(&self, tables: &TableSnapshots) -> Value {
        let mut root = serde_json::Map::new();
        for (k, v) in &self.extra_world {
            root.insert(k.clone(), v.clone());
        }
        let default_tables = tables.get("default").cloned().unwrap_or_default();
        for (table, rows) in &default_tables {
            root.insert(table.clone(), Value::Array(rows.clone()));
        }
        let mut collections = serde_json::Map::new();
        let mut collection_entries = serde_json::Map::new();
        for (name, entries) in &self.state.collections {
            let items: Vec<Value> = entries.values().cloned().collect();
            collections.insert(name.clone(), Value::Array(items.clone()));
            collection_entries.insert(
                name.clone(),
                serde_json::to_value(entries).unwrap_or_else(|_| json!({})),
            );
            if !default_tables.contains_key(name) {
                root.insert(name.clone(), Value::Array(items));
            }
        }
        for (k, v) in &self.state.values {
            if !default_tables.contains_key(k) && !self.state.collections.contains_key(k) {
                root.insert(k.clone(), v.clone());
            }
        }
        root.insert(
            "values".into(),
            serde_json::to_value(&self.state.values).unwrap_or_else(|_| json!({})),
        );
        root.insert("collections".into(), Value::Object(collections));
        root.insert(
            "collection_entries".into(),
            Value::Object(collection_entries),
        );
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
        self.run_step_at_inner(call, comparison_only, expected_world_revision, None)
    }

    fn run_step_at_inner(
        &mut self,
        call: Call,
        comparison_only: bool,
        expected_world_revision: u64,
        external_invoke: Option<ExternalInvokeFn<'_>>,
    ) -> io::Result<DoorStepResult> {
        if self.uncertain {
            return Err(error("uncertain-effect"));
        }
        if self.revision != expected_world_revision || self.revision == u64::MAX {
            return Err(error("revision-mismatch"));
        }
        self.ensure_dbs()?.ensure_healthy()?;
        self.has_executed = true;
        let owner = call.prompt.clone();
        let route_actions = self
            .config
            .routes
            .get(&(call.prompt.clone(), call.op.clone()))
            .map(|r| r.actions.clone())
            .unwrap_or_default();
        let record_enabled = self.record_enabled();
        let mut recording_bytes = 0usize;
        let before_tables = if record_enabled {
            let bt = self
                .dbs
                .as_ref()
                .expect("dbs initialized")
                .snapshot_tables()?;
            let bt_bytes = estimate_snapshots_bytes(&bt, MAX_TURN_RECORDING_BYTES)
                .ok_or_else(|| error("door-result-limit"))?;
            recording_bytes = recording_bytes.saturating_add(bt_bytes);
            Some(bt)
        } else {
            None
        };
        self.dbs
            .as_mut()
            .expect("dbs initialized")
            .savepoint_begin("pdd_turn")?;
        let mut staged = self.state.clone();
        let recording = before_tables.map(|bt| ExecutionRecording {
            before_tables: bt,
            ..Default::default()
        });
        let outcome = {
            let mut turn = Turn {
                dbs: self.dbs.as_mut().expect("dbs initialized"),
                config: &self.config,
                fixed_time: self.fixed_time.as_deref(),
                setups: &self.setups,
                doors: &mut self.doors,
                sequence: &mut self.sequence,
                state: &mut staged,
                stack: vec![],
                frames: 0,
                failed: None,
                report: Check::default(),
                recording,
                recording_bytes,
                nested_counter: 0,
                side_effect_started: false,
                external_invoke,
            };
            let result = turn.invoke(call);
            (
                result,
                turn.failed,
                turn.report,
                turn.recording,
                turn.recording_bytes,
                turn.side_effect_started,
            )
        };

        let (result, failed, report, mut recording, recording_bytes, side_effect_started) = outcome;
        if result.is_err() || failed.is_some() {
            self.last_failed_invoked = report.invoked.iter().map(|(p, _)| p.clone()).collect();
        } else {
            self.last_failed_invoked.clear();
        }
        let turn_outcome = match &result {
            Err(err) if Self::is_deterministic_host_error(err) => Outcome::DomainError,
            Err(_) => Outcome::Unknown,
            // Declared errors keep earlier writes made in this turn unless comparison-only.
            Ok(Err(e)) if e.declared && failed.is_none() && !comparison_only => Outcome::Returned,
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
            let _ = self
                .dbs
                .as_mut()
                .expect("dbs initialized")
                .savepoint_rollback("pdd_turn");
            self.uncertain = true;
            return Err(error("uncertain-effect"));
        }
        let (step_result, step_error) = match result {
            Ok(Ok(val)) => (Some(val), None),
            Ok(Err(door_err)) if door_err.declared && failed.is_none() => (None, Some(door_err)),
            Ok(Err(door_err)) => {
                self.rollback_savepoint("pdd_turn");
                if let Some(code) = failed {
                    return Err(error(&code));
                }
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
        if let Err(err) = self
            .dbs
            .as_mut()
            .expect("dbs initialized")
            .rollback_uncommitted_user_transactions()
        {
            self.rollback_savepoint("pdd_turn");
            return Err(err);
        }
        let after_tables = match self
            .dbs
            .as_ref()
            .expect("dbs initialized")
            .snapshot_tables()
        {
            Ok(tables) => tables,
            Err(err) => {
                self.rollback_savepoint("pdd_turn");
                return Err(err);
            }
        };
        if let Some(rec) = recording.as_mut() {
            let rem = MAX_TURN_RECORDING_BYTES.saturating_sub(recording_bytes);
            if estimate_snapshots_bytes(&after_tables, rem).is_none() {
                self.rollback_savepoint("pdd_turn");
                return Err(error("door-result-limit"));
            }
            rec.after_tables = after_tables.clone();
        }
        let transaction = if comparison_only {
            let dbs = self.dbs.as_mut().expect("dbs initialized");
            let validation = dbs.validate_outermost_constraints();
            if let Err(err) = dbs.savepoint_rollback("pdd_turn") {
                self.uncertain = true;
                return Err(err);
            }
            validation?;
            "rollback"
        } else {
            let dbs = self.dbs.as_mut().expect("dbs initialized");
            if let Err(err) = dbs.savepoint_release("pdd_turn") {
                if dbs.ensure_healthy().is_err() {
                    self.uncertain = true;
                }
                return Err(err);
            }
            for k in &staged.pruned_extra {
                self.extra_world.remove(k);
            }
            staged.pruned_extra.clear();
            self.state = staged;
            self.revision = advance.world_revision;
            "retain"
        };
        let effective_tables = if comparison_only {
            self.dbs
                .as_ref()
                .expect("dbs initialized")
                .snapshot_tables()?
        } else {
            after_tables
        };
        let world = self.world_snapshot(&effective_tables);
        let calls = build_door_calls(&owner, &route_actions, &report, recording.as_ref());
        Ok(DoorStepResult {
            result: step_result,
            error: step_error,
            invoked: report.invoked,
            actions: report.actions,
            transaction,
            recording,
            world,
            calls,
        })
    }

    /// Run sequential steps of a case against the same persistent door processes.
    /// Sends `setup` once per door process, preserves in-memory module state and
    /// intermediate database/state mutations across steps, and always tears down all
    /// door child processes cleanly before returning (including on every error path).
    /// A step that ends in an expected error reports it, keeps earlier writes, and the
    /// next step runs.
    pub fn run_case(&mut self, steps: Vec<Call>, comparison_only: bool) -> io::Result<CaseReport> {
        let res = self.run_case_inner(steps, comparison_only);
        self.shutdown();
        res
    }

    fn run_case_inner(
        &mut self,
        steps: Vec<Call>,
        comparison_only: bool,
    ) -> io::Result<CaseReport> {
        self.ensure_dbs()?.ensure_healthy()?;
        self.has_executed = true;
        let initial_state = self.state.clone();
        let initial_revision = self.revision;
        self.dbs
            .as_mut()
            .expect("dbs initialized")
            .savepoint_begin("pdd_case")?;
        let mut reports = Vec::with_capacity(steps.len());
        let mut case_report_bytes = 0usize;
        for step in steps {
            match self.turn(step, false) {
                Ok(check) => {
                    let rem = MAX_CASE_RECORDING_BYTES.saturating_sub(case_report_bytes);
                    let Some(step_bytes) = estimate_check_bytes(&check, rem) else {
                        self.rollback_savepoint("pdd_case");
                        self.state = initial_state;
                        self.revision = initial_revision;
                        return Err(error("door-result-limit"));
                    };
                    case_report_bytes = case_report_bytes.saturating_add(step_bytes);
                    reports.push(check);
                }
                Err(err) => {
                    self.rollback_savepoint("pdd_case");
                    self.state = initial_state;
                    self.revision = initial_revision;
                    return Err(err);
                }
            }
        }
        let dbs = self.dbs.as_mut().expect("dbs initialized");
        let transaction = if comparison_only {
            self.state = initial_state;
            self.revision = initial_revision;
            let validation = dbs.validate_outermost_constraints();
            if let Err(err) = dbs.savepoint_rollback("pdd_case") {
                self.uncertain = true;
                return Err(err);
            }
            validation?;
            "rollback"
        } else {
            if let Err(err) = dbs.savepoint_release("pdd_case") {
                if dbs.ensure_healthy().is_err() {
                    self.uncertain = true;
                }
                self.state = initial_state;
                self.revision = initial_revision;
                return Err(err);
            }
            "retain"
        };
        let persistent_process = reports.len() >= 2;
        Ok(CaseReport {
            steps: reports,
            transaction,
            persistent_process,
        })
    }
}

type Reply = Result<Value, DoorError>;

struct Turn<'a, 'ext> {
    failed: Option<String>,
    dbs: &'a mut DbPool,
    config: &'a DoorConfig,
    fixed_time: Option<&'a str>,
    setups: &'a BTreeMap<String, DoorSetup>,
    doors: &'a mut BTreeMap<String, Wire>,
    sequence: &'a mut u64,
    state: &'a mut State,
    stack: Vec<Target>,
    frames: usize,
    report: Check,
    recording: Option<ExecutionRecording>,
    recording_bytes: usize,
    nested_counter: u64,
    side_effect_started: bool,
    external_invoke: Option<ExternalInvokeFn<'ext>>,
}

impl Turn<'_, '_> {
    fn charge_recording(&mut self, bytes: usize) -> io::Result<()> {
        let next = self.recording_bytes.saturating_add(bytes);
        if next > MAX_TURN_RECORDING_BYTES {
            return Err(error("door-result-limit"));
        }
        self.recording_bytes = next;
        Ok(())
    }
    fn wire(&mut self, door_name: &str) -> io::Result<&mut Wire> {
        self.doors
            .get_mut(door_name)
            .ok_or_else(|| error("door-transport-busy"))
    }

    fn ensure_setup(&mut self, door_name: &str) -> io::Result<()> {
        let (setup_done, requires_setup) = {
            let wire = self.wire(door_name)?;
            (wire.is_setup_done(), wire.requires_setup())
        };
        if setup_done {
            return Ok(());
        }
        let explicit = self
            .setups
            .get(door_name)
            .or_else(|| self.config.setups.get(door_name));
        // A program written before the setup frame existed takes only calls unless a setup,
        // fixed time, or the bundled JS door runner requires the setup handshake.
        if explicit.is_none() && self.fixed_time.is_none() && !requires_setup {
            return Ok(());
        }
        let setup = if let Some(finalized) = self.setups.get(door_name) {
            let mut s = finalized.clone();
            if s.fixed_time.is_none() {
                s.fixed_time = self.fixed_time.map(str::to_owned);
            }
            s
        } else {
            finalize_runtime_setup(
                self.config,
                door_name,
                explicit.cloned().unwrap_or_default(),
                self.fixed_time,
                self.config.record,
            )
        };
        validate_setup(&setup, self.fixed_time)?;
        let wire = self.wire(door_name)?;
        let deadline = Instant::now() + wire.timeout();
        wire.send_until(json!({"v": "pdd.door.v2", "setup": setup}), deadline)?;
        let ack = wire.read_until(deadline)?;
        validate_setup_ack(&ack)?;
        wire.mark_setup_done();
        self.report.setup_sent = true;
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
        let Some(route) = self.config.routes.get(&target).cloned() else {
            if let Some(handler) = self.external_invoke.as_mut() {
                self.stack.push(target);
                let res = handler(&call);
                self.stack.pop();
                return res;
            }
            if self.config.external_invokes.contains(&target) {
                return Err(error("door-callee-interpreter"));
            }
            return Err(error("door-invoke-denied"));
        };
        if !self.doors.contains_key(&route.door) {
            return Err(error("door-transport-busy"));
        }
        self.stack.push(target);
        // The program may already be waiting for a prompt. It answers this call first, then goes on.
        let result = self
            .ensure_setup(&route.door)
            .and_then(|()| self.exchange(&route, call));
        self.stack.pop();
        // Never reuse a channel left waiting for an intermediate response or broken on setup/timeout.
        if result.is_err() {
            self.doors.remove(&route.door);
        }
        result
    }

    fn exchange(&mut self, route: &DoorRoute, call: Call) -> io::Result<Reply> {
        *self.sequence += 1;
        let id = *self.sequence;
        if id > 9_007_199_254_740_991 {
            return Err(error("door-id-limit"));
        }
        let mut deadline = Instant::now() + self.wire(&route.door)?.timeout();
        self.wire(&route.door)?.send_until(
            json!({"v": "pdd.door.v2", "id": id, "call": call}),
            deadline,
        )?;
        loop {
            self.frames += 1;
            if self.frames > 256 {
                return Err(error("door-frame-limit"));
            }
            let frame = self.wire(&route.door)?.read_until(deadline)?;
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
                        if self.recording.is_some() {
                            let rem = MAX_TURN_RECORDING_BYTES.saturating_sub(self.recording_bytes);
                            let cost = estimate_recorded_call_bytes(
                                &nested_prompt,
                                &nested_op,
                                &nested_input,
                                Some(&result),
                                None,
                                rem,
                            )
                            .ok_or_else(|| error("door-result-limit"))?;
                            self.charge_recording(cost)?;
                            if let Some(rec) = self.recording.as_mut() {
                                rec.calls.push(RecordedCall {
                                    prompt: nested_prompt,
                                    op: nested_op,
                                    input: nested_input,
                                    output: Some(result.clone()),
                                    error: None,
                                });
                            }
                        }
                        deadline = Instant::now() + self.wire(&route.door)?.timeout();
                        self.wire(&route.door)?
                            .send_until(json!({"id": id, "invoke_result": result}), deadline)?;
                    }
                    Ok(Err(door_err)) => {
                        // Ordinary code keeps what it wrote before an expected error, and so does a prompt.
                        if door_err.declared {
                            self.dbs.savepoint_release(&sp)?;
                        } else {
                            self.dbs.savepoint_rollback(&sp)?;
                            *self.state = saved_state;
                        }
                        if self.recording.is_some() {
                            let rem = MAX_TURN_RECORDING_BYTES.saturating_sub(self.recording_bytes);
                            let cost = estimate_recorded_call_bytes(
                                &nested_prompt,
                                &nested_op,
                                &nested_input,
                                None,
                                Some(&door_err),
                                rem,
                            )
                            .ok_or_else(|| error("door-result-limit"))?;
                            self.charge_recording(cost)?;
                            if let Some(rec) = self.recording.as_mut() {
                                rec.calls.push(RecordedCall {
                                    prompt: nested_prompt,
                                    op: nested_op,
                                    input: nested_input,
                                    output: None,
                                    error: Some(door_err.clone()),
                                });
                            }
                        }
                        deadline = Instant::now() + self.wire(&route.door)?.timeout();
                        if door_err.declared {
                            self.report.declared_error = Some(door_err.code.clone());
                            self.wire(&route.door)?
                                .send_until(json!({"id": id, "error": door_err}), deadline)?;
                        } else {
                            self.failed = Some(door_err.code.clone());
                            self.wire(&route.door)?.send_until(
                                json!({
                                    "id": id,
                                    "error": {"code": door_err.code, "declared": false}
                                }),
                                deadline,
                            )?;
                        }
                    }
                    Err(err) => {
                        // Preserve the original nested error (e.g. `door-timeout`) even if SQLite
                        // auto-rolled back the savepoint during interruption.
                        let _ = self.dbs.savepoint_rollback(&sp);
                        *self.state = saved_state;
                        return Err(err);
                    }
                }
            } else if let Some(action) = frame.get("port") {
                let result = self.port(route, action)?;
                deadline = Instant::now() + self.wire(&route.door)?.timeout();
                self.wire(&route.door)?
                    .send_until(json!({"id": id, "reply": result}), deadline)?;
            } else {
                return Err(error("door-invalid-frame"));
            }
        }
    }

    fn resolve_db(
        &self,
        route: &DoorRoute,
        resource: &str,
    ) -> io::Result<(&super::door_sql::MountedDb, DbGrants)> {
        self.dbs.ensure_healthy()?;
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
        Ok((mounted, grants))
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
                self.state.set_kv(key, value.clone())?;
                self.state.pruned_extra.insert(key.to_owned());
                self.side_effect_started = true;
                Value::Null
            }
            "key-value.delete" => {
                let deleted = self.state.delete_kv(key);
                self.state.pruned_extra.insert(key.to_owned());
                self.side_effect_started = true;
                json!(deleted)
            }
            "collection.list" => json!(self
                .state
                .collections
                .get(collection)
                .into_iter()
                .flat_map(|c| c.values())
                .collect::<Vec<_>>()),
            "collection.put" => {
                self.state
                    .put_collection(collection, key.into(), value.clone())?;
                self.state.pruned_extra.insert(collection.to_owned());
                self.side_effect_started = true;
                Value::Null
            }
            "collection.delete" => {
                let deleted = self.state.delete_collection(collection, key);
                self.state.pruned_extra.insert(collection.to_owned());
                self.side_effect_started = true;
                json!(deleted)
            }
            "collection.append" => {
                let id = loop {
                    self.state.next = self
                        .state
                        .next
                        .checked_add(1)
                        .ok_or_else(|| error("door-db-operation-failed"))?;
                    let candidate = format!("{:020}", self.state.next);
                    let exists = self
                        .state
                        .collections
                        .get(collection)
                        .is_some_and(|items| items.contains_key(&candidate));
                    if !exists {
                        break candidate;
                    }
                };
                self.state
                    .put_collection(collection, id.clone(), value.clone())?;
                self.state.pruned_extra.insert(collection.to_owned());
                self.side_effect_started = true;
                json!(id)
            }
            "clock.now" => match self.fixed_time {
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
                let sql = self
                    .config
                    .statements
                    .get(name)
                    .ok_or_else(|| error("door-statement-denied"))?
                    .clone();
                let timeout = self.config.timeout.unwrap_or(Duration::from_secs(5));
                let exec = {
                    let (mounted, grants) = self.resolve_db(route, resource)?;
                    execute_sql(
                        &mounted.conn,
                        &sql,
                        params,
                        SqlExecOptions {
                            grants,
                            enforce_single_stmt: true,
                            local_query: false,
                            timeout,
                            active_deadline: Some(std::sync::Arc::clone(&mounted.active_deadline)),
                        },
                    )?
                };
                self.report.resource = Some(resource.to_owned());
                if exec.did_write {
                    self.dbs.mark_dirty(resource);
                    self.side_effect_started = true;
                }
                if self.recording.is_some() {
                    let rem = MAX_TURN_RECORDING_BYTES.saturating_sub(self.recording_bytes);
                    let cost = estimate_recorded_db_call_bytes(
                        resource,
                        "sql.execute",
                        Some(name),
                        &sql,
                        params,
                        &exec.columns,
                        &exec.rows,
                        rem,
                    )
                    .ok_or_else(|| error("door-result-limit"))?;
                    self.charge_recording(cost)?;
                    if let Some(rec) = self.recording.as_mut() {
                        rec.db_calls.push(RecordedDbCall {
                            resource: resource.to_owned(),
                            action: "sql.execute".into(),
                            statement: Some(name.to_owned()),
                            sql,
                            params: params.clone(),
                            columns: exec.columns,
                            row_count: exec.rows.len(),
                            rows: exec.rows,
                            affected_rows: exec.affected_rows,
                        });
                    }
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
                let timeout = self.config.timeout.unwrap_or(Duration::from_secs(5));
                let grants = {
                    let (_, grants) = self.resolve_db(route, resource)?;
                    grants
                };
                let exec = self
                    .dbs
                    .execute_local_query(resource, sql, params, grants, timeout)?;
                self.report.resource = Some(resource.to_owned());
                if exec.did_write {
                    self.dbs.mark_dirty(resource);
                    self.side_effect_started = true;
                }
                if self.recording.is_some() {
                    let rem = MAX_TURN_RECORDING_BYTES.saturating_sub(self.recording_bytes);
                    let cost = estimate_recorded_db_call_bytes(
                        resource,
                        "sql.local_query",
                        None,
                        sql,
                        params,
                        &exec.columns,
                        &exec.rows,
                        rem,
                    )
                    .ok_or_else(|| error("door-result-limit"))?;
                    self.charge_recording(cost)?;
                    if let Some(rec) = self.recording.as_mut() {
                        rec.db_calls.push(RecordedDbCall {
                            resource: resource.to_owned(),
                            action: "sql.local_query".into(),
                            statement: None,
                            sql: sql.to_owned(),
                            params: params.clone(),
                            columns: exec.columns,
                            row_count: exec.rows.len(),
                            rows: exec.rows,
                            affected_rows: exec.affected_rows,
                        });
                    }
                }
                exec.wire_value
            }
            _ => return Err(invalid_action()),
        };
        self.report.actions.push(op.into());
        Ok(result)
    }
}

fn json_escaped_str_bytes(s: &str, max_remaining: usize) -> Option<usize> {
    let mut used = 2usize; // surrounding quotes
    if used > max_remaining {
        return None;
    }
    for &b in s.as_bytes() {
        let add = match b {
            b'"' | b'\\' | 0x08 | 0x0c | b'\n' | b'\r' | b'\t' => 2,
            0x00..=0x1f => 6, // \u00XX
            _ => 1,
        };
        used = used.checked_add(add)?;
        if used > max_remaining {
            return None;
        }
    }
    Some(used)
}

fn bounded_json_bytes(val: &Value, max_remaining: usize) -> Option<usize> {
    fn walk(val: &Value, rem: &mut usize) -> Option<()> {
        let charge = |n: usize, rem: &mut usize| -> Option<()> {
            if n > *rem {
                None
            } else {
                *rem -= n;
                Some(())
            }
        };
        match val {
            Value::Null => charge(4, rem),
            Value::Bool(b) => charge(if *b { 4 } else { 5 }, rem),
            Value::Number(n) => charge(n.to_string().len(), rem),
            Value::String(s) => {
                let n = json_escaped_str_bytes(s, *rem)?;
                *rem -= n;
                Some(())
            }
            Value::Array(items) => {
                charge(2, rem)?;
                for item in items {
                    charge(1, rem)?;
                    walk(item, rem)?;
                }
                Some(())
            }
            Value::Object(map) => {
                charge(2, rem)?;
                for (k, v) in map {
                    let kn = json_escaped_str_bytes(k, *rem)?;
                    *rem -= kn;
                    charge(2, rem)?; // : and ,
                    walk(v, rem)?;
                }
                Some(())
            }
        }
    }
    let mut rem = max_remaining;
    walk(val, &mut rem)?;
    Some(max_remaining - rem)
}

fn estimate_snapshots_bytes(snaps: &TableSnapshots, max_remaining: usize) -> Option<usize> {
    let mut used = 2usize;
    if used > max_remaining {
        return None;
    }
    for (res, tables) in snaps {
        let rbytes = json_escaped_str_bytes(res, max_remaining.saturating_sub(used))?;
        used = used.checked_add(rbytes.saturating_add(4))?;
        if used > max_remaining {
            return None;
        }
        for (table, rows) in tables {
            let tbytes = json_escaped_str_bytes(table, max_remaining.saturating_sub(used))?;
            used = used.checked_add(tbytes.saturating_add(4))?;
            if used > max_remaining {
                return None;
            }
            for row in rows {
                let row_bytes = bounded_json_bytes(row, max_remaining.saturating_sub(used))?;
                used = used.checked_add(row_bytes.saturating_add(1))?;
                if used > max_remaining {
                    return None;
                }
            }
        }
    }
    Some(used)
}

fn estimate_recorded_call_bytes(
    prompt: &str,
    op: &str,
    input: &Value,
    output: Option<&Value>,
    err: Option<&DoorError>,
    max_remaining: usize,
) -> Option<usize> {
    let mut used = 64usize;
    if used > max_remaining {
        return None;
    }
    used = used.checked_add(json_escaped_str_bytes(prompt, max_remaining - used)?)?;
    used = used.checked_add(json_escaped_str_bytes(
        op,
        max_remaining.saturating_sub(used),
    )?)?;
    used = used.checked_add(bounded_json_bytes(input, max_remaining - used)?)?;
    if let Some(out) = output {
        used = used.checked_add(bounded_json_bytes(out, max_remaining.saturating_sub(used))?)?;
    }
    if let Some(e) = err {
        used = used.checked_add(32)?;
        if used > max_remaining {
            return None;
        }
        used = used.checked_add(json_escaped_str_bytes(&e.code, max_remaining - used)?)?;
        if let Some(msg) = &e.message {
            used = used.checked_add(json_escaped_str_bytes(
                msg,
                max_remaining.saturating_sub(used),
            )?)?;
        }
        if let Some(details) = &e.details {
            used = used.checked_add(bounded_json_bytes(
                details,
                max_remaining.saturating_sub(used),
            )?)?;
        }
    }
    (used <= max_remaining).then_some(used)
}

#[allow(clippy::too_many_arguments)]
fn estimate_recorded_db_call_bytes(
    resource: &str,
    action: &str,
    statement: Option<&str>,
    sql: &str,
    params: &Value,
    columns: &[String],
    rows: &[Value],
    max_remaining: usize,
) -> Option<usize> {
    let mut used = 96usize;
    if used > max_remaining {
        return None;
    }
    used = used.checked_add(json_escaped_str_bytes(resource, max_remaining - used)?)?;
    used = used.checked_add(json_escaped_str_bytes(
        action,
        max_remaining.saturating_sub(used),
    )?)?;
    if let Some(st) = statement {
        used = used.checked_add(json_escaped_str_bytes(
            st,
            max_remaining.saturating_sub(used),
        )?)?;
    }
    used = used.checked_add(json_escaped_str_bytes(
        sql,
        max_remaining.saturating_sub(used),
    )?)?;
    used = used.checked_add(bounded_json_bytes(params, max_remaining - used)?)?;
    for col in columns {
        let cb = json_escaped_str_bytes(col, max_remaining.saturating_sub(used))?;
        used = used.checked_add(cb.saturating_add(1))?;
        if used > max_remaining {
            return None;
        }
    }
    for row in rows {
        let rb = bounded_json_bytes(row, max_remaining.saturating_sub(used))?;
        used = used.checked_add(rb.saturating_add(1))?;
        if used > max_remaining {
            return None;
        }
    }
    (used <= max_remaining).then_some(used)
}

fn estimate_check_bytes(check: &Check, max_remaining: usize) -> Option<usize> {
    let mut used = 128usize;
    if used > max_remaining {
        return None;
    }
    used = used.checked_add(bounded_json_bytes(&check.result, max_remaining - used)?)?;
    if let Some(e) = &check.error {
        used = used.checked_add(32)?;
        if used > max_remaining {
            return None;
        }
        used = used.checked_add(json_escaped_str_bytes(
            &e.code,
            max_remaining.saturating_sub(used),
        )?)?;
        if let Some(msg) = &e.message {
            used = used.checked_add(json_escaped_str_bytes(
                msg,
                max_remaining.saturating_sub(used),
            )?)?;
        }
        if let Some(details) = &e.details {
            used = used.checked_add(bounded_json_bytes(
                details,
                max_remaining.saturating_sub(used),
            )?)?;
        }
    }
    for (p, op) in &check.invoked {
        used = used.checked_add(json_escaped_str_bytes(
            p,
            max_remaining.saturating_sub(used),
        )?)?;
        used = used.checked_add(json_escaped_str_bytes(
            op,
            max_remaining.saturating_sub(used),
        )?)?;
        used = used.checked_add(4)?;
        if used > max_remaining {
            return None;
        }
    }
    for a in &check.actions {
        used = used.checked_add(json_escaped_str_bytes(
            a,
            max_remaining.saturating_sub(used),
        )?)?;
        used = used.checked_add(1)?;
        if used > max_remaining {
            return None;
        }
    }
    for opt in [
        check.clock.as_deref(),
        check.resource.as_deref(),
        check.declared_error.as_deref(),
    ]
    .into_iter()
    .flatten()
    {
        used = used.checked_add(json_escaped_str_bytes(
            opt,
            max_remaining.saturating_sub(used),
        )?)?;
    }
    if let Some(rec) = &check.recording {
        used = used.checked_add(estimate_recording_bytes(
            rec,
            max_remaining.saturating_sub(used),
        )?)?;
    }
    (used <= max_remaining).then_some(used)
}

fn estimate_recording_bytes(rec: &ExecutionRecording, max_remaining: usize) -> Option<usize> {
    let mut used = estimate_snapshots_bytes(&rec.before_tables, max_remaining)?;
    used = used.checked_add(estimate_snapshots_bytes(
        &rec.after_tables,
        max_remaining.saturating_sub(used),
    )?)?;
    for call in &rec.calls {
        let cb = estimate_recorded_call_bytes(
            &call.prompt,
            &call.op,
            &call.input,
            call.output.as_ref(),
            call.error.as_ref(),
            max_remaining.saturating_sub(used),
        )?;
        used = used.checked_add(cb)?;
    }
    for db_call in &rec.db_calls {
        let db = estimate_recorded_db_call_bytes(
            &db_call.resource,
            &db_call.action,
            db_call.statement.as_deref(),
            &db_call.sql,
            &db_call.params,
            &db_call.columns,
            &db_call.rows,
            max_remaining.saturating_sub(used),
        )?;
        used = used.checked_add(db)?;
    }
    (used <= max_remaining).then_some(used)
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

fn is_safe_relative_path(path: &str) -> bool {
    if path.is_empty()
        || path.contains('\0')
        || Path::new(path).is_absolute()
        || path.starts_with('/')
        || path.starts_with('\\')
    {
        return false;
    }
    let bytes = path.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    !path.split(['/', '\\']).any(|seg| seg == "..")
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
    let explicit_declared = match obj.get("declared") {
        None => None,
        Some(d) => Some(d.as_bool().ok_or_else(|| error("door-invalid-frame"))?),
    };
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
    if code == "door-hash-mismatch" {
        return Err(error("door-hash-mismatch"));
    }
    // Honor explicit `declared: false` as terminal and never treat host-reserved `door-*`
    // codes as recoverable domain errors.
    if explicit_declared != Some(false) && !code.starts_with("door-") && route.errors.contains(code)
    {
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

fn finalize_runtime_setup(
    config: &DoorConfig,
    door_name: &str,
    mut setup: DoorSetup,
    effective_fixed_time: Option<&str>,
    config_record: bool,
) -> DoorSetup {
    if setup.fixed_time.is_none() {
        setup.fixed_time = effective_fixed_time.map(str::to_owned);
    }
    if !setup.record {
        setup.record = config_record;
    }
    if setup.declared_errors.is_empty() {
        // Keep per-module error codes strictly inside `setup.modules[prompt].errors` so one
        // module's error code never leaks into another module's route on the same door.
        let mut declared: BTreeSet<String> = BTreeSet::new();
        for ((prompt, _op), route) in &config.routes {
            if route.door == door_name && !setup.modules.contains_key(prompt) {
                for code in &route.errors {
                    if is_valid_error_code(code) && !code.starts_with("door-") {
                        declared.insert(code.clone());
                    }
                }
            }
        }
        setup.declared_errors = declared.into_iter().collect();
    }
    setup
}

pub(crate) fn build_relevant_setup(setup: &DoorSetup) -> DoorSetup {
    DoorSetup {
        fixed_time: None,
        record: false,
        ..setup.clone()
    }
}

pub fn validate_door_setup(
    setup: &DoorSetup,
    effective_fixed_time: Option<&str>,
) -> io::Result<()> {
    validate_setup(setup, effective_fixed_time)
}

pub(crate) fn validate_setup(
    setup: &DoorSetup,
    effective_fixed_time: Option<&str>,
) -> io::Result<()> {
    if let Some(file) = setup.file.as_deref() {
        if !is_safe_relative_path(file) {
            return Err(error("door-invalid-setup"));
        }
    }
    if let Some(export) = setup.export.as_deref() {
        if export.is_empty() || export.len() > 256 || export.contains('\0') {
            return Err(error("door-invalid-setup"));
        }
    }
    if setup.params.len() > 64
        || setup
            .params
            .iter()
            .any(|p| p.is_empty() || p.len() > 256 || p.contains('\0'))
    {
        return Err(error("door-invalid-setup"));
    }
    if let Some(ts) = setup.fixed_time.as_deref() {
        parse_fixed_time(ts)?;
        if let Some(existing) = effective_fixed_time {
            if existing != ts {
                return Err(error("door-invalid-setup"));
            }
        }
    }
    if let Some(hashes) = &setup.file_hashes {
        if hashes.is_empty() {
            return Err(error("door-hash-mismatch"));
        }
        for (path, hash) in hashes {
            if !is_safe_relative_path(path)
                || hash.len() != 64
                || !hash.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err(error("door-invalid-setup"));
            }
        }
    }
    if setup.modules.len() > 256 {
        return Err(error("door-invalid-setup"));
    }
    for (prompt_path, module) in &setup.modules {
        if !is_safe_relative_path(prompt_path) || !is_safe_relative_path(&module.file) {
            return Err(error("door-invalid-setup"));
        }
        if module.operations.len() > 256 || module.errors.len() > 256 {
            return Err(error("door-invalid-setup"));
        }
        for (op_name, params) in &module.operations {
            if op_name.is_empty()
                || op_name.contains('\0')
                || params.len() > 64
                || params.iter().any(|p| p.is_empty() || p.contains('\0'))
            {
                return Err(error("door-invalid-setup"));
            }
        }
        for (code, target_type) in &module.errors {
            if !is_valid_error_code(code)
                || code.starts_with("door-")
                || target_type.is_empty()
                || target_type.contains('\0')
            {
                return Err(error("door-invalid-setup"));
            }
            let Some((err_file, err_sym)) = target_type.split_once('#') else {
                return Err(error("door-invalid-setup"));
            };
            if !is_safe_relative_path(err_file) || err_sym.is_empty() {
                return Err(error("door-invalid-setup"));
            }
        }
    }
    let module_swaps = setup
        .modules
        .values()
        .filter_map(|m| Some((&m.file, m.swap.as_ref()?)));
    for (spec, sub) in setup.substitutions.iter().chain(module_swaps) {
        if spec.is_empty() || spec.contains('\0') {
            return Err(error("door-invalid-setup"));
        }
        match sub.kind.as_str() {
            "prompt" => {
                if sub
                    .prompt
                    .as_deref()
                    .is_none_or(|p| p.is_empty() || p.len() > 512 || p.contains('\0'))
                    || sub.resource.is_some()
                    || !sub.returns.is_empty()
                {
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
                validate_db_returns(&sub.returns)?;
            }
            _ => return Err(error("door-invalid-setup")),
        }
    }
    if setup.declared_errors.len() > 256 {
        return Err(error("door-invalid-setup"));
    }
    for code in &setup.declared_errors {
        if !is_valid_error_code(code) || code.starts_with("door-") {
            return Err(error("door-invalid-setup"));
        }
    }
    Ok(())
}

fn is_valid_db_return_shape_name(name: &str) -> bool {
    matches!(
        name,
        "rows"
            | "row"
            | "tuples"
            | "tuple"
            | "scalar"
            | "columns"
            | "row_count"
            | "changes"
            | "last_insert_id"
            | "none"
            | "raw"
    )
}

fn is_valid_db_return_key(key: &str, max_len: usize) -> bool {
    !key.is_empty()
        && key.len() <= max_len
        && !key.contains('\0')
        && !matches!(key, "constructor" | "prototype" | "__proto__")
}

fn validate_db_returns(returns: &BTreeMap<String, DbReturnShape>) -> io::Result<()> {
    if returns.len() > 256 {
        return Err(error("door-invalid-setup"));
    }
    for (fn_name, shape) in returns {
        if !is_valid_db_return_key(fn_name, 256) {
            return Err(error("door-invalid-setup"));
        }
        match shape {
            DbReturnShape::Named(name) => {
                if !is_valid_db_return_shape_name(name) {
                    return Err(error("door-invalid-setup"));
                }
            }
            DbReturnShape::Object(fields) => {
                if fields.is_empty() || fields.len() > 32 {
                    return Err(error("door-invalid-setup"));
                }
                for (field_name, field_shape) in fields {
                    if !is_valid_db_return_key(field_name, 128)
                        || !is_valid_db_return_shape_name(field_shape)
                    {
                        return Err(error("door-invalid-setup"));
                    }
                }
            }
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
    let has_v = obj.contains_key("v");
    let expected_len = if has_v { 2 } else { 1 };
    if obj.len() != expected_len {
        return Err(error("door-invalid-frame"));
    }
    if obj.get("setup_ok") == Some(&Value::Bool(true))
        || obj.get("ready") == Some(&Value::Bool(true))
    {
        return Ok(());
    }
    if let Some(err_val) = obj.get("error") {
        let err_obj = err_val
            .as_object()
            .ok_or_else(|| error("door-invalid-frame"))?;
        let code = err_obj
            .get("code")
            .and_then(Value::as_str)
            .filter(|s| is_valid_error_code(s))
            .ok_or_else(|| error("door-invalid-frame"))?;
        // Allow adapter setup error `door-hash-mismatch` or non-host-reserved codes;
        // never allow an adapter to spoof host-reserved `door-*` error codes.
        if code.starts_with("door-") && code != "door-hash-mismatch" {
            return Err(error("door-invalid-frame"));
        }
        return Err(error(code));
    }
    Err(error("door-invalid-frame"))
}

#[cfg(test)]
mod setup_validation_tests {
    use super::*;

    #[test]
    fn validate_setup_rejects_excess_top_level_params_and_nul_sub_prompt() {
        let too_many = DoorSetup {
            params: (0..65).map(|i| format!("p{i}")).collect(),
            ..Default::default()
        };
        assert_eq!(
            validate_setup(&too_many, None).unwrap_err().to_string(),
            "door-invalid-setup"
        );

        let bad_export = DoorSetup {
            export: Some("".into()),
            ..Default::default()
        };
        assert_eq!(
            validate_setup(&bad_export, None).unwrap_err().to_string(),
            "door-invalid-setup"
        );

        let mut nul_sub_prompt = DoorSetup::default();
        nul_sub_prompt.modules.insert(
            "prompts/a.prompt.md".into(),
            DoorModule {
                file: "src/a.rs".into(),
                operations: BTreeMap::new(),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/b\0.prompt.md".into()),
                    resource: None,
                    returns: BTreeMap::new(),
                }),
                errors: BTreeMap::new(),
            },
        );
        assert_eq!(
            validate_setup(&nul_sub_prompt, None)
                .unwrap_err()
                .to_string(),
            "door-invalid-setup"
        );

        // Existing JS/TS single-file and multi-module setups remain accepted cleanly.
        let js_single = DoorSetup {
            file: Some("src/pricing.mjs".into()),
            export: Some("quote".into()),
            params: vec!["sku".into(), "qty".into()],
            ..Default::default()
        };
        assert!(validate_setup(&js_single, None).is_ok());

        let mut js_multi = DoorSetup::default();
        js_multi.modules.insert(
            "prompts/pricing.prompt.md".into(),
            DoorModule {
                file: "src/pricing.mjs".into(),
                operations: BTreeMap::from([("quote".into(), vec!["sku".into(), "qty".into()])]),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/pricing.prompt.md".into()),
                    resource: None,
                    returns: BTreeMap::new(),
                }),
                errors: BTreeMap::new(),
            },
        );
        assert!(validate_setup(&js_multi, None).is_ok());

        // Database swap `returns` accepts valid scalar & object shapes and rejects invalid ones.
        let mut db_ok = DoorSetup::default();
        db_ok.modules.insert(
            "prompts/db.prompt.md".into(),
            DoorModule {
                file: "shop/db.py".into(),
                operations: BTreeMap::from([
                    ("query".into(), vec!["sql".into(), "params".into()]),
                    ("run".into(), vec!["sql".into(), "params".into()]),
                ]),
                swap: Some(Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("shop".into()),
                    returns: BTreeMap::from([
                        ("query".into(), DbReturnShape::Named("rows".into())),
                        (
                            "run".into(),
                            DbReturnShape::Object(BTreeMap::from([
                                ("changes".into(), "changes".into()),
                                ("lastInsertRowid".into(), "last_insert_id".into()),
                            ])),
                        ),
                    ]),
                }),
                errors: BTreeMap::new(),
            },
        );
        assert!(validate_setup(&db_ok, None).is_ok());

        let mut prompt_with_returns = DoorSetup::default();
        prompt_with_returns.modules.insert(
            "prompts/p.prompt.md".into(),
            DoorModule {
                file: "shop/p.py".into(),
                operations: BTreeMap::new(),
                swap: Some(Substitution {
                    kind: "prompt".into(),
                    prompt: Some("prompts/p.prompt.md".into()),
                    resource: None,
                    returns: BTreeMap::from([("f".into(), DbReturnShape::Named("raw".into()))]),
                }),
                errors: BTreeMap::new(),
            },
        );
        assert_eq!(
            validate_setup(&prompt_with_returns, None)
                .unwrap_err()
                .to_string(),
            "door-invalid-setup"
        );

        let mut bad_shape = DoorSetup::default();
        bad_shape.modules.insert(
            "prompts/db.prompt.md".into(),
            DoorModule {
                file: "shop/db.py".into(),
                operations: BTreeMap::new(),
                swap: Some(Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("shop".into()),
                    returns: BTreeMap::from([(
                        "query".into(),
                        DbReturnShape::Named("unknown_shape".into()),
                    )]),
                }),
                errors: BTreeMap::new(),
            },
        );
        assert_eq!(
            validate_setup(&bad_shape, None).unwrap_err().to_string(),
            "door-invalid-setup"
        );

        let mut empty_obj_shape = DoorSetup::default();
        empty_obj_shape.modules.insert(
            "prompts/db.prompt.md".into(),
            DoorModule {
                file: "shop/db.py".into(),
                operations: BTreeMap::new(),
                swap: Some(Substitution {
                    kind: "database".into(),
                    prompt: None,
                    resource: Some("shop".into()),
                    returns: BTreeMap::from([(
                        "query".into(),
                        DbReturnShape::Object(BTreeMap::new()),
                    )]),
                }),
                errors: BTreeMap::new(),
            },
        );
        assert_eq!(
            validate_setup(&empty_obj_shape, None)
                .unwrap_err()
                .to_string(),
            "door-invalid-setup"
        );
    }
}

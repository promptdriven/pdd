// Prompt: prompts/cli/code-space-jit.prompt.md

use super::executor::error;
use chrono::{DateTime, Timelike, Utc};
use rusqlite::{
    backup::{Backup, StepResult},
    functions::FunctionFlags,
    hooks::{AuthAction, AuthContext, Authorization},
    limits::Limit,
    types::{Value as Sql, ValueRef},
    Connection, OpenFlags,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    io,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex,
    },
    thread,
    time::{Duration, Instant},
};
use tempfile::TempDir;

const MAX_SQL_ROWS: usize = 10_000;
const MAX_SQL_RESULT_BYTES: usize = 240 * 1024;
const MAX_SNAPSHOT_ROWS: usize = 10_000;
const MAX_SNAPSHOT_BYTES: usize = 1024 * 1024;
const MAX_SNAPSHOT_TABLES: usize = 256;
const MAX_CLOCK_FN_ARGS: usize = 64;
const MAX_EXTRA_DB_PAGES: i64 = 4_096; // ~16 MiB growth budget at 4 KiB page size
const MAX_TEMP_DB_PAGES: i64 = 1_024; // ~4 MiB cap on temp B-tree / RETURNING materialization
const CLOCK_HELPER_TIMEOUT: Duration = Duration::from_secs(2);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DbGrants {
    #[serde(default)]
    pub read: bool,
    #[serde(default)]
    pub write: bool,
}

#[derive(Clone, Debug, Default)]
pub struct DatabaseResource {
    /// Seed SQL applied to this resource's isolated test database.
    pub seed: String,
    /// Optional source SQLite file copied into a scratch directory so the source is never mutated.
    pub source_path: Option<PathBuf>,
    /// Maximum read/write grants permitted on this resource.
    pub grants: DbGrants,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SqlKind {
    Read,
    Write,
}

/// resource_name -> (table_name -> rows)
pub type TableSnapshots = BTreeMap<String, BTreeMap<String, Vec<Value>>>;

pub(super) struct MountedDb {
    pub conn: Connection,
    pub grants: DbGrants,
}

pub(super) struct DbPool {
    _scratch: TempDir,
    pub dbs: BTreeMap<String, MountedDb>,
    pub fixed_time: Option<(DateTime<Utc>, String)>,
    timeout: Duration,
    savepoint_depth: usize,
    pre_tx_backups: BTreeMap<String, Connection>,
}

pub(super) struct SqlExecution {
    pub rows: Vec<Value>,
    pub affected_rows: Option<usize>,
    pub wire_value: Value,
}

/// Collision-free, case-insensitive-filesystem-safe scratch filename for a mounted DB copy.
pub fn scratch_db_filename(slot_idx: usize, resource_name: &str) -> String {
    let digest = hex::encode(Sha256::digest(resource_name.as_bytes()));
    format!("db-{slot_idx:04}-{}.sqlite", &digest[..16])
}

fn backup_connection(src: &Connection, dst: &mut Connection, deadline: Instant) -> io::Result<()> {
    if Instant::now() >= deadline {
        return Err(error("door-timeout"));
    }
    let backup = Backup::new(src, dst).map_err(|_| error("door-db-operation-failed"))?;
    loop {
        if Instant::now() >= deadline {
            return Err(error("door-timeout"));
        }
        match backup.step(100) {
            Ok(StepResult::Done) => return Ok(()),
            Ok(StepResult::More) => {}
            Ok(StepResult::Busy | StepResult::Locked) => {
                thread::sleep(Duration::from_millis(5));
            }
            Ok(_) => {}
            Err(_) => return Err(error("door-db-operation-failed")),
        }
    }
}

struct SqlDeadlineGuard<'a> {
    conn: &'a Connection,
    done: Arc<AtomicBool>,
    timed_out: Arc<AtomicBool>,
    watchdog: Option<thread::JoinHandle<()>>,
}

impl<'a> SqlDeadlineGuard<'a> {
    fn start(conn: &'a Connection, deadline: Instant) -> io::Result<Self> {
        if Instant::now() >= deadline {
            return Err(error("door-timeout"));
        }
        let timed_out = Arc::new(AtomicBool::new(false));
        let done = Arc::new(AtomicBool::new(false));

        let prog_timed_out = Arc::clone(&timed_out);
        conn.progress_handler(
            1000,
            Some(move || {
                if Instant::now() >= deadline {
                    prog_timed_out.store(true, Ordering::Release);
                    true
                } else {
                    false
                }
            }),
        );

        let handle = conn.get_interrupt_handle();
        let timer_done = Arc::clone(&done);
        let timer_timed_out = Arc::clone(&timed_out);
        let watchdog = thread::spawn(move || {
            while !timer_done.load(Ordering::Acquire) {
                let now = Instant::now();
                if now >= deadline {
                    timer_timed_out.store(true, Ordering::Release);
                    handle.interrupt();
                    thread::sleep(Duration::from_millis(5));
                } else {
                    let sleep_for = Duration::from_millis(5).min(deadline - now);
                    thread::sleep(sleep_for);
                }
            }
        });

        Ok(Self {
            conn,
            done,
            timed_out,
            watchdog: Some(watchdog),
        })
    }

    fn is_timed_out(&self) -> bool {
        self.timed_out.load(Ordering::Acquire)
    }

    fn timed_out_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.timed_out)
    }
}

impl Drop for SqlDeadlineGuard<'_> {
    fn drop(&mut self) {
        self.done.store(true, Ordering::Release);
        self.conn.progress_handler(0, None::<fn() -> bool>);
        if let Some(h) = self.watchdog.take() {
            let _ = h.join();
        }
    }
}

fn map_deadline_err(err: rusqlite::Error, timed_out: &AtomicBool) -> io::Error {
    if timed_out.load(Ordering::Acquire)
        || matches!(
            err,
            rusqlite::Error::SqliteFailure(
                rusqlite::ffi::Error {
                    code: rusqlite::ErrorCode::OperationInterrupted,
                    ..
                },
                _
            )
        )
    {
        error("door-timeout")
    } else if matches!(
        err,
        rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error {
                code: rusqlite::ErrorCode::TooBig | rusqlite::ErrorCode::DiskFull,
                ..
            },
            _
        )
    ) {
        error("door-result-limit")
    } else {
        error("door-db-operation-failed")
    }
}

impl DbPool {
    pub fn open(
        resources: &BTreeMap<String, DatabaseResource>,
        default_seed: &str,
        fixed_time: Option<DateTime<Utc>>,
        fixed_time_raw: Option<&str>,
        timeout: Duration,
    ) -> io::Result<Self> {
        let scratch = tempfile::tempdir()?;
        let mut dbs = BTreeMap::new();
        let mut slot_idx = 0usize;
        for (name, res) in resources {
            identifier(name)?;
            let conn = open_isolated_db(
                scratch.path(),
                slot_idx,
                name,
                res,
                fixed_time,
                fixed_time_raw,
                timeout,
            )?;
            slot_idx += 1;
            dbs.insert(
                name.clone(),
                MountedDb {
                    conn,
                    grants: res.grants,
                },
            );
        }
        if !dbs.contains_key("default") {
            let default_res = DatabaseResource {
                seed: default_seed.to_owned(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            };
            let conn = open_isolated_db(
                scratch.path(),
                slot_idx,
                "default",
                &default_res,
                fixed_time,
                fixed_time_raw,
                timeout,
            )?;
            dbs.insert(
                "default".into(),
                MountedDb {
                    conn,
                    grants: default_res.grants,
                },
            );
        }
        Ok(Self {
            _scratch: scratch,
            dbs,
            fixed_time: fixed_time
                .zip(fixed_time_raw)
                .map(|(dt, raw)| (dt, raw.to_owned())),
            timeout,
            savepoint_depth: 0,
            pre_tx_backups: BTreeMap::new(),
        })
    }

    pub fn savepoint_begin(&mut self, name: &str) -> io::Result<()> {
        // When entering the outermost transaction across multiple DBs, snapshot each DB's
        // committed state so an unexpected mid-commit failure on DB #2+ can restore DB #1
        // cleanly with zero partial writes.
        if self.savepoint_depth == 0 && self.dbs.len() > 1 {
            let deadline = Instant::now() + self.timeout;
            let mut backups = BTreeMap::new();
            for (res_name, mounted) in &self.dbs {
                let mut mem =
                    Connection::open_in_memory().map_err(|_| error("door-db-operation-failed"))?;
                backup_connection(&mounted.conn, &mut mem, deadline)?;
                backups.insert(res_name.clone(), mem);
            }
            self.pre_tx_backups = backups;
        }
        let begin_sql = format!("SAVEPOINT {name}");
        let rollback_sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let mut started = Vec::with_capacity(self.dbs.len());
        for (res_name, mounted) in &self.dbs {
            if mounted.conn.execute_batch(&begin_sql).is_err() {
                for prev in started {
                    if let Some(m) = self.dbs.get(prev) {
                        let _ = m.conn.execute_batch(&rollback_sql);
                    }
                }
                if self.savepoint_depth == 0 {
                    self.pre_tx_backups.clear();
                }
                return Err(error("door-db-operation-failed"));
            }
            started.push(res_name.as_str());
        }
        self.savepoint_depth = self.savepoint_depth.saturating_add(1);
        Ok(())
    }

    pub fn savepoint_release(&mut self, name: &str) -> io::Result<()> {
        self.savepoint_release_with_hook(name, |_, _| Ok(()))
    }

    fn savepoint_release_with_hook<F>(
        &mut self,
        name: &str,
        mut before_release: F,
    ) -> io::Result<()>
    where
        F: FnMut(&str, &Connection) -> io::Result<()>,
    {
        let depth = self.savepoint_depth;
        let deadline = Instant::now() + self.timeout;
        // Before committing the outermost savepoint across multiple databases, validate
        // deferred foreign-key constraints on EVERY mounted DB under the shared deadline.
        // Any validation error or violation rolls back ALL mounted DBs cleanly.
        if depth == 1 {
            if let Err(err) = self.validate_deferred_foreign_keys(deadline) {
                let _ = self.savepoint_rollback(name);
                return Err(err);
            }
        }
        let release_sql = format!("RELEASE SAVEPOINT {name}");
        let rollback_sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let keys: Vec<String> = self.dbs.keys().cloned().collect();
        let mut released: Vec<String> = Vec::with_capacity(keys.len());

        for (idx, key) in keys.iter().enumerate() {
            let res = {
                let mounted = self.dbs.get(key).unwrap();
                before_release(key, &mounted.conn).and_then(|()| {
                    mounted
                        .conn
                        .execute_batch(&release_sql)
                        .map_err(|_| error("door-db-operation-failed"))
                })
            };
            if let Err(err) = res {
                // Roll back the failing DB and every not-yet-released DB.
                for rest_key in &keys[idx..] {
                    if let Some(m) = self.dbs.get(rest_key) {
                        let _ = m.conn.execute_batch(&rollback_sql);
                    }
                }
                // If an earlier DB already committed its outermost savepoint, restore its
                // exact pre-transaction snapshot so multi-DB commit remains atomic.
                if depth == 1 {
                    let restore_deadline = Instant::now() + self.timeout;
                    for rel_key in &released {
                        if let (Some(backup_conn), Some(mounted)) =
                            (self.pre_tx_backups.get(rel_key), self.dbs.get_mut(rel_key))
                        {
                            let _ =
                                backup_connection(backup_conn, &mut mounted.conn, restore_deadline);
                        }
                    }
                    self.pre_tx_backups.clear();
                }
                self.savepoint_depth = depth.saturating_sub(1);
                return Err(err);
            }
            released.push(key.clone());
        }
        if depth == 1 {
            self.pre_tx_backups.clear();
        }
        self.savepoint_depth = depth.saturating_sub(1);
        Ok(())
    }

    fn validate_deferred_foreign_keys(&self, deadline: Instant) -> io::Result<()> {
        for mounted in self.dbs.values() {
            let guard = SqlDeadlineGuard::start(&mounted.conn, deadline)?;
            let timed_out = guard.timed_out_flag();
            let fk_enabled: i64 = mounted
                .conn
                .pragma_query_value(None, "foreign_keys", |row| row.get(0))
                .map_err(|e| map_deadline_err(e, &timed_out))?;
            if guard.is_timed_out() {
                return Err(error("door-timeout"));
            }
            if fk_enabled != 0 {
                let mut fk_stmt = mounted
                    .conn
                    .prepare("PRAGMA foreign_key_check")
                    .map_err(|e| map_deadline_err(e, &timed_out))?;
                let mut rows = fk_stmt
                    .query([])
                    .map_err(|e| map_deadline_err(e, &timed_out))?;
                let has_violation = rows
                    .next()
                    .map_err(|e| map_deadline_err(e, &timed_out))?
                    .is_some();
                if guard.is_timed_out() {
                    return Err(error("door-timeout"));
                }
                if has_violation {
                    return Err(error("door-db-operation-failed"));
                }
            }
        }
        Ok(())
    }

    pub fn savepoint_rollback(&mut self, name: &str) -> io::Result<()> {
        let sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let mut first_err = None;
        for mounted in self.dbs.values() {
            if mounted.conn.execute_batch(&sql).is_err() && first_err.is_none() {
                first_err = Some(error("door-db-operation-failed"));
            }
        }
        self.savepoint_depth = self.savepoint_depth.saturating_sub(1);
        if self.savepoint_depth == 0 {
            self.pre_tx_backups.clear();
        }
        match first_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    pub fn snapshot_tables(&self) -> io::Result<TableSnapshots> {
        let deadline = Instant::now() + self.timeout;
        let mut out = BTreeMap::new();
        let mut remaining_rows = MAX_SNAPSHOT_ROWS;
        let mut remaining_tables = MAX_SNAPSHOT_TABLES;
        let mut used_bytes = 2usize; // outer "{}"
        for (resource, mounted) in &self.dbs {
            let res_meta = exact_text_json_len(resource).saturating_add(4); // "\"res\":{}"
            used_bytes = used_bytes.saturating_add(res_meta);
            if used_bytes > MAX_SNAPSHOT_BYTES {
                return Err(error("door-result-limit"));
            }
            let tables = snapshot_connection(
                &mounted.conn,
                deadline,
                &mut remaining_tables,
                &mut remaining_rows,
                &mut used_bytes,
            )?;
            out.insert(resource.clone(), tables);
        }
        Ok(out)
    }
}

pub(super) fn parse_fixed_time(raw: &str) -> io::Result<DateTime<Utc>> {
    let dt = DateTime::parse_from_rfc3339(raw).map_err(|_| error("door-invalid-setup"))?;
    if dt.offset().local_minus_utc() != 0 {
        return Err(error("door-invalid-setup"));
    }
    // Reject RFC 3339 leap seconds (:60) which JS Date.parse and SQLite both reject.
    if dt.nanosecond() >= 1_000_000_000 {
        return Err(error("door-invalid-setup"));
    }
    Ok(dt.with_timezone(&Utc))
}

fn is_now_literal(val: ValueRef<'_>) -> bool {
    matches!(
        val,
        ValueRef::Text(bytes)
            if std::str::from_utf8(bytes).is_ok_and(|s| s.trim().eq_ignore_ascii_case("now"))
    )
}

fn is_subsec_literal(val: ValueRef<'_>) -> bool {
    matches!(
        val,
        ValueRef::Text(bytes)
            if std::str::from_utf8(bytes).is_ok_and(|s| {
                let t = s.trim();
                t.eq_ignore_ascii_case("subsec") || t.eq_ignore_ascii_case("subsecond")
            })
    )
}

fn eval_helper_datetime(
    helper: &Mutex<Connection>,
    fn_name: &str,
    args: &[Sql],
) -> rusqlite::Result<Sql> {
    let placeholders = if args.is_empty() {
        String::new()
    } else {
        vec!["?"; args.len()].join(", ")
    };
    let sql = format!("SELECT {fn_name}({placeholders})");
    let guard = helper
        .lock()
        .map_err(|_| rusqlite::Error::UserFunctionError("clock helper poisoned".into()))?;
    let deadline = Instant::now() + CLOCK_HELPER_TIMEOUT;
    guard.progress_handler(1000, Some(move || Instant::now() >= deadline));
    let res = guard.query_row(&sql, rusqlite::params_from_iter(args.iter()), |row| {
        row.get::<_, Sql>(0)
    });
    guard.progress_handler(0, None::<fn() -> bool>);
    res
}

fn install_clock_functions(
    conn: &Connection,
    fixed_time: Option<(DateTime<Utc>, &str)>,
) -> io::Result<()> {
    let Some((dt, raw)) = fixed_time else {
        conn.create_scalar_function("clock_now", 0, FunctionFlags::SQLITE_UTF8, |_| {
            Ok(Utc::now().to_rfc3339())
        })
        .map_err(|_| error("door-db-operation-failed"))?;
        return Ok(());
    };

    let raw_owned = raw.to_owned();
    let fixed_datetime = dt.format("%Y-%m-%d %H:%M:%S").to_string();
    let fixed_date = dt.format("%Y-%m-%d").to_string();
    let fixed_time_only = dt.format("%H:%M:%S").to_string();
    let fixed_sql_ts = if dt.timestamp_subsec_nanos() == 0 {
        fixed_datetime.clone()
    } else {
        dt.format("%Y-%m-%d %H:%M:%S%.3f").to_string()
    };
    let helper = Arc::new(Mutex::new(
        Connection::open_in_memory().map_err(|_| error("door-db-operation-failed"))?,
    ));
    let flags = FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_DETERMINISTIC;

    conn.create_scalar_function("clock_now", 0, flags, move |_| Ok(raw_owned.clone()))
        .map_err(|_| error("door-db-operation-failed"))?;

    // Override SQLite's built-in 0-arg current_timestamp/current_date/current_time so
    // column DEFAULT CURRENT_TIMESTAMP and schema triggers in copied DBs also use fixed_time.
    {
        let ts = fixed_datetime;
        conn.create_scalar_function("current_timestamp", 0, flags, move |_| Ok(ts.clone()))
            .map_err(|_| error("door-db-operation-failed"))?;
    }
    {
        let d = fixed_date;
        conn.create_scalar_function("current_date", 0, flags, move |_| Ok(d.clone()))
            .map_err(|_| error("door-db-operation-failed"))?;
    }
    {
        let t = fixed_time_only;
        conn.create_scalar_function("current_time", 0, flags, move |_| Ok(t.clone()))
            .map_err(|_| error("door-db-operation-failed"))?;
    }

    for fn_name in ["date", "time", "datetime", "julianday", "unixepoch"] {
        let helper_ref = Arc::clone(&helper);
        let ts_ref = fixed_sql_ts.clone();
        conn.create_scalar_function(fn_name, -1, flags, move |ctx| {
            let n = ctx.len();
            if n > MAX_CLOCK_FN_ARGS {
                return Err(rusqlite::Error::UserFunctionError(
                    "too many arguments".into(),
                ));
            }
            let args: Vec<Sql> = if n == 0 {
                vec![Sql::Text(ts_ref.clone())]
            } else {
                let mut collected = Vec::with_capacity(n + 1);
                let first = ctx.get_raw(0);
                if is_now_literal(first) {
                    collected.push(Sql::Text(ts_ref.clone()));
                } else if is_subsec_literal(first) {
                    // SQLite interprets 'subsec'/'subsecond' in time-value position as implicit 'now'.
                    collected.push(Sql::Text(ts_ref.clone()));
                    collected.push(Sql::from(first));
                } else {
                    collected.push(Sql::from(first));
                }
                for idx in 1..n {
                    collected.push(Sql::from(ctx.get_raw(idx)));
                }
                collected
            };
            eval_helper_datetime(&helper_ref, fn_name, &args)
        })
        .map_err(|_| error("door-db-operation-failed"))?;
    }

    {
        let helper_ref = Arc::clone(&helper);
        let ts_ref = fixed_sql_ts.clone();
        conn.create_scalar_function("strftime", -1, flags, move |ctx| {
            let n = ctx.len();
            if n > MAX_CLOCK_FN_ARGS {
                return Err(rusqlite::Error::UserFunctionError(
                    "too many arguments".into(),
                ));
            }
            let args: Vec<Sql> = if n == 0 {
                vec![]
            } else if n == 1 {
                vec![Sql::from(ctx.get_raw(0)), Sql::Text(ts_ref.clone())]
            } else {
                let mut collected = Vec::with_capacity(n + 1);
                collected.push(Sql::from(ctx.get_raw(0)));
                let time_arg = ctx.get_raw(1);
                if is_now_literal(time_arg) {
                    collected.push(Sql::Text(ts_ref.clone()));
                } else if is_subsec_literal(time_arg) {
                    collected.push(Sql::Text(ts_ref.clone()));
                    collected.push(Sql::from(time_arg));
                } else {
                    collected.push(Sql::from(time_arg));
                }
                for idx in 2..n {
                    collected.push(Sql::from(ctx.get_raw(idx)));
                }
                collected
            };
            eval_helper_datetime(&helper_ref, "strftime", &args)
        })
        .map_err(|_| error("door-db-operation-failed"))?;
    }

    {
        let helper_ref = Arc::clone(&helper);
        let ts_ref = fixed_sql_ts;
        conn.create_scalar_function("timediff", 2, flags, move |ctx| {
            let args: Vec<Sql> = (0..2)
                .map(|idx| {
                    let raw_val = ctx.get_raw(idx);
                    if is_now_literal(raw_val) || is_subsec_literal(raw_val) {
                        Sql::Text(ts_ref.clone())
                    } else {
                        Sql::from(raw_val)
                    }
                })
                .collect();
            eval_helper_datetime(&helper_ref, "timediff", &args)
        })
        .map_err(|_| error("door-db-operation-failed"))?;
    }

    Ok(())
}

fn open_isolated_db(
    scratch: &Path,
    slot_idx: usize,
    name: &str,
    res: &DatabaseResource,
    fixed_time: Option<DateTime<Utc>>,
    fixed_time_raw: Option<&str>,
    timeout: Duration,
) -> io::Result<Connection> {
    let deadline = Instant::now() + timeout;
    let mut conn = if let Some(source) = &res.source_path {
        let dest = scratch.join(scratch_db_filename(slot_idx, name));
        // Use SQLite's online Backup API through a read-only source connection so committed
        // uncheckpointed WAL pages are snapshotted consistently without mutating the source.
        let src_conn = Connection::open_with_flags(
            source,
            OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )
        .map_err(|_| error("door-db-operation-failed"))?;
        let mut dst_conn =
            Connection::open(&dest).map_err(|_| error("door-db-operation-failed"))?;
        backup_connection(&src_conn, &mut dst_conn, deadline)?;
        dst_conn
    } else {
        Connection::open_in_memory().map_err(|_| error("door-db-operation-failed"))?
    };
    install_clock_functions(&conn, fixed_time.zip(fixed_time_raw))?;
    if !res.seed.trim().is_empty() {
        let seed_sql = match (fixed_time, fixed_time_raw) {
            (Some(dt), Some(raw)) => rewrite_sql_clock(&res.seed, dt, raw),
            _ => res.seed.clone(),
        };
        let guard = SqlDeadlineGuard::start(&conn, deadline)?;
        let timed_out = guard.timed_out_flag();
        conn.execute_batch(&seed_sql)
            .map_err(|e| map_deadline_err(e, &timed_out))?;
        if guard.is_timed_out() {
            return Err(error("door-timeout"));
        }
    }
    // Bound string/BLOB length AND both main and temp DB page counts so runaway queries or
    // RETURNING/CTE temp materializations fail closed instead of exhausting host memory.
    conn.set_limit(Limit::SQLITE_LIMIT_LENGTH, MAX_SQL_RESULT_BYTES as i32);
    let current_pages: i64 = conn
        .pragma_query_value(None, "page_count", |row| row.get(0))
        .unwrap_or(0);
    let max_pages = current_pages
        .saturating_add(MAX_EXTRA_DB_PAGES)
        .max(MAX_EXTRA_DB_PAGES);
    let _ = conn.execute_batch(&format!(
        "PRAGMA max_page_count = {max_pages}; PRAGMA temp.max_page_count = {MAX_TEMP_DB_PAGES};"
    ));
    let _ = &mut conn;
    Ok(conn)
}

pub(super) fn invalid_action() -> io::Error {
    error("door-invalid-action")
}

pub(super) fn identifier(s: &str) -> io::Result<&str> {
    if s.is_empty()
        || s.len() > 128
        || matches!(s, "constructor" | "prototype" | "__proto__")
        || !s.starts_with(|c: char| c.is_ascii_alphanumeric())
        || !s
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
    {
        return Err(invalid_action());
    }
    Ok(s)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SqlToken {
    Word(String),
    SingleQuoted(String),
    Punct(char),
    Other(String),
}

fn tokenize_sql(sql: &str) -> io::Result<Vec<SqlToken>> {
    let bytes = sql.as_bytes();
    let mut i = 0;
    let mut tokens = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment --
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment /* ... */
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(invalid_action());
            }
            continue;
        }
        // Single-quoted string literal
        if b == b'\'' {
            let start = i;
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\'' {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                        i += 2;
                        continue;
                    }
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(invalid_action());
            }
            tokens.push(SqlToken::SingleQuoted(sql[start..i].to_owned()));
            continue;
        }
        // Quoted identifiers: "...", `...`, [...]
        if b == b'"' || b == b'`' || b == b'[' {
            let close = if b == b'[' { b']' } else { b };
            let start = i;
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == close {
                    if close != b']' && i + 1 < bytes.len() && bytes[i + 1] == close {
                        i += 2;
                        continue;
                    }
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(invalid_action());
            }
            tokens.push(SqlToken::Other(sql[start..i].to_owned()));
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(SqlToken::Word(sql[start..i].to_owned()));
            continue;
        }
        if matches!(b, b';' | b'(' | b')' | b',') {
            tokens.push(SqlToken::Punct(b as char));
            i += 1;
            continue;
        }
        let ch = sql[i..].chars().next().unwrap();
        tokens.push(SqlToken::Other(ch.to_string()));
        i += ch.len_utf8();
    }
    Ok(tokens)
}

fn skip_balanced_parens(tokens: &[SqlToken], mut idx: usize) -> io::Result<usize> {
    if tokens.get(idx) != Some(&SqlToken::Punct('(')) {
        return Err(invalid_action());
    }
    let mut depth = 0usize;
    while idx < tokens.len() {
        match tokens[idx] {
            SqlToken::Punct('(') => depth += 1,
            SqlToken::Punct(')') => {
                depth -= 1;
                if depth == 0 {
                    return Ok(idx + 1);
                }
            }
            _ => {}
        }
        idx += 1;
    }
    Err(invalid_action())
}

pub fn classify_single_sql(sql: &str) -> io::Result<SqlKind> {
    if sql.is_empty() || sql.len() > 32 * 1024 || sql.contains('\0') {
        return Err(invalid_action());
    }
    let tokens = tokenize_sql(sql)?;
    if tokens.is_empty() {
        return Err(invalid_action());
    }
    // Reject multi-statement SQL: semicolon is only allowed as the final token.
    for (idx, tok) in tokens.iter().enumerate() {
        if *tok == SqlToken::Punct(';') && idx + 1 < tokens.len() {
            return Err(invalid_action());
        }
    }
    let first = match &tokens[0] {
        SqlToken::Word(w) => w.to_ascii_uppercase(),
        _ => return Err(invalid_action()),
    };
    match first.as_str() {
        "SELECT" | "VALUES" => Ok(SqlKind::Read),
        "INSERT" | "UPDATE" | "DELETE" | "REPLACE" | "CREATE" | "ALTER" | "DROP" => {
            Ok(SqlKind::Write)
        }
        "WITH" => {
            let mut idx = 1;
            if matches!(
                tokens.get(idx),
                Some(SqlToken::Word(w)) if w.eq_ignore_ascii_case("RECURSIVE")
            ) {
                idx += 1;
            }
            loop {
                match tokens.get(idx) {
                    Some(SqlToken::Word(_) | SqlToken::Other(_)) => idx += 1,
                    _ => return Err(invalid_action()),
                }
                if tokens.get(idx) == Some(&SqlToken::Punct('(')) {
                    idx = skip_balanced_parens(&tokens, idx)?;
                }
                match tokens.get(idx) {
                    Some(SqlToken::Word(w)) if w.eq_ignore_ascii_case("AS") => idx += 1,
                    _ => return Err(invalid_action()),
                }
                if matches!(
                    tokens.get(idx),
                    Some(SqlToken::Word(w)) if w.eq_ignore_ascii_case("NOT")
                ) {
                    idx += 1;
                }
                if matches!(
                    tokens.get(idx),
                    Some(SqlToken::Word(w)) if w.eq_ignore_ascii_case("MATERIALIZED")
                ) {
                    idx += 1;
                }
                idx = skip_balanced_parens(&tokens, idx)?;
                if tokens.get(idx) == Some(&SqlToken::Punct(',')) {
                    idx += 1;
                    continue;
                }
                break;
            }
            match tokens.get(idx) {
                Some(SqlToken::Word(w)) => match w.to_ascii_uppercase().as_str() {
                    "SELECT" | "VALUES" => Ok(SqlKind::Read),
                    "INSERT" | "UPDATE" | "DELETE" | "REPLACE" => Ok(SqlKind::Write),
                    _ => Err(invalid_action()),
                },
                _ => Err(invalid_action()),
            }
        }
        // Block administrative, transaction-control, and attach/escape statements.
        _ => Err(invalid_action()),
    }
}

pub(super) fn rewrite_sql_clock(sql: &str, dt: DateTime<Utc>, _raw_iso: &str) -> String {
    let datetime_lit = format!("'{}'", dt.format("%Y-%m-%d %H:%M:%S"));
    let date_lit = format!("'{}'", dt.format("%Y-%m-%d"));
    let time_lit = format!("'{}'", dt.format("%H:%M:%S"));

    let bytes = sql.as_bytes();
    let mut out = String::with_capacity(sql.len() + 32);
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        // Preserve comments verbatim
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            let start = i;
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&sql[start..i]);
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start = i;
            i += 2;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    break;
                }
                i += 1;
            }
            out.push_str(&sql[start..i]);
            continue;
        }
        // Preserve single-quoted string literals verbatim
        if b == b'\'' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\'' {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                        i += 2;
                        continue;
                    }
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&sql[start..i]);
            continue;
        }
        // Preserve quoted identifiers verbatim
        if b == b'"' || b == b'`' || b == b'[' {
            let close = if b == b'[' { b']' } else { b };
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == close {
                    if close != b']' && i + 1 < bytes.len() && bytes[i + 1] == close {
                        i += 2;
                        continue;
                    }
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push_str(&sql[start..i]);
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &sql[start..i];
            match word.to_ascii_uppercase().as_str() {
                "CURRENT_TIMESTAMP" => out.push_str(&datetime_lit),
                "CURRENT_DATE" => out.push_str(&date_lit),
                "CURRENT_TIME" => out.push_str(&time_lit),
                _ => out.push_str(word),
            }
            continue;
        }
        let ch = sql[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn exact_blob_json_len(b: &[u8]) -> usize {
    if b.is_empty() {
        return 2;
    }
    let mut total = 2usize.saturating_add(b.len() - 1);
    for &byte in b {
        total = total.saturating_add(if byte >= 100 {
            3
        } else if byte >= 10 {
            2
        } else {
            1
        });
    }
    total
}

fn exact_text_json_len(s: &str) -> usize {
    let mut total = 2usize;
    for &b in s.as_bytes() {
        total = total.saturating_add(match b {
            b'"' | b'\\' | b'\x08' | b'\x0c' | b'\n' | b'\r' | b'\t' => 2,
            0..=0x1f => 6,
            _ => 1,
        });
    }
    total
}

fn bounded_cell_to_json(
    cell: ValueRef<'_>,
    col_name: &str,
    running_bytes: &mut usize,
    max_bytes: usize,
) -> io::Result<Value> {
    let overhead = exact_text_json_len(col_name).saturating_add(2); // "col": + comma
    match cell {
        ValueRef::Null => {
            *running_bytes = running_bytes.saturating_add(overhead + 4);
            if *running_bytes > max_bytes {
                return Err(error("door-result-limit"));
            }
            Ok(Value::Null)
        }
        ValueRef::Integer(n) => {
            *running_bytes = running_bytes.saturating_add(overhead + 20);
            if *running_bytes > max_bytes {
                return Err(error("door-result-limit"));
            }
            Ok(json!(n))
        }
        ValueRef::Real(n) => {
            *running_bytes = running_bytes.saturating_add(overhead + 24);
            if *running_bytes > max_bytes {
                return Err(error("door-result-limit"));
            }
            Ok(json!(n))
        }
        ValueRef::Text(s) => {
            if s.len() > max_bytes {
                return Err(error("door-result-limit"));
            }
            let text = std::str::from_utf8(s).map_err(|_| invalid_action())?;
            let cell_len = exact_text_json_len(text);
            *running_bytes = running_bytes.saturating_add(overhead.saturating_add(cell_len));
            if *running_bytes > max_bytes {
                return Err(error("door-result-limit"));
            }
            Ok(json!(text))
        }
        ValueRef::Blob(b) => {
            // Even single-digit bytes expand to at least 2 bytes each ("0,") in JSON arrays.
            if b.len() > max_bytes / 2 {
                return Err(error("door-result-limit"));
            }
            let cell_len = exact_blob_json_len(b);
            *running_bytes = running_bytes.saturating_add(overhead.saturating_add(cell_len));
            if *running_bytes > max_bytes {
                return Err(error("door-result-limit"));
            }
            Ok(json!(b))
        }
    }
}

struct AuthorizerGuard<'a>(&'a Connection);
impl Drop for AuthorizerGuard<'_> {
    fn drop(&mut self) {
        self.0
            .authorizer(None::<fn(AuthContext<'_>) -> Authorization>);
    }
}

pub(super) struct SqlExecOptions<'a> {
    pub fixed_time: Option<&'a (DateTime<Utc>, String)>,
    pub grants: DbGrants,
    pub enforce_single_stmt: bool,
    pub local_query: bool,
    pub timeout: Duration,
}

pub(super) fn execute_sql(
    db: &Connection,
    sql: &str,
    params: &Value,
    opts: SqlExecOptions<'_>,
) -> io::Result<SqlExecution> {
    let SqlExecOptions {
        fixed_time,
        grants,
        enforce_single_stmt,
        local_query,
        timeout,
    } = opts;
    if !params.is_array() && !params.is_object() {
        return Err(invalid_action());
    }
    if !grants.read && !grants.write {
        return Err(error("door-sql-grant-denied"));
    }
    if timeout.is_zero() {
        return Err(error("door-timeout"));
    }
    let provisional_kind = if enforce_single_stmt {
        let kind = classify_single_sql(sql)?;
        match kind {
            SqlKind::Read if !grants.read => return Err(error("door-sql-grant-denied")),
            SqlKind::Write if !grants.write => return Err(error("door-sql-grant-denied")),
            _ => {}
        }
        Some(kind)
    } else {
        None
    };
    let effective_sql = match fixed_time {
        Some((dt, raw)) => rewrite_sql_clock(sql, *dt, raw),
        None => sql.to_owned(),
    };

    let denied_admin = Arc::new(AtomicBool::new(false));
    let denied_grant = Arc::new(AtomicBool::new(false));
    {
        let admin_flag = Arc::clone(&denied_admin);
        let grant_flag = Arc::clone(&denied_grant);
        let allow_write = grants.write;
        db.authorizer(Some(move |ctx: AuthContext<'_>| match ctx.action {
            AuthAction::Attach { .. }
            | AuthAction::Detach { .. }
            | AuthAction::Pragma { .. }
            | AuthAction::Transaction { .. }
            | AuthAction::Savepoint { .. }
            | AuthAction::CreateVtable { .. }
            | AuthAction::DropVtable { .. }
            | AuthAction::Analyze { .. }
            | AuthAction::Reindex { .. }
            | AuthAction::Unknown { .. } => {
                admin_flag.store(true, Ordering::Release);
                Authorization::Deny
            }
            AuthAction::Function { function_name }
                if function_name.eq_ignore_ascii_case("load_extension") =>
            {
                admin_flag.store(true, Ordering::Release);
                Authorization::Deny
            }
            AuthAction::Insert { .. }
            | AuthAction::Update { .. }
            | AuthAction::Delete { .. }
            | AuthAction::CreateTable { .. }
            | AuthAction::CreateTempTable { .. }
            | AuthAction::CreateIndex { .. }
            | AuthAction::CreateTempIndex { .. }
            | AuthAction::CreateView { .. }
            | AuthAction::CreateTempView { .. }
            | AuthAction::CreateTrigger { .. }
            | AuthAction::CreateTempTrigger { .. }
            | AuthAction::DropTable { .. }
            | AuthAction::DropTempTable { .. }
            | AuthAction::DropIndex { .. }
            | AuthAction::DropTempIndex { .. }
            | AuthAction::DropView { .. }
            | AuthAction::DropTempView { .. }
            | AuthAction::DropTrigger { .. }
            | AuthAction::DropTempTrigger { .. }
            | AuthAction::AlterTable { .. } => {
                if allow_write {
                    Authorization::Allow
                } else {
                    grant_flag.store(true, Ordering::Release);
                    Authorization::Deny
                }
            }
            AuthAction::Select
            | AuthAction::Read { .. }
            | AuthAction::Recursive
            | AuthAction::Function { .. } => Authorization::Allow,
            _ => {
                admin_flag.store(true, Ordering::Release);
                Authorization::Deny
            }
        }));
    }
    let _auth_guard = AuthorizerGuard(db);

    let deadline = Instant::now() + timeout;
    let deadline_guard = SqlDeadlineGuard::start(db, deadline)?;
    let timed_out = deadline_guard.timed_out_flag();

    let map_sql_err = |err: rusqlite::Error| {
        if timed_out.load(Ordering::Acquire)
            || matches!(
                err,
                rusqlite::Error::SqliteFailure(
                    rusqlite::ffi::Error {
                        code: rusqlite::ErrorCode::OperationInterrupted,
                        ..
                    },
                    _
                )
            )
        {
            error("door-timeout")
        } else if matches!(
            err,
            rusqlite::Error::SqliteFailure(
                rusqlite::ffi::Error {
                    code: rusqlite::ErrorCode::TooBig | rusqlite::ErrorCode::DiskFull,
                    ..
                },
                _
            )
        ) {
            error("door-result-limit")
        } else if denied_admin.load(Ordering::Acquire) {
            error("door-invalid-action")
        } else if denied_grant.load(Ordering::Acquire) {
            error("door-sql-grant-denied")
        } else {
            error("door-db-operation-failed")
        }
    };

    if deadline_guard.is_timed_out() {
        return Err(error("door-timeout"));
    }

    let mut stmt = db.prepare(&effective_sql).map_err(&map_sql_err)?;
    let is_write = !stmt.readonly();
    let returns_rows = stmt.column_count() > 0;
    let kind = if is_write {
        SqlKind::Write
    } else {
        provisional_kind.unwrap_or(SqlKind::Read)
    };
    match kind {
        SqlKind::Read if !grants.read => return Err(error("door-sql-grant-denied")),
        SqlKind::Write if !grants.write => return Err(error("door-sql-grant-denied")),
        _ => {}
    }
    // A write-only grant must not return columns/rows (e.g. INSERT/UPDATE/DELETE ... RETURNING).
    if returns_rows && !grants.read {
        return Err(error("door-sql-grant-denied"));
    }

    let count = stmt.parameter_count();
    let supplied = params
        .as_array()
        .map_or_else(|| params.as_object().unwrap().len(), Vec::len);
    if count != supplied {
        return Err(invalid_action());
    }
    for i in 1..=count {
        let param = if params.is_array() {
            &params[i - 1]
        } else {
            let name = stmt.parameter_name(i).ok_or_else(invalid_action)?;
            params
                .get(name)
                .or_else(|| params.get(&name[1..]))
                .ok_or_else(invalid_action)?
        };
        let value = match param {
            Value::Null => Sql::Null,
            Value::Bool(b) => Sql::Integer((*b).into()),
            Value::String(s) => Sql::Text(s.clone()),
            Value::Number(n) if n.is_i64() => Sql::Integer(n.as_i64().unwrap()),
            Value::Number(n) if n.is_f64() => Sql::Real(n.as_f64().unwrap()),
            _ => return Err(invalid_action()),
        };
        stmt.raw_bind_parameter(i, value).map_err(&map_sql_err)?;
    }

    if deadline_guard.is_timed_out() {
        return Err(error("door-timeout"));
    }

    if !returns_rows {
        let affected = stmt.raw_execute().map_err(&map_sql_err)?;
        if deadline_guard.is_timed_out() {
            return Err(error("door-timeout"));
        }
        let wire_value = if local_query {
            json!({"rows": [], "rowCount": 0, "affectedRows": affected})
        } else {
            json!({"affectedRows": affected})
        };
        return Ok(SqlExecution {
            rows: vec![],
            affected_rows: Some(affected),
            wire_value,
        });
    }

    let names: Vec<_> = stmt.column_names().into_iter().map(String::from).collect();
    let mut result = vec![];
    let mut approx_bytes: usize = 64;
    {
        let mut rows = stmt.raw_query();
        while let Some(row) = rows.next().map_err(&map_sql_err)? {
            if deadline_guard.is_timed_out() {
                return Err(error("door-timeout"));
            }
            if result.len() >= MAX_SQL_ROWS {
                return Err(error("door-result-limit"));
            }
            approx_bytes = approx_bytes.saturating_add(3); // "{},"
            if approx_bytes > MAX_SQL_RESULT_BYTES {
                return Err(error("door-result-limit"));
            }
            let mut item = serde_json::Map::new();
            for (i, name) in names.iter().enumerate() {
                let cell = row.get_ref(i).map_err(&map_sql_err)?;
                let val =
                    bounded_cell_to_json(cell, name, &mut approx_bytes, MAX_SQL_RESULT_BYTES)?;
                item.insert(name.clone(), val);
            }
            result.push(Value::Object(item));
        }
    }
    if deadline_guard.is_timed_out() {
        return Err(error("door-timeout"));
    }
    let row_count = result.len();
    let affected_rows = is_write.then(|| db.changes() as usize);
    let wire_value = if local_query {
        json!({"rows": result.clone(), "rowCount": row_count, "affectedRows": affected_rows.unwrap_or(0)})
    } else {
        Value::Array(result.clone())
    };
    Ok(SqlExecution {
        rows: result,
        affected_rows,
        wire_value,
    })
}

fn snapshot_connection(
    conn: &Connection,
    deadline: Instant,
    remaining_tables: &mut usize,
    remaining_rows: &mut usize,
    used_bytes: &mut usize,
) -> io::Result<BTreeMap<String, Vec<Value>>> {
    let guard = SqlDeadlineGuard::start(conn, deadline)?;
    let timed_out = guard.timed_out_flag();
    let mut tables = BTreeMap::new();
    // Use GLOB 'sqlite_*' (literal underscore) instead of LIKE 'sqlite_%' (wildcard underscore)
    // and query main.sqlite_master explicitly.
    let table_limit = remaining_tables.saturating_add(1);
    let list_sql = format!(
        "SELECT name FROM main.sqlite_master WHERE type = 'table' AND name NOT GLOB 'sqlite_*' ORDER BY name LIMIT {table_limit}"
    );
    let mut list_stmt = conn
        .prepare(&list_sql)
        .map_err(|e| map_deadline_err(e, &timed_out))?;
    let mut name_rows = list_stmt
        .query([])
        .map_err(|e| map_deadline_err(e, &timed_out))?;
    let mut table_names = Vec::new();
    while let Some(row) = name_rows
        .next()
        .map_err(|e| map_deadline_err(e, &timed_out))?
    {
        if guard.is_timed_out() {
            return Err(error("door-timeout"));
        }
        if *remaining_tables == 0 {
            return Err(error("door-result-limit"));
        }
        *remaining_tables -= 1;
        let name: String = row.get(0).map_err(|e| map_deadline_err(e, &timed_out))?;
        let table_meta = exact_text_json_len(&name).saturating_add(4); // "\"tbl\":[],"
        *used_bytes = used_bytes.saturating_add(table_meta);
        if *used_bytes > MAX_SNAPSHOT_BYTES {
            return Err(error("door-result-limit"));
        }
        table_names.push(name);
    }
    drop(name_rows);
    drop(list_stmt);

    for table in table_names {
        if guard.is_timed_out() {
            return Err(error("door-timeout"));
        }
        let escaped = table.replace('"', "\"\"");
        let limit = remaining_rows.saturating_add(1);
        // Schema-qualify with main."..." so temporary tables cannot shadow main tables.
        let ordered_sql = format!(r#"SELECT * FROM main."{escaped}" ORDER BY rowid LIMIT {limit}"#);
        let fallback_sql = format!(r#"SELECT * FROM main."{escaped}" LIMIT {limit}"#);
        let mut stmt = match conn.prepare(&ordered_sql) {
            Ok(s) => s,
            Err(_) => conn
                .prepare(&fallback_sql)
                .map_err(|e| map_deadline_err(e, &timed_out))?,
        };
        let col_names: Vec<String> = stmt.column_names().into_iter().map(String::from).collect();
        let mut rows = stmt
            .query([])
            .map_err(|e| map_deadline_err(e, &timed_out))?;
        let mut items = Vec::new();
        while let Some(row) = rows.next().map_err(|e| map_deadline_err(e, &timed_out))? {
            if guard.is_timed_out() {
                return Err(error("door-timeout"));
            }
            if *remaining_rows == 0 {
                return Err(error("door-result-limit"));
            }
            *remaining_rows -= 1;
            *used_bytes = used_bytes.saturating_add(3); // "{},"
            if *used_bytes > MAX_SNAPSHOT_BYTES {
                return Err(error("door-result-limit"));
            }
            let mut obj = serde_json::Map::new();
            for (i, col) in col_names.iter().enumerate() {
                let cell = row
                    .get_ref(i)
                    .map_err(|e| map_deadline_err(e, &timed_out))?;
                let val = bounded_cell_to_json(cell, col, used_bytes, MAX_SNAPSHOT_BYTES)?;
                obj.insert(col.clone(), val);
            }
            items.push(Value::Object(obj));
        }
        tables.insert(table, items);
    }
    if guard.is_timed_out() {
        return Err(error("door-timeout"));
    }
    Ok(tables)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fault_injected_second_db_commit_failure_restores_first_db_atomically() {
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let resources = BTreeMap::from([
            (
                "db1".into(),
                DatabaseResource {
                    seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, v TEXT NOT NULL);
                           INSERT INTO items (id, v) VALUES (1, 'initial');"
                        .into(),
                    source_path: None,
                    grants: rw,
                },
            ),
            (
                "db2".into(),
                DatabaseResource {
                    seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, v TEXT NOT NULL);".into(),
                    source_path: None,
                    grants: rw,
                },
            ),
        ]);
        let mut pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();
        pool.savepoint_begin("pdd_turn").unwrap();
        pool.dbs["db1"]
            .conn
            .execute("INSERT INTO items (id, v) VALUES (2, 'partial')", [])
            .unwrap();
        pool.dbs["db2"]
            .conn
            .execute("INSERT INTO items (id, v) VALUES (2, 'boom')", [])
            .unwrap();

        // Simulate an I/O/commit failure on db2 AFTER db1 has already released its outermost savepoint.
        let err = pool
            .savepoint_release_with_hook("pdd_turn", |name, _| {
                if name == "db2" {
                    Err(error("door-db-operation-failed"))
                } else {
                    Ok(())
                }
            })
            .unwrap_err();
        assert_eq!(err.to_string(), "door-db-operation-failed");
        assert_eq!(pool.savepoint_depth, 0);

        let snap = pool.snapshot_tables().unwrap();
        assert_eq!(
            snap["db1"]["items"],
            vec![json!({"id": 1, "v": "initial"})],
            "db1 must be atomically restored to its pre-transaction state"
        );
        assert_eq!(snap["db2"]["items"], Vec::<Value>::new());
    }

    #[test]
    fn direct_sql_watchdog_interrupts_slow_query_and_zero_timeout() {
        let conn = Connection::open_in_memory().unwrap();
        let rw = DbGrants {
            read: true,
            write: true,
        };

        // Zero-duration timeout immediately fails inside execute_sql on a fast query.
        let zero_err = execute_sql(
            &conn,
            "SELECT 1",
            &json!([]),
            SqlExecOptions {
                fixed_time: None,
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::ZERO,
            },
        )
        .err()
        .unwrap();
        assert_eq!(zero_err.to_string(), "door-timeout");

        // Slow recursive query is interrupted directly by the SQL watchdog/progress handler.
        let started = Instant::now();
        let slow_err = execute_sql(
            &conn,
            "WITH RECURSIVE t(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM t WHERE x < 50000000) SELECT COUNT(*) FROM t",
            &json!([]),
            SqlExecOptions {
                fixed_time: None,
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_millis(50),
            },
        )
        .err()
        .unwrap();
        assert_eq!(slow_err.to_string(), "door-timeout");
        assert!(started.elapsed() < Duration::from_secs(2));
    }

    #[test]
    fn snapshot_includes_sqlitefoo_and_ignores_temp_table_shadowing() {
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let resources = BTreeMap::from([(
            "app".into(),
            DatabaseResource {
                seed: "CREATE TABLE sqlitefoo (id INTEGER PRIMARY KEY, name TEXT);
                       INSERT INTO sqlitefoo VALUES (1, 'real');
                       CREATE TEMP TABLE sqlitefoo (id INTEGER PRIMARY KEY, name TEXT);
                       INSERT INTO temp.sqlitefoo VALUES (99, 'shadow');"
                    .into(),
                source_path: None,
                grants: rw,
            },
        )]);
        let pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();
        let snap = pool.snapshot_tables().unwrap();
        assert_eq!(
            snap["app"]["sqlitefoo"],
            vec![json!({"id": 1, "name": "real"})],
            "sqlitefoo must be snapshotted from main schema, not excluded by LIKE wildcard or shadowed by TEMP"
        );
    }
}

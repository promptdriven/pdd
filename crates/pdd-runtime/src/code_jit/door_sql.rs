// Prompt: prompts/cli/code-space-jit.prompt.md

use super::executor::error;
use chrono::{DateTime, Timelike, Utc};
use rusqlite::{
    backup::{Backup, StepResult},
    functions::FunctionFlags,
    hooks::{Action, AuthAction, AuthContext, Authorization},
    limits::Limit,
    types::{Value as Sql, ValueRef},
    Connection, OpenFlags,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    os::raw::c_int,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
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
const MAX_TEMP_DB_PAGES: i64 = 1_024; // ~4 MiB cap on temp B-tree materialization
const MAX_SQL_WORKING_BYTES: usize = 8 * 1024 * 1024;
const MAX_RETURNING_WORKING_BYTES: usize = 4 * 1024 * 1024;
const MAX_FK_CHECK_ROWS: usize = 10_000;
const MAX_FK_CHECK_BYTES: usize = 1024 * 1024;
const CLOCK_HELPER_TIMEOUT: Duration = Duration::from_secs(2);

#[cfg(test)]
thread_local! {
    static LAST_SQL_MEM_LIMIT_HIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static LAST_SQL_ROWS_FETCHED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static LAST_SQL_PEAK_MEM_DELTA: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

type FkViolation = (Arc<str>, Option<i64>, Arc<str>, i64, [u8; 32]);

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UserTxKind {
    Transaction,
    Savepoint,
}

#[derive(Clone, Debug)]
struct UserTxFrame {
    host_depth: usize,
    kind: UserTxKind,
    user_name: Option<String>,
    sqlite_sp: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TxControl {
    Begin,
    Commit,
    Rollback,
    Savepoint(String),
    Release(String),
    RollbackTo(String),
}

pub(super) struct MountedDb {
    pub conn: Connection,
    pub path: PathBuf,
    pub grants: DbGrants,
    pub active_deadline: Arc<Mutex<Option<Instant>>>,
    pub preexisting_fk_clean: bool,
    user_tx_stack: Vec<UserTxFrame>,
    user_tx_seq: u64,
}

pub(super) struct DbPool {
    pub dbs: BTreeMap<String, MountedDb>,
    timeout: Duration,
    savepoint_depth: usize,
    dirty_dbs: BTreeSet<String>,
    pre_tx_fk_violations: BTreeMap<String, BTreeMap<FkViolation, usize>>,
    poisoned: bool,
    // Declare TempDir LAST so Rust drops all SQLite connections before removing scratch files
    // (critical on Windows where open file handles block directory cleanup).
    scratch: TempDir,
}

#[derive(Debug)]
pub(super) struct SqlExecution {
    pub columns: Vec<String>,
    pub rows: Vec<Value>,
    pub affected_rows: Option<usize>,
    pub wire_value: Value,
    pub did_write: bool,
}

/// Collision-free, case-insensitive-filesystem-safe scratch filename for a mounted DB copy.
pub fn scratch_db_filename(slot_idx: usize, resource_name: &str) -> String {
    let digest = hex::encode(Sha256::digest(resource_name.as_bytes()));
    format!("db-{slot_idx:04}-{}.sqlite", &digest[..16])
}

struct BusyTimeoutGuard<'a>(&'a Connection);
impl Drop for BusyTimeoutGuard<'_> {
    fn drop(&mut self) {
        let _ = self.0.busy_timeout(Duration::from_secs(5));
    }
}

fn backup_connection(src: &Connection, dst: &mut Connection, deadline: Instant) -> io::Result<()> {
    if Instant::now() >= deadline {
        return Err(error("door-timeout"));
    }
    // Clear SQLite's default 5s busy timeout on both ends so `backup.step()` returns
    // `Busy`/`Locked` immediately and our retry loop enforces the exact remaining deadline.
    let _ = src.busy_timeout(Duration::ZERO);
    let _src_guard = BusyTimeoutGuard(src);
    let _ = dst.busy_timeout(Duration::ZERO);
    let res = (|| -> io::Result<()> {
        let backup = Backup::new(src, dst).map_err(|_| {
            if Instant::now() >= deadline {
                error("door-timeout")
            } else {
                error("door-db-operation-failed")
            }
        })?;
        loop {
            let now = Instant::now();
            if now >= deadline {
                return Err(error("door-timeout"));
            }
            match backup.step(100) {
                Ok(StepResult::Done) => {
                    if Instant::now() >= deadline {
                        return Err(error("door-timeout"));
                    }
                    return Ok(());
                }
                Ok(StepResult::More) => {}
                Ok(StepResult::Busy | StepResult::Locked) => {
                    let rem = deadline.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        return Err(error("door-timeout"));
                    }
                    thread::sleep(Duration::from_millis(5).min(rem));
                }
                Ok(_) => {}
                Err(_) => {
                    if Instant::now() >= deadline {
                        return Err(error("door-timeout"));
                    }
                    return Err(error("door-db-operation-failed"));
                }
            }
        }
    })();
    let _ = dst.busy_timeout(Duration::from_secs(5));
    res
}

fn deferred_fk_count(conn: &Connection) -> io::Result<i32> {
    let mut current: c_int = 0;
    let mut highwater: c_int = 0;
    let rc = unsafe {
        rusqlite::ffi::sqlite3_db_status(
            conn.handle(),
            rusqlite::ffi::SQLITE_DBSTATUS_DEFERRED_FKS,
            &mut current,
            &mut highwater,
            0,
        )
    };
    if rc != rusqlite::ffi::SQLITE_OK {
        return Err(error("door-db-operation-failed"));
    }
    Ok(current)
}

fn db_status_raw(raw: *mut rusqlite::ffi::sqlite3, op: c_int, reset: c_int) -> usize {
    let mut current: c_int = 0;
    let mut highwater: c_int = 0;
    let rc =
        unsafe { rusqlite::ffi::sqlite3_db_status(raw, op, &mut current, &mut highwater, reset) };
    if rc == rusqlite::ffi::SQLITE_OK && current > 0 {
        current as usize
    } else {
        0
    }
}

fn has_any_fk_violation(conn: &Connection, deadline: Instant) -> io::Result<bool> {
    let guard = SqlDeadlineGuard::start(conn, deadline)?;
    let timed_out = guard.timed_out_flag();
    let mut stmt = conn
        .prepare("PRAGMA foreign_key_check")
        .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
    let mut rows = stmt
        .query([])
        .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
    let found = rows
        .next()
        .map_err(|e| map_deadline_err(e, &timed_out, deadline))?
        .is_some();
    if guard.is_timed_out() {
        return Err(error("door-timeout"));
    }
    Ok(found)
}

fn quote_sql_ident(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}

fn fk_child_columns(
    conn: &Connection,
    table: &str,
    fkid: i64,
    cache: &mut BTreeMap<(String, i64), Vec<String>>,
    timed_out: &AtomicBool,
    deadline: Instant,
) -> io::Result<Vec<String>> {
    let cache_key = (table.to_owned(), fkid);
    if let Some(cols) = cache.get(&cache_key) {
        return Ok(cols.clone());
    }
    let sql = format!("PRAGMA main.foreign_key_list({})", quote_sql_ident(table));
    let mut stmt = conn
        .prepare(&sql)
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?;
    let mut rows = stmt
        .query([])
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?;
    let mut cols: Vec<(i64, String)> = Vec::new();
    while let Some(row) = rows
        .next()
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?
    {
        let id: i64 = row.get(0).map_err(|_| error("door-db-operation-failed"))?;
        if id == fkid {
            let seq: i64 = row.get(1).map_err(|_| error("door-db-operation-failed"))?;
            let from_col: String = row.get(3).map_err(|_| error("door-db-operation-failed"))?;
            cols.push((seq, from_col));
        }
    }
    cols.sort_by_key(|(seq, _)| *seq);
    let ordered: Vec<String> = cols.into_iter().map(|(_, c)| c).collect();
    cache.insert(cache_key, ordered.clone());
    Ok(ordered)
}

fn resolve_unshadowed_rowid_col(
    conn: &Connection,
    table: &str,
    timed_out: &AtomicBool,
    deadline: Instant,
) -> io::Result<Option<&'static str>> {
    let sql = format!("PRAGMA main.table_xinfo({})", quote_sql_ident(table));
    let mut stmt = conn
        .prepare(&sql)
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?;
    let mut rows = stmt
        .query([])
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?;
    let mut cols: BTreeSet<String> = BTreeSet::new();
    while let Some(row) = rows
        .next()
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?
    {
        let name: String = row.get(1).map_err(|_| error("door-db-operation-failed"))?;
        cols.insert(name.to_ascii_lowercase());
    }
    for candidate in ["rowid", "_rowid_", "oid"] {
        if !cols.contains(candidate) {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

fn hash_fk_row_values(
    conn: &Connection,
    table: &str,
    rowid: i64,
    cols: &[String],
    timed_out: &AtomicBool,
    deadline: Instant,
) -> io::Result<[u8; 32]> {
    if cols.is_empty() {
        return Err(error("door-db-operation-failed"));
    }
    let Some(rowid_col) = resolve_unshadowed_rowid_col(conn, table, timed_out, deadline)? else {
        // Table shadows rowid/_rowid_/oid so row identity is ambiguous: fail closed.
        return Err(error("door-db-operation-failed"));
    };
    let select_list = cols
        .iter()
        .map(|c| quote_sql_ident(c))
        .collect::<Vec<_>>()
        .join(", ");
    let sql = format!(
        "SELECT {select_list} FROM main.{} WHERE {rowid_col} = ?1",
        quote_sql_ident(table)
    );
    let mut stmt = conn
        .prepare(&sql)
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?;
    let mut rows = stmt
        .query([rowid])
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?;
    let Some(row) = rows
        .next()
        .map_err(|e| map_deadline_err(e, timed_out, deadline))?
    else {
        return Err(error("door-db-operation-failed"));
    };
    // Hash exact typed, length-prefixed SQLite ValueRef bytes (never truncating at NUL).
    let mut hasher = Sha256::new();
    for i in 0..cols.len() {
        let cell = row
            .get_ref(i)
            .map_err(|_| error("door-db-operation-failed"))?;
        match cell {
            ValueRef::Null => hasher.update([0u8]),
            ValueRef::Integer(v) => {
                hasher.update([1u8]);
                hasher.update(v.to_le_bytes());
            }
            ValueRef::Real(v) => {
                hasher.update([2u8]);
                hasher.update(v.to_bits().to_le_bytes());
            }
            ValueRef::Text(bytes) => {
                hasher.update([3u8]);
                hasher.update((bytes.len() as u64).to_le_bytes());
                hasher.update(bytes);
            }
            ValueRef::Blob(bytes) => {
                hasher.update([4u8]);
                hasher.update((bytes.len() as u64).to_le_bytes());
                hasher.update(bytes);
            }
        }
    }
    Ok(hasher.finalize().into())
}

fn collect_fk_violations(
    conn: &Connection,
    deadline: Instant,
    remaining_bytes: &mut usize,
) -> io::Result<BTreeMap<FkViolation, usize>> {
    let guard = SqlDeadlineGuard::start(conn, deadline)?;
    let timed_out = guard.timed_out_flag();
    type RawFkRow = (Arc<str>, Option<i64>, Arc<str>, i64);
    let mut raw_rows: Vec<RawFkRow> = Vec::new();
    let mut interned: BTreeMap<String, Arc<str>> = BTreeMap::new();
    let charge = |rem: &mut usize, cost: usize| -> io::Result<()> {
        if cost > *rem {
            return Err(error("door-db-operation-failed"));
        }
        *rem -= cost;
        Ok(())
    };
    {
        let mut stmt = conn
            .prepare("PRAGMA foreign_key_check")
            .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
        let mut rows = stmt
            .query([])
            .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
        let mut count = 0usize;
        while let Some(row) = rows
            .next()
            .map_err(|e| map_deadline_err(e, &timed_out, deadline))?
        {
            count += 1;
            if count > MAX_FK_CHECK_ROWS {
                return Err(error("door-db-operation-failed"));
            }
            let table_raw: String = row.get(0).map_err(|_| error("door-db-operation-failed"))?;
            let rowid: Option<i64> = row.get(1).map_err(|_| error("door-db-operation-failed"))?;
            let parent_raw: String = row.get(2).map_err(|_| error("door-db-operation-failed"))?;
            let fkid: i64 = row.get(3).map_err(|_| error("door-db-operation-failed"))?;
            let table = if let Some(s) = interned.get(&table_raw) {
                Arc::clone(s)
            } else {
                charge(remaining_bytes, table_raw.len().saturating_add(48))?;
                let arc: Arc<str> = Arc::from(table_raw.as_str());
                interned.insert(table_raw, Arc::clone(&arc));
                arc
            };
            let parent = if let Some(s) = interned.get(&parent_raw) {
                Arc::clone(s)
            } else {
                charge(remaining_bytes, parent_raw.len().saturating_add(48))?;
                let arc: Arc<str> = Arc::from(parent_raw.as_str());
                interned.insert(parent_raw, Arc::clone(&arc));
                arc
            };
            charge(remaining_bytes, 96)?;
            raw_rows.push((table, rowid, parent, fkid));
        }
    }
    let mut col_cache: BTreeMap<(String, i64), Vec<String>> = BTreeMap::new();
    let mut out: BTreeMap<FkViolation, usize> = BTreeMap::new();
    for (table, rowid, parent, fkid) in raw_rows {
        let val_hash = if let Some(rid) = rowid {
            let cols = fk_child_columns(conn, &table, fkid, &mut col_cache, &timed_out, deadline)?;
            hash_fk_row_values(conn, &table, rid, &cols, &timed_out, deadline)?
        } else {
            [0u8; 32]
        };
        *out.entry((table, rowid, parent, fkid, val_hash))
            .or_insert(0) += 1;
    }
    if guard.is_timed_out() {
        return Err(error("door-timeout"));
    }
    Ok(out)
}

fn remove_sqlite_files(base: &Path) {
    let _ = fs::remove_file(base);
    let mut wal = base.as_os_str().to_os_string();
    wal.push("-wal");
    let _ = fs::remove_file(&wal);
    let mut shm = base.as_os_str().to_os_string();
    shm.push("-shm");
    let _ = fs::remove_file(&shm);
}

struct SqlDeadlineGuard<'a> {
    conn: &'a Connection,
    done: Arc<AtomicBool>,
    timed_out: Arc<AtomicBool>,
    mem_limit_hit: Arc<AtomicBool>,
    deadline: Instant,
    watchdog: Option<thread::JoinHandle<()>>,
}

impl<'a> SqlDeadlineGuard<'a> {
    fn start(conn: &'a Connection, deadline: Instant) -> io::Result<Self> {
        Self::start_with_mem_budget(conn, deadline, None)
    }

    fn start_with_mem_budget(
        conn: &'a Connection,
        deadline: Instant,
        mem_budget: Option<(Arc<AtomicUsize>, usize)>,
    ) -> io::Result<Self> {
        if Instant::now() >= deadline {
            return Err(error("door-timeout"));
        }
        let timed_out = Arc::new(AtomicBool::new(false));
        let mem_limit_hit = Arc::new(AtomicBool::new(false));
        let done = Arc::new(AtomicBool::new(false));

        let raw_db_addr = unsafe { conn.handle() as usize };
        let page_size = mem_budget
            .as_ref()
            .map_or(4096, |(_, ps)| if *ps > 0 { *ps } else { 4096 });
        let mem_budget = mem_budget.map(|(b, _)| b);
        let (baseline_cache, baseline_stmt, baseline_lookaside, baseline_sqlite_mem) =
            if mem_budget.is_some() {
                let raw = raw_db_addr as *mut rusqlite::ffi::sqlite3;
                let _ = db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_CACHE_WRITE, 1);
                let _ = db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_CACHE_SPILL, 1);
                let global_mem = unsafe { rusqlite::ffi::sqlite3_memory_used() }.max(0) as usize;
                (
                    db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_CACHE_USED, 0),
                    db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_STMT_USED, 0),
                    db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_LOOKASIDE_USED, 0),
                    global_mem,
                )
            } else {
                (0, 0, 0, 0)
            };

        let prog_timed_out = Arc::clone(&timed_out);
        let prog_mem_hit = Arc::clone(&mem_limit_hit);
        let prog_budget = mem_budget;
        conn.progress_handler(
            200,
            Some(move || {
                if Instant::now() >= deadline {
                    prog_timed_out.store(true, Ordering::Release);
                    return true;
                }
                if let Some(budget_slot) = &prog_budget {
                    let budget = budget_slot.load(Ordering::Acquire);
                    if budget > 0 {
                        let raw = raw_db_addr as *mut rusqlite::ffi::sqlite3;
                        let cache_used =
                            db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_CACHE_USED, 0);
                        let stmt_used =
                            db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_STMT_USED, 0);
                        let lookaside_used =
                            db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_LOOKASIDE_USED, 0);
                        let cache_writes =
                            db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_CACHE_WRITE, 0);
                        let cache_spills =
                            db_status_raw(raw, rusqlite::ffi::SQLITE_DBSTATUS_CACHE_SPILL, 0);
                        let global_mem =
                            unsafe { rusqlite::ffi::sqlite3_memory_used() }.max(0) as usize;
                        let global_delta = global_mem.saturating_sub(baseline_sqlite_mem);
                        let working_bytes = cache_used
                            .saturating_sub(baseline_cache)
                            .saturating_add(stmt_used.saturating_sub(baseline_stmt))
                            .saturating_add(lookaside_used.saturating_sub(baseline_lookaside))
                            .saturating_add(cache_writes.saturating_mul(page_size))
                            .saturating_add(cache_spills.saturating_mul(page_size));
                        let observed_bytes = working_bytes.max(global_delta);
                        #[cfg(test)]
                        LAST_SQL_PEAK_MEM_DELTA.with(|c| c.set(c.get().max(observed_bytes)));
                        if observed_bytes > budget {
                            prog_mem_hit.store(true, Ordering::Release);
                            #[cfg(test)]
                            LAST_SQL_MEM_LIMIT_HIT.with(|c| c.set(true));
                            return true;
                        }
                    }
                }
                false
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
            mem_limit_hit,
            deadline,
            watchdog: Some(watchdog),
        })
    }

    fn is_timed_out(&self) -> bool {
        self.timed_out.load(Ordering::Acquire) || Instant::now() >= self.deadline
    }

    fn timed_out_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.timed_out)
    }

    fn mem_limit_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.mem_limit_hit)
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

fn map_deadline_err(err: rusqlite::Error, timed_out: &AtomicBool, deadline: Instant) -> io::Error {
    if timed_out.load(Ordering::Acquire)
        || Instant::now() >= deadline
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

pub(super) fn validate_database_configs(
    resources: &BTreeMap<String, DatabaseResource>,
) -> io::Result<()> {
    for name in resources.keys() {
        identifier(name)?;
    }
    Ok(())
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
            let mounted = open_isolated_db(
                scratch.path(),
                slot_idx,
                name,
                res,
                fixed_time,
                fixed_time_raw,
                timeout,
            )?;
            slot_idx += 1;
            dbs.insert(name.clone(), mounted);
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
            let mounted = open_isolated_db(
                scratch.path(),
                slot_idx,
                "default",
                &default_res,
                fixed_time,
                fixed_time_raw,
                timeout,
            )?;
            dbs.insert("default".into(), mounted);
        }
        Ok(Self {
            dbs,
            timeout,
            savepoint_depth: 0,
            dirty_dbs: BTreeSet::new(),
            pre_tx_fk_violations: BTreeMap::new(),
            poisoned: false,
            scratch,
        })
    }

    pub fn ensure_healthy(&self) -> io::Result<()> {
        if self.poisoned {
            Err(error("door-db-operation-failed"))
        } else {
            Ok(())
        }
    }

    pub fn mark_dirty(&mut self, resource: &str) {
        if self.savepoint_depth > 0 {
            self.dirty_dbs.insert(resource.to_owned());
        }
    }

    pub fn savepoint_begin(&mut self, name: &str) -> io::Result<()> {
        self.ensure_healthy()?;
        if self.savepoint_depth == 0 {
            self.dirty_dbs.clear();
            self.pre_tx_fk_violations.clear();
            let check_deadline = Instant::now() + self.timeout;
            let mut fk_budget = MAX_FK_CHECK_BYTES;
            for (res_name, mounted) in &self.dbs {
                if !mounted.preexisting_fk_clean {
                    let baseline =
                        collect_fk_violations(&mounted.conn, check_deadline, &mut fk_budget)?;
                    self.pre_tx_fk_violations.insert(res_name.clone(), baseline);
                }
            }
        }
        let begin_sql = format!("SAVEPOINT {name}");
        let rollback_sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let mut started = Vec::with_capacity(self.dbs.len());
        for (res_name, mounted) in &self.dbs {
            if mounted.conn.execute_batch(&begin_sql).is_err() {
                for prev in started {
                    if let Some(m) = self.dbs.get(prev) {
                        if m.conn.execute_batch(&rollback_sql).is_err() {
                            self.poisoned = true;
                        }
                    }
                }
                return Err(error("door-db-operation-failed"));
            }
            started.push(res_name.as_str());
        }
        self.savepoint_depth = self.savepoint_depth.saturating_add(1);
        Ok(())
    }

    /// Non-committing outermost deferred foreign-key validation across all mounted DBs.
    /// Invoked before both outermost commit (`savepoint_release`) and comparison-only
    /// rollback (`door_check` / comparison `run_case`) so comparison runs never report
    /// success for a final database state that would fail to commit.
    pub fn validate_outermost_constraints(&self) -> io::Result<()> {
        self.ensure_healthy()?;
        if self.savepoint_depth != 1 {
            return Ok(());
        }
        let deadline = Instant::now() + self.timeout;
        let mut fk_budget = MAX_FK_CHECK_BYTES;
        for (res_name, mounted) in &self.dbs {
            let count = deferred_fk_count(&mounted.conn)?;
            if count > 0 {
                return Err(error("door-db-operation-failed"));
            }
            if self.dirty_dbs.contains(res_name) {
                let fk_violation = if mounted.preexisting_fk_clean {
                    has_any_fk_violation(&mounted.conn, deadline)?
                } else {
                    let current = collect_fk_violations(&mounted.conn, deadline, &mut fk_budget)?;
                    let baseline = self.pre_tx_fk_violations.get(res_name);
                    current.iter().any(|(key, &cur_count)| {
                        // WITHOUT ROWID tables report NULL rowid in PRAGMA foreign_key_check,
                        // making violation identity ambiguous across mutations: fail closed!
                        if key.1.is_none() {
                            return true;
                        }
                        let base_count = baseline.and_then(|b| b.get(key)).copied().unwrap_or(0);
                        cur_count > base_count
                    })
                };
                if fk_violation {
                    return Err(error("door-db-operation-failed"));
                }
            }
        }
        Ok(())
    }

    /// Roll back any uncommitted user `BEGIN` / `SAVEPOINT` frames belonging to the current
    /// (or deeper) host savepoint depth so aborted or early-returning calls never silently commit
    /// uncommitted transactions or leak open transactions across steps.
    pub fn rollback_uncommitted_user_transactions(&mut self) -> io::Result<()> {
        self.ensure_healthy()?;
        let min_depth = self.savepoint_depth;
        for mounted in self.dbs.values_mut() {
            let Some(first_idx) = mounted
                .user_tx_stack
                .iter()
                .position(|f| f.host_depth >= min_depth)
            else {
                continue;
            };
            let sp = mounted.user_tx_stack[first_idx].sqlite_sp.clone();
            let sql = format!("ROLLBACK TO SAVEPOINT {sp}; RELEASE SAVEPOINT {sp}");
            if mounted.conn.execute_batch(&sql).is_err() {
                self.poisoned = true;
                return Err(error("door-db-operation-failed"));
            }
            mounted.user_tx_stack.truncate(first_idx);
        }
        Ok(())
    }

    pub fn execute_local_query(
        &mut self,
        resource: &str,
        sql: &str,
        params: &Value,
        grants: DbGrants,
        timeout: Duration,
    ) -> io::Result<SqlExecution> {
        self.ensure_healthy()?;
        if !params.is_array() && !params.is_object() {
            return Err(invalid_action());
        }
        if !grants.read && !grants.write {
            return Err(error("door-sql-grant-denied"));
        }
        if timeout.is_zero() {
            return Err(error("door-timeout"));
        }
        if let Some(tx) = parse_transaction_control(sql)? {
            let params_empty = params.as_array().map_or_else(
                || params.as_object().is_some_and(|m| m.is_empty()),
                Vec::is_empty,
            );
            if !params_empty {
                return Err(invalid_action());
            }
            let host_depth = self.savepoint_depth;
            let mounted = self
                .dbs
                .get_mut(resource)
                .ok_or_else(|| error("door-resource-denied"))?;
            let deadline = Instant::now() + timeout;
            let _active_dl = ActiveDeadlineGuard::set(&mounted.active_deadline, deadline);
            let deadline_guard = SqlDeadlineGuard::start(&mounted.conn, deadline)?;
            let timed_out = deadline_guard.timed_out_flag();
            let map_err = |err: rusqlite::Error| map_deadline_err(err, &timed_out, deadline);
            match tx {
                TxControl::Begin => {
                    if mounted
                        .user_tx_stack
                        .iter()
                        .any(|f| f.host_depth == host_depth)
                    {
                        return Err(error("door-db-operation-failed"));
                    }
                    mounted.user_tx_seq = mounted
                        .user_tx_seq
                        .checked_add(1)
                        .ok_or_else(|| error("door-db-operation-failed"))?;
                    let sp = format!("pdd_utx_{}", mounted.user_tx_seq);
                    mounted
                        .conn
                        .execute_batch(&format!("SAVEPOINT {sp}"))
                        .map_err(&map_err)?;
                    mounted.user_tx_stack.push(UserTxFrame {
                        host_depth,
                        kind: UserTxKind::Transaction,
                        user_name: None,
                        sqlite_sp: sp,
                    });
                }
                TxControl::Commit => {
                    let Some(idx) = mounted
                        .user_tx_stack
                        .iter()
                        .position(|f| f.host_depth == host_depth)
                    else {
                        return Err(error("door-db-operation-failed"));
                    };
                    let sp = mounted.user_tx_stack[idx].sqlite_sp.clone();
                    mounted
                        .conn
                        .execute_batch(&format!("RELEASE SAVEPOINT {sp}"))
                        .map_err(&map_err)?;
                    mounted.user_tx_stack.truncate(idx);
                }
                TxControl::Rollback => {
                    let Some(idx) = mounted
                        .user_tx_stack
                        .iter()
                        .position(|f| f.host_depth == host_depth)
                    else {
                        return Err(error("door-db-operation-failed"));
                    };
                    let sp = mounted.user_tx_stack[idx].sqlite_sp.clone();
                    mounted
                        .conn
                        .execute_batch(&format!(
                            "ROLLBACK TO SAVEPOINT {sp}; RELEASE SAVEPOINT {sp}"
                        ))
                        .map_err(&map_err)?;
                    mounted.user_tx_stack.truncate(idx);
                }
                TxControl::Savepoint(name) => {
                    mounted.user_tx_seq = mounted
                        .user_tx_seq
                        .checked_add(1)
                        .ok_or_else(|| error("door-db-operation-failed"))?;
                    let sp = format!("pdd_usp_{}", mounted.user_tx_seq);
                    mounted
                        .conn
                        .execute_batch(&format!("SAVEPOINT {sp}"))
                        .map_err(&map_err)?;
                    mounted.user_tx_stack.push(UserTxFrame {
                        host_depth,
                        kind: UserTxKind::Savepoint,
                        user_name: Some(name),
                        sqlite_sp: sp,
                    });
                }
                TxControl::Release(name) => {
                    let Some(idx) = mounted.user_tx_stack.iter().rposition(|f| {
                        f.host_depth == host_depth
                            && f.kind == UserTxKind::Savepoint
                            && f.user_name.as_deref() == Some(name.as_str())
                    }) else {
                        return Err(error("door-db-operation-failed"));
                    };
                    let sp = mounted.user_tx_stack[idx].sqlite_sp.clone();
                    mounted
                        .conn
                        .execute_batch(&format!("RELEASE SAVEPOINT {sp}"))
                        .map_err(&map_err)?;
                    mounted.user_tx_stack.truncate(idx);
                }
                TxControl::RollbackTo(name) => {
                    let Some(idx) = mounted.user_tx_stack.iter().rposition(|f| {
                        f.host_depth == host_depth
                            && f.kind == UserTxKind::Savepoint
                            && f.user_name.as_deref() == Some(name.as_str())
                    }) else {
                        return Err(error("door-db-operation-failed"));
                    };
                    let sp = mounted.user_tx_stack[idx].sqlite_sp.clone();
                    mounted
                        .conn
                        .execute_batch(&format!("ROLLBACK TO SAVEPOINT {sp}"))
                        .map_err(&map_err)?;
                    mounted.user_tx_stack.truncate(idx + 1);
                }
            }
            if deadline_guard.is_timed_out() {
                return Err(error("door-timeout"));
            }
            return Ok(SqlExecution {
                columns: vec![],
                rows: vec![],
                affected_rows: Some(0),
                wire_value: json!({
                    "columns": [],
                    "rows": [],
                    "rowCount": 0,
                    "affectedRows": 0,
                    "lastInsertId": Value::Null
                }),
                did_write: false,
            });
        }
        let mounted = self
            .dbs
            .get(resource)
            .ok_or_else(|| error("door-resource-denied"))?;
        execute_sql(
            &mounted.conn,
            sql,
            params,
            SqlExecOptions {
                grants,
                enforce_single_stmt: true,
                local_query: true,
                timeout,
                active_deadline: Some(Arc::clone(&mounted.active_deadline)),
            },
        )
    }

    pub fn savepoint_release(&mut self, name: &str) -> io::Result<()> {
        self.savepoint_release_with_hooks(name, |_, _| Ok(()), |_, _| Ok(()))
    }

    fn savepoint_release_with_hooks<F, R>(
        &mut self,
        name: &str,
        mut before_release: F,
        mut before_restore: R,
    ) -> io::Result<()>
    where
        F: FnMut(&str, &Connection) -> io::Result<()>,
        R: FnMut(&str, &Connection) -> io::Result<()>,
    {
        self.ensure_healthy()?;
        self.rollback_uncommitted_user_transactions()?;
        let depth = self.savepoint_depth;
        let deadline = Instant::now() + self.timeout;

        if depth == 1 {
            if let Err(err) = self.validate_outermost_constraints() {
                if self.savepoint_rollback(name).is_err() {
                    self.poisoned = true;
                }
                return Err(err);
            }
        }

        // Only capture disk-backed pre-transaction WAL recovery snapshots when committing the
        // outermost savepoint across >= 2 actually-written databases (zero copies for read-only,
        // comparison-only, or single-DB turns).
        let mut recovery_files: BTreeMap<String, PathBuf> = BTreeMap::new();
        if depth == 1 && self.dirty_dbs.len() >= 2 {
            for (idx, dirty_key) in self.dirty_dbs.iter().enumerate() {
                let Some(mounted) = self.dbs.get(dirty_key) else {
                    continue;
                };
                let rec_path = self.scratch.path().join(format!("tx-rec-{idx:04}.sqlite"));
                let snapshot_res = (|| -> io::Result<()> {
                    // Under WAL mode, a separate read-only connection sees the exact committed
                    // state prior to our uncommitted SAVEPOINT.
                    let ro = Connection::open_with_flags(
                        &mounted.path,
                        OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
                    )
                    .map_err(|_| error("door-db-operation-failed"))?;
                    let mut dst = Connection::open(&rec_path)
                        .map_err(|_| error("door-db-operation-failed"))?;
                    backup_connection(&ro, &mut dst, deadline)
                })();
                if let Err(err) = snapshot_res {
                    remove_sqlite_files(&rec_path);
                    for p in recovery_files.values() {
                        remove_sqlite_files(p);
                    }
                    if self.savepoint_rollback(name).is_err() {
                        self.poisoned = true;
                    }
                    return Err(err);
                }
                recovery_files.insert(dirty_key.clone(), rec_path);
            }
        }

        let release_sql = format!("RELEASE SAVEPOINT {name}");
        let rollback_sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        // Release unchanged DBs first and dirty DBs last so a single-dirty-DB turn never
        // commits its write before an unchanged DB could fail to release.
        let mut keys: Vec<String> = self
            .dbs
            .keys()
            .filter(|k| !self.dirty_dbs.contains(*k))
            .cloned()
            .collect();
        keys.extend(
            self.dbs
                .keys()
                .filter(|k| self.dirty_dbs.contains(*k))
                .cloned(),
        );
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
                let mut recovery_ok = true;
                // Roll back the failing DB and every not-yet-released DB.
                for rest_key in &keys[idx..] {
                    if let Some(m) = self.dbs.get(rest_key) {
                        if m.conn.execute_batch(&rollback_sql).is_err() {
                            recovery_ok = false;
                        }
                    }
                }
                // Restore any already-released dirty DBs from their disk-backed pre-tx snapshot.
                if depth == 1 {
                    let restore_deadline = Instant::now() + self.timeout;
                    for rel_key in &released {
                        if let Some(rec_path) = recovery_files.get(rel_key) {
                            let restore_res = (|| -> io::Result<()> {
                                let mounted = self
                                    .dbs
                                    .get_mut(rel_key)
                                    .ok_or_else(|| error("door-db-operation-failed"))?;
                                before_restore(rel_key, &mounted.conn)?;
                                let ro = Connection::open_with_flags(
                                    rec_path,
                                    OpenFlags::SQLITE_OPEN_READ_ONLY
                                        | OpenFlags::SQLITE_OPEN_NO_MUTEX,
                                )
                                .map_err(|_| error("door-db-operation-failed"))?;
                                backup_connection(&ro, &mut mounted.conn, restore_deadline)
                            })();
                            if restore_res.is_err() {
                                recovery_ok = false;
                            }
                        }
                    }
                    self.dirty_dbs.clear();
                }
                for p in recovery_files.values() {
                    remove_sqlite_files(p);
                }
                if !recovery_ok {
                    // Never allow reuse of a pool whose multi-DB recovery could not be confirmed.
                    self.poisoned = true;
                }
                for mounted in self.dbs.values_mut() {
                    mounted.user_tx_stack.retain(|f| f.host_depth < depth);
                }
                self.savepoint_depth = depth.saturating_sub(1);
                return Err(err);
            }
            released.push(key.clone());
        }

        for p in recovery_files.values() {
            remove_sqlite_files(p);
        }
        if depth == 1 {
            self.dirty_dbs.clear();
        }
        self.savepoint_depth = depth.saturating_sub(1);
        Ok(())
    }

    pub fn savepoint_rollback(&mut self, name: &str) -> io::Result<()> {
        let rolled_depth = self.savepoint_depth;
        let sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let mut first_err = None;
        for mounted in self.dbs.values_mut() {
            if mounted.conn.execute_batch(&sql).is_err() && first_err.is_none() {
                first_err = Some(error("door-db-operation-failed"));
            }
            mounted
                .user_tx_stack
                .retain(|f| f.host_depth < rolled_depth);
        }
        self.savepoint_depth = self.savepoint_depth.saturating_sub(1);
        if self.savepoint_depth == 0 {
            self.dirty_dbs.clear();
        }
        if let Some(err) = first_err {
            self.poisoned = true;
            return Err(err);
        }
        Ok(())
    }

    pub fn snapshot_tables(&self) -> io::Result<TableSnapshots> {
        self.ensure_healthy()?;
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
        if Instant::now() >= deadline {
            return Err(error("door-timeout"));
        }
        Ok(out)
    }

    /// Replace rows in existing mounted scratch tables from an authoritative hosted
    /// world snapshot so subsequent local Door turns observe hosted mutations without
    /// re-firing triggers or cascading deletes onto unchanged child tables.
    pub fn apply_table_snapshots(&mut self, tables: &TableSnapshots) -> io::Result<()> {
        self.ensure_healthy()?;
        let current_tables = self.snapshot_tables()?;
        // Pre-compute changed tables per mounted resource so we can suspend SQLite
        // foreign_keys BEFORE starting the savepoint (PRAGMA foreign_keys is a no-op
        // inside a transaction) and then verify PRAGMA foreign_key_check before commit.
        type ResourceReload = (String, Vec<(String, Vec<Value>)>);
        let mut plan: Vec<ResourceReload> = Vec::new();
        for (resource, table_map) in tables {
            let Some(mounted) = self.dbs.get_mut(resource) else {
                continue;
            };
            let mut existing_tables = BTreeSet::new();
            {
                let mut stmt = mounted
                    .conn
                    .prepare(
                        "SELECT name FROM main.sqlite_master WHERE type = 'table' AND name NOT GLOB 'sqlite_*'",
                    )
                    .map_err(|_| error("door-db-operation-failed"))?;
                let mut rows = stmt
                    .query([])
                    .map_err(|_| error("door-db-operation-failed"))?;
                while let Some(row) = rows.next().map_err(|_| error("door-db-operation-failed"))? {
                    let name: String = row.get(0).map_err(|_| error("door-db-operation-failed"))?;
                    existing_tables.insert(name);
                }
            }
            let has_any_change = table_map.iter().any(|(table, row_values)| {
                existing_tables.contains(table)
                    && current_tables
                        .get(resource)
                        .and_then(|res_map| res_map.get(table))
                        != Some(row_values)
            });
            if !has_any_change {
                continue;
            }
            let autocommit = mounted.conn.is_autocommit();
            let to_reload: Vec<(String, Vec<Value>)> = table_map
                .iter()
                .filter(|(table, row_values)| {
                    existing_tables.contains(*table)
                        && (!autocommit
                            || current_tables
                                .get(resource)
                                .and_then(|res_map| res_map.get(*table))
                                != Some(*row_values))
                })
                .map(|(t, rows)| (t.clone(), rows.clone()))
                .collect();
            if !to_reload.is_empty() {
                plan.push((resource.clone(), to_reload));
            }
        }
        if plan.is_empty() {
            return Ok(());
        }

        let mut fk_disabled: Vec<String> = Vec::new();
        for (resource, _) in &plan {
            if let Some(mounted) = self.dbs.get_mut(resource) {
                if mounted.conn.is_autocommit() {
                    let fk_on: i64 = mounted
                        .conn
                        .query_row("PRAGMA foreign_keys", [], |r| r.get(0))
                        .map_err(|_| error("door-db-operation-failed"))?;
                    if fk_on != 0 {
                        mounted
                            .conn
                            .execute_batch("PRAGMA foreign_keys = OFF;")
                            .map_err(|_| error("door-db-operation-failed"))?;
                        fk_disabled.push(resource.clone());
                    }
                }
            }
        }

        let restore_fks = |dbs: &mut BTreeMap<String, MountedDb>, disabled: &[String]| {
            for resource in disabled {
                if let Some(mounted) = dbs.get_mut(resource) {
                    let _ = mounted.conn.execute_batch("PRAGMA foreign_keys = ON;");
                }
            }
        };

        if let Err(err) = self.savepoint_begin("pdd_world_sync") {
            restore_fks(&mut self.dbs, &fk_disabled);
            return Err(err);
        }
        let mut dirty_resources = Vec::new();
        let res = (|| -> io::Result<()> {
            for (resource, changed_tables) in &plan {
                let Some(mounted) = self.dbs.get_mut(resource) else {
                    continue;
                };
                // Suspend user triggers while bulk-loading an authoritative hosted world
                // snapshot so re-inserting existing rows never re-fires AFTER INSERT/DELETE
                // triggers and duplicates side-effect log rows. The surrounding savepoint
                // restores triggers and rows atomically if any error occurs.
                let mut saved_triggers: Vec<(String, String)> = Vec::new();
                {
                    let mut stmt = mounted
                        .conn
                        .prepare(
                            "SELECT name, sql FROM main.sqlite_master WHERE type = 'trigger' AND sql IS NOT NULL ORDER BY rowid",
                        )
                        .map_err(|_| error("door-db-operation-failed"))?;
                    let mut rows = stmt
                        .query([])
                        .map_err(|_| error("door-db-operation-failed"))?;
                    while let Some(row) =
                        rows.next().map_err(|_| error("door-db-operation-failed"))?
                    {
                        let name: String =
                            row.get(0).map_err(|_| error("door-db-operation-failed"))?;
                        let sql: String =
                            row.get(1).map_err(|_| error("door-db-operation-failed"))?;
                        saved_triggers.push((name, sql));
                    }
                }
                for (tname, _) in &saved_triggers {
                    let esc = tname.replace('"', "\"\"");
                    mounted
                        .conn
                        .execute(&format!("DROP TRIGGER \"{esc}\""), [])
                        .map_err(|_| error("door-db-operation-failed"))?;
                }
                for (table, row_values) in changed_tables {
                    let escaped_table = table.replace('"', "\"\"");
                    let mut all_cols = BTreeSet::new();
                    let mut writable_cols = BTreeSet::new();
                    {
                        let pragma = format!("PRAGMA main.table_xinfo(\"{escaped_table}\")");
                        let mut stmt = mounted
                            .conn
                            .prepare(&pragma)
                            .map_err(|_| error("door-db-operation-failed"))?;
                        let mut rows = stmt
                            .query([])
                            .map_err(|_| error("door-db-operation-failed"))?;
                        while let Some(row) =
                            rows.next().map_err(|_| error("door-db-operation-failed"))?
                        {
                            let col: String =
                                row.get(1).map_err(|_| error("door-db-operation-failed"))?;
                            let hidden: i64 =
                                row.get(6).map_err(|_| error("door-db-operation-failed"))?;
                            all_cols.insert(col.clone());
                            if hidden == 0 {
                                writable_cols.insert(col);
                            }
                        }
                    }
                    mounted
                        .conn
                        .execute(&format!("DELETE FROM main.\"{escaped_table}\""), [])
                        .map_err(|_| error("door-db-operation-failed"))?;
                    for row_val in row_values {
                        let Some(obj) = row_val.as_object() else {
                            return Err(error("door-db-operation-failed"));
                        };
                        if obj.is_empty() || obj.keys().any(|k| !all_cols.contains(k)) {
                            return Err(error("door-db-operation-failed"));
                        }
                        let cols: Vec<(&String, &Value)> = obj
                            .iter()
                            .filter(|(k, _)| writable_cols.contains(k.as_str()))
                            .collect();
                        if cols.is_empty() {
                            return Err(error("door-db-operation-failed"));
                        }
                        let col_list = cols
                            .iter()
                            .map(|(k, _)| format!("\"{}\"", k.replace('"', "\"\"")))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let placeholders = (1..=cols.len())
                            .map(|i| format!("?{i}"))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let insert_sql = format!(
                            "INSERT INTO main.\"{escaped_table}\" ({col_list}) VALUES ({placeholders})"
                        );
                        let mut stmt = mounted
                            .conn
                            .prepare(&insert_sql)
                            .map_err(|_| error("door-db-operation-failed"))?;
                        for (idx, (_, v)) in cols.iter().enumerate() {
                            let sql_v = match v {
                                Value::Null => Sql::Null,
                                Value::Bool(b) => Sql::Integer(i64::from(*b)),
                                Value::String(s) => Sql::Text(s.clone()),
                                Value::Number(n) if n.is_i64() => Sql::Integer(n.as_i64().unwrap()),
                                Value::Number(n) if n.is_f64() => Sql::Real(n.as_f64().unwrap()),
                                Value::Array(items)
                                    if items
                                        .iter()
                                        .all(|item| item.as_u64().is_some_and(|b| b <= 255)) =>
                                {
                                    let bytes: Vec<u8> = items
                                        .iter()
                                        .map(|item| item.as_u64().unwrap() as u8)
                                        .collect();
                                    Sql::Blob(bytes)
                                }
                                other => Sql::Text(other.to_string()),
                            };
                            stmt.raw_bind_parameter(idx + 1, sql_v)
                                .map_err(|_| error("door-db-operation-failed"))?;
                        }
                        stmt.raw_execute()
                            .map_err(|_| error("door-db-operation-failed"))?;
                    }
                    dirty_resources.push(resource.clone());
                }
                for (_, sql) in &saved_triggers {
                    mounted
                        .conn
                        .execute_batch(sql)
                        .map_err(|_| error("door-db-operation-failed"))?;
                }
                // Verify referential integrity of the resulting snapshot before commit.
                let mut fk_stmt = mounted
                    .conn
                    .prepare("PRAGMA foreign_key_check")
                    .map_err(|_| error("door-db-operation-failed"))?;
                let mut fk_rows = fk_stmt
                    .query([])
                    .map_err(|_| error("door-db-operation-failed"))?;
                if fk_rows
                    .next()
                    .map_err(|_| error("door-db-operation-failed"))?
                    .is_some()
                {
                    return Err(error("door-db-operation-failed"));
                }
            }
            Ok(())
        })();
        let final_res = match res {
            Ok(()) => {
                for resource in dirty_resources {
                    self.mark_dirty(&resource);
                }
                self.savepoint_release("pdd_world_sync")
            }
            Err(err) => {
                let _ = self.savepoint_rollback("pdd_world_sync");
                Err(err)
            }
        };
        restore_fks(&mut self.dbs, &fk_disabled);
        final_res
    }
}

fn is_strict_rfc3339_utc_syntax(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    // Minimum: YYYY-MM-DDTHH:MM:SSZ (20 bytes)
    if bytes.len() < 20 {
        return false;
    }
    if !(bytes[0..4].iter().all(u8::is_ascii_digit)
        && bytes[4] == b'-'
        && bytes[5..7].iter().all(u8::is_ascii_digit)
        && bytes[7] == b'-'
        && bytes[8..10].iter().all(u8::is_ascii_digit)
        && matches!(bytes[10], b'T' | b't')
        && bytes[11..13].iter().all(u8::is_ascii_digit)
        && bytes[13] == b':'
        && bytes[14..16].iter().all(u8::is_ascii_digit)
        && bytes[16] == b':'
        && bytes[17..19].iter().all(u8::is_ascii_digit))
    {
        return false;
    }
    let mut pos = 19;
    if bytes.get(pos) == Some(&b'.') {
        pos += 1;
        let frac_start = pos;
        while pos < bytes.len() && bytes[pos].is_ascii_digit() {
            pos += 1;
        }
        let frac_len = pos - frac_start;
        if frac_len == 0 || frac_len > 9 {
            return false;
        }
    }
    let tz = &raw[pos..];
    matches!(tz, "Z" | "z" | "+00:00" | "-00:00")
}

pub(super) fn parse_fixed_time(raw: &str) -> io::Result<DateTime<Utc>> {
    // Enforce identical strict RFC 3339 UTC syntax across Rust and JS (rejecting space
    // separators, >9 fractional digits, non-zero offsets, and leap seconds).
    if !is_strict_rfc3339_utc_syntax(raw) {
        return Err(error("door-invalid-setup"));
    }
    let dt = DateTime::parse_from_rfc3339(raw).map_err(|_| error("door-invalid-setup"))?;
    if dt.offset().local_minus_utc() != 0 {
        return Err(error("door-invalid-setup"));
    }
    if dt.nanosecond() >= 1_000_000_000 {
        return Err(error("door-invalid-setup"));
    }
    Ok(dt.with_timezone(&Utc))
}

fn extract_cstr_prefix(val: ValueRef<'_>) -> Option<&str> {
    let bytes = match val {
        ValueRef::Text(b) | ValueRef::Blob(b) => b,
        _ => return None,
    };
    let prefix = bytes.split(|&b| b == 0).next().unwrap_or(bytes);
    std::str::from_utf8(prefix).ok()
}

fn is_now_literal(val: ValueRef<'_>) -> bool {
    extract_cstr_prefix(val).is_some_and(|s| s.eq_ignore_ascii_case("now"))
}

fn is_subsec_literal(val: ValueRef<'_>) -> bool {
    extract_cstr_prefix(val)
        .is_some_and(|s| s.eq_ignore_ascii_case("subsec") || s.eq_ignore_ascii_case("subsecond"))
}

fn eval_helper_datetime(
    helper: &Mutex<Connection>,
    active_deadline: &Mutex<Option<Instant>>,
    fn_name: &str,
    args: &[Sql],
) -> rusqlite::Result<Sql> {
    let now = Instant::now();
    let outer_deadline = active_deadline.lock().ok().and_then(|g| *g);
    let deadline = match outer_deadline {
        Some(outer) => outer.min(now + CLOCK_HELPER_TIMEOUT),
        None => now + CLOCK_HELPER_TIMEOUT,
    };
    if now >= deadline {
        return Err(rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_INTERRUPT),
            None,
        ));
    }
    let placeholders = if args.is_empty() {
        String::new()
    } else {
        vec!["?"; args.len()].join(", ")
    };
    let sql = format!("SELECT {fn_name}({placeholders})");
    let guard = helper
        .lock()
        .map_err(|_| rusqlite::Error::UserFunctionError("clock helper poisoned".into()))?;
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
    active_deadline: Arc<Mutex<Option<Instant>>>,
) -> io::Result<()> {
    let Some((dt, raw)) = fixed_time else {
        conn.create_scalar_function(
            "clock_now",
            0,
            FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_INNOCUOUS,
            |_| Ok(Utc::now().to_rfc3339()),
        )
        .map_err(|_| error("door-db-operation-failed"))?;
        return Ok(());
    };

    let raw_owned = raw.to_owned();
    let fixed_datetime = dt.format("%Y-%m-%d %H:%M:%S").to_string();
    let fixed_date = dt.format("%Y-%m-%d").to_string();
    let fixed_time_only = dt.format("%H:%M:%S").to_string();
    // Preserve explicit UTC designator ('Z') for SQLite helper evaluations so timezone-sensitive
    // modifiers ('localtime', 'utc') receive unambiguous UTC provenance across host timezones.
    let fixed_sql_ts = if dt.timestamp_subsec_nanos() == 0 {
        dt.format("%Y-%m-%dT%H:%M:%SZ").to_string()
    } else {
        dt.format("%Y-%m-%dT%H:%M:%S%.3fZ").to_string()
    };
    let helper_conn =
        Connection::open_in_memory().map_err(|_| error("door-db-operation-failed"))?;
    helper_conn.set_limit(Limit::SQLITE_LIMIT_LENGTH, MAX_SQL_RESULT_BYTES as i32);
    helper_conn.set_limit(Limit::SQLITE_LIMIT_SQL_LENGTH, 16 * 1024);
    helper_conn
        .execute_batch("PRAGMA cache_size = -1024;")
        .map_err(|_| error("door-db-operation-failed"))?;
    let helper = Arc::new(Mutex::new(helper_conn));
    let flags = FunctionFlags::SQLITE_UTF8
        | FunctionFlags::SQLITE_DETERMINISTIC
        | FunctionFlags::SQLITE_INNOCUOUS;

    conn.create_scalar_function("clock_now", 0, flags, move |_| Ok(raw_owned.clone()))
        .map_err(|_| error("door-db-operation-failed"))?;

    // Override SQLite's built-in 0-arg current_timestamp/current_date/current_time so bare
    // SELECT CURRENT_*, column DEFAULT CURRENT_*, and schema triggers all use fixed_time
    // natively without SQL text rewriting.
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
        let deadline_ref = Arc::clone(&active_deadline);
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
            eval_helper_datetime(&helper_ref, &deadline_ref, fn_name, &args)
        })
        .map_err(|_| error("door-db-operation-failed"))?;
    }

    {
        let helper_ref = Arc::clone(&helper);
        let deadline_ref = Arc::clone(&active_deadline);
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
            eval_helper_datetime(&helper_ref, &deadline_ref, "strftime", &args)
        })
        .map_err(|_| error("door-db-operation-failed"))?;
    }

    {
        let helper_ref = Arc::clone(&helper);
        let deadline_ref = Arc::clone(&active_deadline);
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
            eval_helper_datetime(&helper_ref, &deadline_ref, "timediff", &args)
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
) -> io::Result<MountedDb> {
    let deadline = Instant::now() + timeout;
    let dest = scratch.join(scratch_db_filename(slot_idx, name));
    let mut conn = Connection::open(&dest).map_err(|_| error("door-db-operation-failed"))?;
    if let Some(source) = &res.source_path {
        // Use SQLite's online Backup API through a read-only source connection so committed
        // uncheckpointed WAL pages are snapshotted consistently without mutating the source.
        let src_conn = Connection::open_with_flags(
            source,
            OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )
        .map_err(|_| error("door-db-operation-failed"))?;
        backup_connection(&src_conn, &mut conn, deadline)?;
    }
    // Enforce working-memory, length, and page-count limits BEFORE executing any seed SQL.
    let pre_seed_pages: i64 = conn
        .pragma_query_value(None, "page_count", |row| row.get(0))
        .map_err(|_| error("door-db-operation-failed"))?;
    let max_pages = pre_seed_pages
        .saturating_add(MAX_EXTRA_DB_PAGES)
        .max(MAX_EXTRA_DB_PAGES);
    conn.set_limit(Limit::SQLITE_LIMIT_LENGTH, MAX_SQL_RESULT_BYTES as i32);
    conn.set_limit(Limit::SQLITE_LIMIT_SQL_LENGTH, MAX_SQL_RESULT_BYTES as i32);
    // Enable WAL mode on every scratch DB so disk-backed multi-DB recovery can snapshot
    // pre-transaction committed state lazily at commit time without blocking or RAM copies.
    conn.execute_batch(&format!(
        "PRAGMA journal_mode = WAL;
         PRAGMA synchronous = NORMAL;
         PRAGMA foreign_keys = ON;
         PRAGMA cache_size = -4096;
         PRAGMA temp_store = FILE;
         PRAGMA max_page_count = {max_pages};
         PRAGMA temp.max_page_count = {MAX_TEMP_DB_PAGES};"
    ))
    .map_err(|_| error("door-db-operation-failed"))?;
    let active_deadline = Arc::new(Mutex::new(None));
    install_clock_functions(
        &conn,
        fixed_time.zip(fixed_time_raw),
        Arc::clone(&active_deadline),
    )?;
    if !res.seed.trim().is_empty() {
        // Confine seed SQL to the isolated scratch database: block ATTACH/DETACH,
        // load_extension, and security-weakening PRAGMAs (while permitting foreign_keys
        // toggling needed for cyclic/orphan seed fixtures).
        conn.authorizer(Some(|ctx: AuthContext<'_>| match ctx.action {
            AuthAction::Attach { .. } | AuthAction::Detach { .. } => Authorization::Deny,
            AuthAction::Function { function_name }
                if function_name.eq_ignore_ascii_case("load_extension") =>
            {
                Authorization::Deny
            }
            AuthAction::Pragma { pragma_name, .. }
                if !pragma_name.eq_ignore_ascii_case("foreign_keys") =>
            {
                Authorization::Deny
            }
            _ => Authorization::Allow,
        }));
        let _seed_auth_guard = AuthorizerGuard(&conn);
        let seed_deadline = Instant::now() + timeout;
        let _dl_guard = ActiveDeadlineGuard::set(&active_deadline, seed_deadline);
        let guard = SqlDeadlineGuard::start(&conn, seed_deadline)?;
        let timed_out = guard.timed_out_flag();
        conn.execute_batch(&res.seed)
            .map_err(|e| map_deadline_err(e, &timed_out, seed_deadline))?;
        if guard.is_timed_out() {
            return Err(error("door-timeout"));
        }
        if !conn.is_autocommit() {
            return Err(error("door-db-operation-failed"));
        }
    }
    // Re-assert and verify defense-in-depth schema, FK, memory, and page-count bounds after seed
    // so seed SQL cannot disable foreign keys, attach external files, or raise limits.
    let current_pages: i64 = conn
        .pragma_query_value(None, "page_count", |row| row.get(0))
        .map_err(|_| error("door-db-operation-failed"))?;
    let post_max_pages = current_pages
        .saturating_add(MAX_EXTRA_DB_PAGES)
        .max(max_pages);
    conn.execute_batch(&format!(
        "PRAGMA journal_mode = WAL;
         PRAGMA trusted_schema = OFF;
         PRAGMA foreign_keys = ON;
         PRAGMA temp_store = MEMORY;
         PRAGMA cache_size = -4096;
         PRAGMA max_page_count = {post_max_pages};
         PRAGMA temp.max_page_count = {MAX_TEMP_DB_PAGES};"
    ))
    .map_err(|_| error("door-db-operation-failed"))?;
    let fk_enabled: i64 = conn
        .pragma_query_value(None, "foreign_keys", |row| row.get(0))
        .map_err(|_| error("door-db-operation-failed"))?;
    let trusted_schema: i64 = conn
        .pragma_query_value(None, "trusted_schema", |row| row.get(0))
        .map_err(|_| error("door-db-operation-failed"))?;
    let journal_mode: String = conn
        .pragma_query_value(None, "journal_mode", |row| row.get(0))
        .map_err(|_| error("door-db-operation-failed"))?;
    let attached_non_main: bool = {
        let mut stmt = conn
            .prepare("PRAGMA database_list")
            .map_err(|_| error("door-db-operation-failed"))?;
        let mut rows = stmt
            .query([])
            .map_err(|_| error("door-db-operation-failed"))?;
        let mut bad = false;
        while let Some(row) = rows.next().map_err(|_| error("door-db-operation-failed"))? {
            let db_name: String = row.get(1).map_err(|_| error("door-db-operation-failed"))?;
            if !db_name.eq_ignore_ascii_case("main") && !db_name.eq_ignore_ascii_case("temp") {
                bad = true;
            }
        }
        bad
    };
    if fk_enabled != 1
        || trusted_schema != 0
        || !journal_mode.eq_ignore_ascii_case("wal")
        || attached_non_main
        || !conn.is_autocommit()
    {
        return Err(error("door-db-operation-failed"));
    }
    let fk_check_deadline = Instant::now() + timeout;
    let preexisting_fk_clean = !has_any_fk_violation(&conn, fk_check_deadline)?;

    Ok(MountedDb {
        conn,
        path: dest,
        grants: res.grants,
        active_deadline,
        preexisting_fk_clean,
        user_tx_stack: Vec::new(),
        user_tx_seq: 0,
    })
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

fn is_sql_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || !b.is_ascii()
}

fn is_sql_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$' || !b.is_ascii()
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
        if is_sql_ident_start(b) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_sql_ident_continue(bytes[i]) {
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

fn classify_single_sql_verb(sql: &str) -> io::Result<(SqlKind, bool)> {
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
        "SELECT" | "VALUES" => Ok((SqlKind::Read, false)),
        "INSERT" | "UPDATE" | "DELETE" | "REPLACE" => Ok((SqlKind::Write, false)),
        "CREATE" | "ALTER" | "DROP" => Ok((SqlKind::Write, true)),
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
                    "SELECT" | "VALUES" => Ok((SqlKind::Read, false)),
                    "INSERT" | "UPDATE" | "DELETE" | "REPLACE" => Ok((SqlKind::Write, false)),
                    _ => Err(invalid_action()),
                },
                _ => Err(invalid_action()),
            }
        }
        // Block administrative, transaction-control, and attach/escape statements.
        _ => Err(invalid_action()),
    }
}

fn extract_savepoint_name(tok: &SqlToken) -> io::Result<String> {
    let raw = match tok {
        SqlToken::Word(w) => w.clone(),
        SqlToken::SingleQuoted(s) => {
            if s.len() < 2 {
                return Err(invalid_action());
            }
            s[1..s.len() - 1].replace("''", "'")
        }
        SqlToken::Other(s) => {
            if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
                s[1..s.len() - 1].replace("\"\"", "\"")
            } else if s.len() >= 2 && s.starts_with('`') && s.ends_with('`') {
                s[1..s.len() - 1].replace("``", "`")
            } else if s.len() >= 2 && s.starts_with('[') && s.ends_with(']') {
                s[1..s.len() - 1].to_owned()
            } else {
                return Err(invalid_action());
            }
        }
        SqlToken::Punct(_) => return Err(invalid_action()),
    };
    if raw.is_empty() || raw.len() > 128 || raw.contains('\0') {
        return Err(invalid_action());
    }
    Ok(raw.to_ascii_lowercase())
}

pub(super) fn parse_transaction_control(sql: &str) -> io::Result<Option<TxControl>> {
    if sql.is_empty() || sql.len() > 32 * 1024 || sql.contains('\0') {
        return Err(invalid_action());
    }
    let tokens = tokenize_sql(sql)?;
    if tokens.is_empty() {
        return Err(invalid_action());
    }
    for (idx, tok) in tokens.iter().enumerate() {
        if *tok == SqlToken::Punct(';') && idx + 1 < tokens.len() {
            return Err(invalid_action());
        }
    }
    let body = if tokens.last() == Some(&SqlToken::Punct(';')) {
        &tokens[..tokens.len() - 1]
    } else {
        &tokens[..]
    };
    if body.is_empty() {
        return Err(invalid_action());
    }
    let word_at = |i: usize| -> Option<String> {
        match body.get(i) {
            Some(SqlToken::Word(w)) => Some(w.to_ascii_uppercase()),
            _ => None,
        }
    };
    let Some(first) = word_at(0) else {
        return Ok(None);
    };
    match first.as_str() {
        "BEGIN" => {
            let valid = match body.len() {
                1 => true,
                2 => matches!(
                    word_at(1).as_deref(),
                    Some("TRANSACTION" | "DEFERRED" | "IMMEDIATE" | "EXCLUSIVE")
                ),
                3 => {
                    matches!(
                        word_at(1).as_deref(),
                        Some("DEFERRED" | "IMMEDIATE" | "EXCLUSIVE")
                    ) && word_at(2).as_deref() == Some("TRANSACTION")
                }
                _ => false,
            };
            if valid {
                Ok(Some(TxControl::Begin))
            } else {
                Err(invalid_action())
            }
        }
        "COMMIT" | "END" => {
            let valid = match body.len() {
                1 => true,
                2 => word_at(1).as_deref() == Some("TRANSACTION"),
                _ => false,
            };
            if valid {
                Ok(Some(TxControl::Commit))
            } else {
                Err(invalid_action())
            }
        }
        "ROLLBACK" => {
            if body.len() == 1 || (body.len() == 2 && word_at(1).as_deref() == Some("TRANSACTION"))
            {
                return Ok(Some(TxControl::Rollback));
            }
            let mut idx = 1;
            if word_at(idx).as_deref() == Some("TRANSACTION") {
                idx += 1;
            }
            if word_at(idx).as_deref() != Some("TO") {
                return Err(invalid_action());
            }
            idx += 1;
            if word_at(idx).as_deref() == Some("SAVEPOINT") {
                idx += 1;
            }
            if idx + 1 != body.len() {
                return Err(invalid_action());
            }
            let name = extract_savepoint_name(&body[idx])?;
            Ok(Some(TxControl::RollbackTo(name)))
        }
        "SAVEPOINT" => {
            if body.len() != 2 {
                return Err(invalid_action());
            }
            let name = extract_savepoint_name(&body[1])?;
            Ok(Some(TxControl::Savepoint(name)))
        }
        "RELEASE" => {
            let idx = if word_at(1).as_deref() == Some("SAVEPOINT") {
                2
            } else {
                1
            };
            if idx + 1 != body.len() {
                return Err(invalid_action());
            }
            let name = extract_savepoint_name(&body[idx])?;
            Ok(Some(TxControl::Release(name)))
        }
        _ => Ok(None),
    }
}

pub fn classify_single_sql(sql: &str) -> io::Result<SqlKind> {
    classify_single_sql_verb(sql).map(|(kind, _)| kind)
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
    col_name: Option<&str>,
    running_bytes: &mut usize,
    max_bytes: usize,
) -> io::Result<Value> {
    let overhead = match col_name {
        Some(name) => exact_text_json_len(name).saturating_add(2), // "col": + comma
        None => 1,                                                 // positional array comma
    };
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

struct UpdateHookGuard<'a>(&'a Connection);
impl Drop for UpdateHookGuard<'_> {
    fn drop(&mut self) {
        self.0.update_hook(None::<fn(Action, &str, &str, i64)>);
    }
}

struct ActiveDeadlineGuard {
    slot: Arc<Mutex<Option<Instant>>>,
}
impl ActiveDeadlineGuard {
    fn set(slot: &Arc<Mutex<Option<Instant>>>, deadline: Instant) -> Self {
        if let Ok(mut guard) = slot.lock() {
            *guard = Some(deadline);
        }
        Self {
            slot: Arc::clone(slot),
        }
    }
}
impl Drop for ActiveDeadlineGuard {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.slot.lock() {
            *guard = None;
        }
    }
}

pub(super) struct SqlExecOptions {
    pub grants: DbGrants,
    pub enforce_single_stmt: bool,
    pub local_query: bool,
    pub timeout: Duration,
    pub active_deadline: Option<Arc<Mutex<Option<Instant>>>>,
}

pub(super) fn execute_sql(
    db: &Connection,
    sql: &str,
    params: &Value,
    opts: SqlExecOptions,
) -> io::Result<SqlExecution> {
    let SqlExecOptions {
        grants,
        enforce_single_stmt,
        local_query,
        timeout,
        active_deadline,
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
    let (provisional_kind, is_ddl) = if enforce_single_stmt {
        let (kind, ddl) = classify_single_sql_verb(sql)?;
        match kind {
            SqlKind::Read if !grants.read => return Err(error("door-sql-grant-denied")),
            SqlKind::Write if !grants.write => return Err(error("door-sql-grant-denied")),
            _ => {}
        }
        (Some(kind), ddl)
    } else {
        (None, false)
    };

    // Read page_size BEFORE installing the authorizer (which blocks PRAGMA).
    let page_size: usize = db
        .pragma_query_value(None, "page_size", |row| row.get::<_, i64>(0))
        .ok()
        .and_then(|v| usize::try_from(v).ok())
        .filter(|&v| v > 0)
        .unwrap_or(4096);

    let denied_admin = Arc::new(AtomicBool::new(false));
    let denied_grant = Arc::new(AtomicBool::new(false));
    let top_level_insert_tables = Arc::new(Mutex::new(BTreeSet::<String>::new()));
    {
        let admin_flag = Arc::clone(&denied_admin);
        let grant_flag = Arc::clone(&denied_grant);
        let insert_tables = Arc::clone(&top_level_insert_tables);
        let allow_read = grants.read;
        let allow_write = grants.write;
        db.authorizer(Some(move |ctx: AuthContext<'_>| {
            // Confine all runtime statements strictly to the mounted `main` schema.
            if ctx
                .database_name
                .is_some_and(|db_name| !db_name.eq_ignore_ascii_case("main"))
            {
                admin_flag.store(true, Ordering::Release);
                return Authorization::Deny;
            }
            match ctx.action {
                // Restrict transactional SQL to the `main` schema (blocking TEMP DDL, ATTACH,
                // PRAGMA, SAVEPOINT, and transactions) so multi-DB recovery & snapshots cover 100%.
                AuthAction::Attach { .. }
                | AuthAction::Detach { .. }
                | AuthAction::Pragma { .. }
                | AuthAction::Transaction { .. }
                | AuthAction::Savepoint { .. }
                | AuthAction::CreateVtable { .. }
                | AuthAction::DropVtable { .. }
                | AuthAction::CreateTempTable { .. }
                | AuthAction::CreateTempIndex { .. }
                | AuthAction::CreateTempView { .. }
                | AuthAction::CreateTempTrigger { .. }
                | AuthAction::DropTempTable { .. }
                | AuthAction::DropTempIndex { .. }
                | AuthAction::DropTempView { .. }
                | AuthAction::DropTempTrigger { .. }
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
                AuthAction::Insert { table_name } => {
                    if allow_write {
                        if ctx.accessor.is_none() {
                            if let Ok(mut tables) = insert_tables.lock() {
                                tables.insert(table_name.to_ascii_lowercase());
                            }
                        }
                        Authorization::Allow
                    } else {
                        grant_flag.store(true, Ordering::Release);
                        Authorization::Deny
                    }
                }
                AuthAction::Update { .. }
                | AuthAction::Delete { .. }
                | AuthAction::CreateTable { .. }
                | AuthAction::CreateIndex { .. }
                | AuthAction::CreateView { .. }
                | AuthAction::CreateTrigger { .. }
                | AuthAction::DropTable { .. }
                | AuthAction::DropIndex { .. }
                | AuthAction::DropView { .. }
                | AuthAction::DropTrigger { .. }
                | AuthAction::AlterTable { .. } => {
                    if allow_write {
                        Authorization::Allow
                    } else {
                        grant_flag.store(true, Ordering::Release);
                        Authorization::Deny
                    }
                }
                // Enforce read grants directly at the SQLite authorizer layer: write-only
                // grants cannot execute SELECT, subqueries, INSERT ... SELECT, UPDATE ... FROM,
                // or recursive CTEs, while ordinary single-table UPDATE/DELETE predicates and
                // foreign-key checks remain permitted without returning rows.
                AuthAction::Select | AuthAction::Recursive => {
                    if allow_read {
                        Authorization::Allow
                    } else {
                        grant_flag.store(true, Ordering::Release);
                        Authorization::Deny
                    }
                }
                AuthAction::Read { .. } => {
                    // Trusted host statement templates (`sql.execute`) may reference columns
                    // in single-table DML predicates on write-only grants. Arbitrary local SQL
                    // (`sql.local_query`) requires a read grant to read any column (preventing
                    // WHERE-predicate exfiltration through affectedRows).
                    if allow_read || (allow_write && !local_query) {
                        Authorization::Allow
                    } else {
                        grant_flag.store(true, Ordering::Release);
                        Authorization::Deny
                    }
                }
                AuthAction::Function { .. } => Authorization::Allow,
                _ => {
                    admin_flag.store(true, Ordering::Release);
                    Authorization::Deny
                }
            }
        }));
    }
    let _auth_guard = AuthorizerGuard(db);

    let deadline = Instant::now() + timeout;
    let _active_dl_guard = active_deadline
        .as_ref()
        .map(|slot| ActiveDeadlineGuard::set(slot, deadline));
    let mem_budget = Arc::new(AtomicUsize::new(MAX_SQL_WORKING_BYTES));
    let deadline_guard = SqlDeadlineGuard::start_with_mem_budget(
        db,
        deadline,
        Some((Arc::clone(&mem_budget), page_size)),
    )?;
    #[cfg(test)]
    {
        LAST_SQL_MEM_LIMIT_HIT.with(|c| c.set(false));
        LAST_SQL_ROWS_FETCHED.with(|c| c.set(0));
        LAST_SQL_PEAK_MEM_DELTA.with(|c| c.set(0));
    }
    let timed_out = deadline_guard.timed_out_flag();
    let mem_limit_hit = deadline_guard.mem_limit_flag();
    let returning_limit_hit = Arc::new(AtomicBool::new(false));

    let map_sql_err = |err: rusqlite::Error| {
        if returning_limit_hit.load(Ordering::Acquire) || mem_limit_hit.load(Ordering::Acquire) {
            error("door-result-limit")
        } else if timed_out.load(Ordering::Acquire)
            || Instant::now() >= deadline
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

    let mut stmt = db.prepare(sql).map_err(&map_sql_err)?;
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
    if is_write && returns_rows {
        mem_budget.store(MAX_RETURNING_WORKING_BYTES, Ordering::Release);
    } else if returns_rows {
        mem_budget.store(MAX_RETURNING_WORKING_BYTES * 2, Ordering::Release);
    }

    let count = stmt.parameter_count();
    let supplied = params
        .as_array()
        .map_or_else(|| params.as_object().unwrap().len(), Vec::len);
    if count != supplied {
        return Err(invalid_action());
    }
    let mut consumed_keys: BTreeSet<String> = BTreeSet::new();
    for i in 1..=count {
        let param = if params.is_array() {
            &params[i - 1]
        } else {
            let map = params.as_object().ok_or_else(invalid_action)?;
            let (matched_key, val) = {
                let name = stmt.parameter_name(i).ok_or_else(invalid_action)?;
                let bare = &name[1..];
                let has_exact = map.contains_key(name);
                let has_bare = !bare.is_empty() && map.contains_key(bare);
                if has_exact && has_bare {
                    return Err(invalid_action());
                }
                if let Some(v) = map.get(name) {
                    (name.to_owned(), v)
                } else if let Some(v) = map.get(bare) {
                    (bare.to_owned(), v)
                } else {
                    return Err(invalid_action());
                }
            };
            // Reject duplicate consumption (e.g. `:x` and `@x` both mapping to `"x"`).
            if !consumed_keys.insert(matched_key) {
                return Err(invalid_action());
            }
            val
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

    // Track whether the current statement actually inserted a row into one of the
    // top-level INSERT target tables (SQLite retains sqlite3_last_insert_rowid() across
    // UPDATE/DELETE/ignored INSERTs and restores it after trigger inserts), and for
    // write statements returning rows (INSERT/UPDATE/DELETE ... RETURNING), bound
    // SQLite's pre-row-1 materialization directly via update_hook at MAX_SQL_ROWS.
    let inserted_rowids = Arc::new(Mutex::new(BTreeSet::<i64>::new()));
    let _update_guard = if is_write {
        let modified = Arc::new(AtomicUsize::new(0));
        let limit_flag = Arc::clone(&returning_limit_hit);
        let rowids_set = Arc::clone(&inserted_rowids);
        let insert_tables = top_level_insert_tables
            .lock()
            .map(|t| t.clone())
            .unwrap_or_default();
        let enforce_row_limit = returns_rows;
        let interrupt = db.get_interrupt_handle();
        db.update_hook(Some(
            move |action: Action, _: &str, table_name: &str, rowid: i64| {
                if action == Action::SQLITE_INSERT
                    && insert_tables.contains(&table_name.to_ascii_lowercase())
                {
                    if let Ok(mut ids) = rowids_set.lock() {
                        ids.insert(rowid);
                    }
                }
                if enforce_row_limit && modified.fetch_add(1, Ordering::Relaxed) >= MAX_SQL_ROWS {
                    limit_flag.store(true, Ordering::Release);
                    interrupt.interrupt();
                }
            },
        ));
        Some(UpdateHookGuard(db))
    } else {
        None
    };

    if !returns_rows {
        let raw_affected = stmt.raw_execute().map_err(&map_sql_err)?;
        if deadline_guard.is_timed_out() {
            return Err(error("door-timeout"));
        }
        // SQLite leaves sqlite3_changes() stale on DDL; report 0 for non-DML statements.
        let affected = if is_ddl { 0 } else { raw_affected };
        let current_rowid = db.last_insert_rowid();
        let last_insert_id = (is_write
            && !is_ddl
            && inserted_rowids
                .lock()
                .is_ok_and(|ids| ids.contains(&current_rowid)))
        .then_some(current_rowid);
        let wire_value = if local_query {
            json!({
                "columns": [],
                "rows": [],
                "rowCount": 0,
                "affectedRows": affected,
                "lastInsertId": last_insert_id
            })
        } else {
            json!({"affectedRows": affected})
        };
        return Ok(SqlExecution {
            columns: vec![],
            rows: vec![],
            affected_rows: Some(affected),
            wire_value,
            did_write: is_write,
        });
    }

    let names: Vec<_> = stmt.column_names().into_iter().map(String::from).collect();
    // For object-keyed `sql.execute`, reject duplicate column names instead of silently
    // overwriting earlier values. `sql.local_query` returns positional arrays + `columns`.
    if !local_query {
        let mut seen_cols: BTreeSet<&str> = BTreeSet::new();
        for col in &names {
            if !seen_cols.insert(col.as_str()) {
                return Err(invalid_action());
            }
        }
    }
    let mut result = vec![];
    let mut approx_bytes: usize = 96;
    for col in &names {
        approx_bytes = approx_bytes.saturating_add(exact_text_json_len(col).saturating_add(1));
        if approx_bytes > MAX_SQL_RESULT_BYTES {
            return Err(error("door-result-limit"));
        }
    }
    {
        let mut rows = stmt.raw_query();
        while let Some(row) = rows.next().map_err(&map_sql_err)? {
            #[cfg(test)]
            LAST_SQL_ROWS_FETCHED.with(|c| c.set(c.get() + 1));
            if returning_limit_hit.load(Ordering::Acquire) {
                return Err(error("door-result-limit"));
            }
            if deadline_guard.is_timed_out() {
                return Err(error("door-timeout"));
            }
            if result.len() >= MAX_SQL_ROWS {
                return Err(error("door-result-limit"));
            }
            approx_bytes = approx_bytes.saturating_add(3); // "{}," or "[],"
            if approx_bytes > MAX_SQL_RESULT_BYTES {
                return Err(error("door-result-limit"));
            }
            if local_query {
                // Two columns can share a name, and Python and Rust read them by position.
                let mut list = Vec::with_capacity(names.len());
                for i in 0..names.len() {
                    let cell = row.get_ref(i).map_err(&map_sql_err)?;
                    let val =
                        bounded_cell_to_json(cell, None, &mut approx_bytes, MAX_SQL_RESULT_BYTES)?;
                    list.push(val);
                }
                result.push(Value::Array(list));
            } else {
                let mut item = serde_json::Map::new();
                for (i, name) in names.iter().enumerate() {
                    let cell = row.get_ref(i).map_err(&map_sql_err)?;
                    let val = bounded_cell_to_json(
                        cell,
                        Some(name),
                        &mut approx_bytes,
                        MAX_SQL_RESULT_BYTES,
                    )?;
                    item.insert(name.clone(), val);
                }
                result.push(Value::Object(item));
            }
        }
    }
    if returning_limit_hit.load(Ordering::Acquire) {
        return Err(error("door-result-limit"));
    }
    if deadline_guard.is_timed_out() {
        return Err(error("door-timeout"));
    }
    let row_count = result.len();
    let affected_rows = (is_write && !is_ddl).then(|| db.changes() as usize);
    let wire_value = if local_query {
        let current_rowid = db.last_insert_rowid();
        let last_insert_id = (affected_rows.is_some()
            && inserted_rowids
                .lock()
                .is_ok_and(|ids| ids.contains(&current_rowid)))
        .then_some(current_rowid);
        json!({
            "columns": names.clone(),
            "rows": result.clone(),
            "rowCount": row_count,
            "affectedRows": affected_rows.unwrap_or(0),
            "lastInsertId": last_insert_id
        })
    } else {
        Value::Array(result.clone())
    };
    Ok(SqlExecution {
        columns: names,
        rows: result,
        affected_rows,
        wire_value,
        did_write: is_write,
    })
}

fn snapshot_connection(
    conn: &Connection,
    deadline: Instant,
    remaining_tables: &mut usize,
    remaining_rows: &mut usize,
    used_bytes: &mut usize,
) -> io::Result<BTreeMap<String, Vec<Value>>> {
    let page_size: usize = conn
        .pragma_query_value(None, "page_size", |row| row.get::<_, i64>(0))
        .ok()
        .and_then(|v| usize::try_from(v).ok())
        .filter(|v| *v > 0)
        .unwrap_or(4096);
    let mem_budget = Arc::new(AtomicUsize::new(MAX_RETURNING_WORKING_BYTES));
    let guard =
        SqlDeadlineGuard::start_with_mem_budget(conn, deadline, Some((mem_budget, page_size)))?;
    let timed_out = guard.timed_out_flag();
    let mem_limit_hit = guard.mem_limit_flag();
    let mut tables = BTreeMap::new();
    // Use GLOB 'sqlite_*' (literal underscore) instead of LIKE 'sqlite_%' (wildcard underscore)
    // and query main.sqlite_master explicitly.
    let table_limit = remaining_tables.saturating_add(1);
    let list_sql = format!(
        "SELECT name FROM main.sqlite_master WHERE type = 'table' AND name NOT GLOB 'sqlite_*' ORDER BY name LIMIT {table_limit}"
    );
    let mut list_stmt = conn
        .prepare(&list_sql)
        .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
    let mut name_rows = list_stmt
        .query([])
        .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
    let mut table_names = Vec::new();
    while let Some(row) = name_rows
        .next()
        .map_err(|e| map_deadline_err(e, &timed_out, deadline))?
    {
        if guard.is_timed_out() {
            return Err(error("door-timeout"));
        }
        if *remaining_tables == 0 {
            return Err(error("door-result-limit"));
        }
        *remaining_tables -= 1;
        let name: String = row
            .get(0)
            .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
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
        // Schema-qualify with main."..." and only ORDER BY an unshadowed internal rowid
        // alias so a user-defined unindexed `rowid` column cannot force a giant temp sort.
        let fallback_sql = format!(r#"SELECT * FROM main."{escaped}" LIMIT {limit}"#);
        let mut stmt = if let Some(rowid_col) =
            resolve_unshadowed_rowid_col(conn, &table, &timed_out, deadline)?
        {
            let ordered_sql =
                format!(r#"SELECT * FROM main."{escaped}" ORDER BY {rowid_col} LIMIT {limit}"#);
            match conn.prepare(&ordered_sql) {
                Ok(s) => s,
                Err(_) => conn.prepare(&fallback_sql).map_err(|e| {
                    if mem_limit_hit.load(Ordering::Acquire) {
                        error("door-result-limit")
                    } else {
                        map_deadline_err(e, &timed_out, deadline)
                    }
                })?,
            }
        } else {
            conn.prepare(&fallback_sql).map_err(|e| {
                if mem_limit_hit.load(Ordering::Acquire) {
                    error("door-result-limit")
                } else {
                    map_deadline_err(e, &timed_out, deadline)
                }
            })?
        };
        let col_names: Vec<String> = stmt.column_names().into_iter().map(String::from).collect();
        let mut rows = stmt
            .query([])
            .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
        let mut items = Vec::new();
        while let Some(row) = rows
            .next()
            .map_err(|e| map_deadline_err(e, &timed_out, deadline))?
        {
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
                    .map_err(|e| map_deadline_err(e, &timed_out, deadline))?;
                let val = bounded_cell_to_json(cell, Some(col), used_bytes, MAX_SNAPSHOT_BYTES)?;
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
    fn fault_injected_second_db_commit_failure_restores_first_db_and_recovery_failure_poisons_pool()
    {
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
        pool.mark_dirty("db1");
        pool.dbs["db2"]
            .conn
            .execute("INSERT INTO items (id, v) VALUES (2, 'boom')", [])
            .unwrap();
        pool.mark_dirty("db2");

        // 1. Simulate commit failure on db2 AFTER db1 already released its outermost savepoint.
        let err = pool
            .savepoint_release_with_hooks(
                "pdd_turn",
                |name, _| {
                    if name == "db2" {
                        Err(error("door-db-operation-failed"))
                    } else {
                        Ok(())
                    }
                },
                |_, _| Ok(()),
            )
            .unwrap_err();
        assert_eq!(err.to_string(), "door-db-operation-failed");
        assert_eq!(pool.savepoint_depth, 0);
        assert!(!pool.poisoned);

        let snap = pool.snapshot_tables().unwrap();
        assert_eq!(
            snap["db1"]["items"],
            vec![json!({"id": 1, "v": "initial"})],
            "db1 must be atomically restored to its pre-transaction state"
        );
        assert_eq!(snap["db2"]["items"], Vec::<Value>::new());

        // 2. Simulate restoration failure itself -> pool MUST become poisoned and refuse reuse!
        pool.savepoint_begin("pdd_turn").unwrap();
        pool.dbs["db1"]
            .conn
            .execute("INSERT INTO items (id, v) VALUES (3, 'x')", [])
            .unwrap();
        pool.mark_dirty("db1");
        pool.dbs["db2"]
            .conn
            .execute("INSERT INTO items (id, v) VALUES (3, 'y')", [])
            .unwrap();
        pool.mark_dirty("db2");
        let err2 = pool
            .savepoint_release_with_hooks(
                "pdd_turn",
                |name, _| {
                    if name == "db2" {
                        Err(error("door-db-operation-failed"))
                    } else {
                        Ok(())
                    }
                },
                |name, _| {
                    if name == "db1" {
                        Err(error("door-db-operation-failed"))
                    } else {
                        Ok(())
                    }
                },
            )
            .unwrap_err();
        assert_eq!(err2.to_string(), "door-db-operation-failed");
        assert!(pool.poisoned, "unconfirmed recovery must poison the pool");
        assert_eq!(
            pool.savepoint_begin("pdd_turn").unwrap_err().to_string(),
            "door-db-operation-failed"
        );
    }

    #[test]
    fn single_dirty_db_releases_last_so_unchanged_db_failure_rolls_back_cleanly() {
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let resources = BTreeMap::from([
            (
                "a_dirty".into(),
                DatabaseResource {
                    seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, v TEXT NOT NULL);".into(),
                    source_path: None,
                    grants: rw,
                },
            ),
            (
                "z_clean".into(),
                DatabaseResource {
                    seed: "CREATE TABLE other (id INTEGER PRIMARY KEY);".into(),
                    source_path: None,
                    grants: rw,
                },
            ),
        ]);
        let mut pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();
        pool.savepoint_begin("pdd_turn").unwrap();
        pool.dbs["a_dirty"]
            .conn
            .execute("INSERT INTO items (id, v) VALUES (1, 'uncommitted')", [])
            .unwrap();
        pool.mark_dirty("a_dirty");

        // Even though `a_dirty` sorts alphabetically before `z_clean`, `z_clean` MUST release
        // first so a failure on `z_clean` rolls back `a_dirty` cleanly with zero partial writes.
        let err = pool
            .savepoint_release_with_hooks(
                "pdd_turn",
                |name, _| {
                    if name == "z_clean" {
                        Err(error("door-db-operation-failed"))
                    } else {
                        Ok(())
                    }
                },
                |_, _| Ok(()),
            )
            .unwrap_err();
        assert_eq!(err.to_string(), "door-db-operation-failed");
        let snap = pool.snapshot_tables().unwrap();
        assert_eq!(snap["a_dirty"]["items"], Vec::<Value>::new());
    }

    #[test]
    fn pre_existing_orphan_row_does_not_block_unrelated_commits_while_new_deferred_fk_does() {
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let resources = BTreeMap::from([(
            "app".into(),
            DatabaseResource {
                seed: "PRAGMA foreign_keys = OFF;
                       CREATE TABLE parents (id INTEGER PRIMARY KEY);
                       CREATE TABLE children (
                         id INTEGER PRIMARY KEY,
                         parent_id INTEGER NOT NULL REFERENCES parents(id) DEFERRABLE INITIALLY DEFERRED
                       );
                       CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT NOT NULL);
                       INSERT INTO children (id, parent_id) VALUES (1, 999);
                       PRAGMA foreign_keys = ON;"
                    .into(),
                source_path: None,
                grants: rw,
            },
        )]);
        let mut pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();

        // Pre-existing orphan row MUST NOT block a kept commit to `notes`!
        pool.savepoint_begin("pdd_turn").unwrap();
        pool.dbs["app"]
            .conn
            .execute("INSERT INTO notes (id, body) VALUES (1, 'ok')", [])
            .unwrap();
        pool.mark_dirty("app");
        pool.savepoint_release("pdd_turn").unwrap();
        let snap = pool.snapshot_tables().unwrap();
        assert_eq!(snap["app"]["notes"], vec![json!({"id": 1, "body": "ok"})]);

        // Adding a NEW deferred FK violation in this transaction MUST still fail and roll back!
        pool.savepoint_begin("pdd_turn").unwrap();
        pool.dbs["app"]
            .conn
            .execute("INSERT INTO children (id, parent_id) VALUES (2, 888)", [])
            .unwrap();
        pool.mark_dirty("app");
        assert_eq!(
            pool.savepoint_release("pdd_turn").unwrap_err().to_string(),
            "door-db-operation-failed"
        );
        let snap2 = pool.snapshot_tables().unwrap();
        assert_eq!(snap2["app"]["children"].len(), 1);
    }

    #[test]
    fn returning_materialization_aborts_at_row_limit_without_db_growth() {
        let conn = Connection::open_in_memory().unwrap();
        conn.execute_batch(
            "CREATE TABLE big (id INTEGER PRIMARY KEY, val INTEGER NOT NULL);
             WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < 10500)
             INSERT INTO big (id, val) SELECT x, 0 FROM c;",
        )
        .unwrap();
        let rw = DbGrants {
            read: true,
            write: true,
        };
        // UPDATE in-place has zero DB growth; RETURNING would materialize 10,500 rows before row 1.
        let err = execute_sql(
            &conn,
            "UPDATE big SET val = val + 1 RETURNING id, val",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .err()
        .unwrap();
        assert_eq!(err.to_string(), "door-result-limit");
    }

    #[test]
    fn direct_sql_watchdog_interrupts_slow_query_zero_timeout_and_unicode_cte() {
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
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::ZERO,
                active_deadline: None,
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
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_millis(50),
                active_deadline: None,
            },
        )
        .err()
        .unwrap();
        assert_eq!(slow_err.to_string(), "door-timeout");
        assert!(started.elapsed() < Duration::from_secs(2));

        // Unicode CTE identifier is accepted and executes cleanly.
        let unicode = execute_sql(
            &conn,
            "WITH données AS (SELECT 42 AS n) SELECT n FROM données",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap();
        assert_eq!(unicode.columns, vec!["n"]);
        assert_eq!(unicode.rows, vec![json!([42])]);

        // DDL reports affected_rows = 0 (not stale DML changes) and TEMP DDL is denied by authorizer.
        execute_sql(
            &conn,
            "CREATE TABLE t1 (id INTEGER PRIMARY KEY)",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap();
        execute_sql(
            &conn,
            "INSERT INTO t1 VALUES (1)",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap();
        let ddl = execute_sql(
            &conn,
            "CREATE TABLE t2 (id INTEGER PRIMARY KEY)",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap();
        assert_eq!(ddl.affected_rows, Some(0));

        let temp_err = execute_sql(
            &conn,
            "CREATE TEMP TABLE shadow (id INTEGER)",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .err()
        .unwrap();
        assert_eq!(temp_err.to_string(), "door-invalid-action");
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

    #[test]
    fn without_rowid_returning_materialization_aborts_under_working_memory_cap() {
        let mut resources = BTreeMap::new();
        resources.insert(
            "mem".into(),
            DatabaseResource {
                seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, payload BLOB) WITHOUT ROWID;"
                    .into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        let pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();
        let mounted = &pool.dbs["mem"];
        // Seed 250 rows with 50 KiB payloads (~12.5 MiB total >> 4 MiB RETURNING budget).
        mounted.conn.execute_batch("BEGIN").unwrap();
        for i in 0..250i64 {
            mounted
                .conn
                .execute(
                    "INSERT INTO items (id, payload) VALUES (?1, zeroblob(50000))",
                    [i],
                )
                .unwrap();
        }
        mounted.conn.execute_batch("COMMIT").unwrap();

        let err = execute_sql(
            &mounted.conn,
            "UPDATE items SET payload = zeroblob(50000) RETURNING id, payload",
            &json!([]),
            SqlExecOptions {
                grants: DbGrants {
                    read: true,
                    write: true,
                },
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: Some(Arc::clone(&mounted.active_deadline)),
            },
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "door-result-limit");
        assert!(
            LAST_SQL_MEM_LIMIT_HIT.with(std::cell::Cell::get),
            "working-memory watchdog must abort BEFORE row serialization"
        );
        assert_eq!(
            LAST_SQL_ROWS_FETCHED.with(std::cell::Cell::get),
            0,
            "RETURNING statement must abort before emitting row #1"
        );
        let peak = LAST_SQL_PEAK_MEM_DELTA.with(std::cell::Cell::get);
        assert!(
            peak <= MAX_RETURNING_WORKING_BYTES + 2 * 1024 * 1024,
            "peak SQLite working memory delta ({peak} bytes) must stay tightly bounded near 4 MiB cap"
        );
    }

    #[test]
    fn without_rowid_deferred_fk_ambiguous_violation_fails_closed() {
        let mut resources = BTreeMap::new();
        resources.insert(
            "app".into(),
            DatabaseResource {
                seed: "PRAGMA foreign_keys = OFF;
                       CREATE TABLE parents (id INTEGER PRIMARY KEY);
                       INSERT INTO parents VALUES (1);
                       CREATE TABLE kids (
                         code TEXT PRIMARY KEY,
                         parent_id INTEGER NOT NULL REFERENCES parents(id) DEFERRABLE INITIALLY DEFERRED
                       ) WITHOUT ROWID;
                       INSERT INTO kids VALUES ('a', 999);
                       PRAGMA foreign_keys = ON;".into(),
                source_path: None,
                grants: DbGrants { read: true, write: true },
            },
        );
        let mut pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();
        // Replacing an existing orphan in a WITHOUT ROWID table leaves an ambiguous NULL-rowid
        // violation -> must fail closed and roll back!
        pool.savepoint_begin("tx_wr").unwrap();
        pool.dbs["app"]
            .conn
            .execute("DELETE FROM kids WHERE code = 'a'", [])
            .unwrap();
        pool.dbs["app"]
            .conn
            .execute("INSERT INTO kids VALUES ('b', 888)", [])
            .unwrap();
        pool.mark_dirty("app");
        assert_eq!(
            pool.savepoint_release("tx_wr").unwrap_err().to_string(),
            "door-db-operation-failed"
        );
        let code: String = pool.dbs["app"]
            .conn
            .query_row("SELECT code FROM kids", [], |r| r.get(0))
            .unwrap();
        assert_eq!(
            code, "a",
            "rollback must restore pre-tx WITHOUT ROWID orphan"
        );

        // Repairing ALL WITHOUT ROWID violations cleanly succeeds!
        pool.savepoint_begin("tx_repair").unwrap();
        pool.dbs["app"]
            .conn
            .execute("UPDATE kids SET parent_id = 1 WHERE code = 'a'", [])
            .unwrap();
        pool.mark_dirty("app");
        pool.savepoint_release("tx_repair").unwrap();
    }

    #[test]
    fn named_sql_params_reject_ambiguous_prefix_collision_and_strict_fixed_time() {
        assert_eq!(
            parse_fixed_time("2026-01-01 00:00:00Z")
                .unwrap_err()
                .to_string(),
            "door-invalid-setup"
        );
        assert_eq!(
            parse_fixed_time("2026-01-01T00:00:00.1234567890Z")
                .unwrap_err()
                .to_string(),
            "door-invalid-setup"
        );
        assert!(parse_fixed_time("2026-01-01T00:00:00.123456789Z").is_ok());

        let dt = parse_fixed_time("2026-01-15T12:00:00Z").unwrap();
        let pool = DbPool::open(
            &BTreeMap::new(),
            "",
            Some(dt),
            Some("2026-01-15T12:00:00Z"),
            Duration::from_secs(5),
        )
        .unwrap();
        let mounted = &pool.dbs["default"];
        let rw = DbGrants {
            read: true,
            write: true,
        };
        // :x and @x both resolving to bare "x" while "y" is unused must be rejected.
        let err = execute_sql(
            &mounted.conn,
            "SELECT :x + @x AS sum",
            &json!({"x": 2, "y": 99}),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "door-invalid-action");
        // Distinct exact prefixed keys :x and @x work cleanly.
        let ok = execute_sql(
            &mounted.conn,
            "SELECT :x + @x AS sum",
            &json!({":x": 2, "@x": 5}),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap();
        assert_eq!(ok.columns, vec!["sum"]);
        assert_eq!(ok.rows, vec![json!([7])]);
        // Explicit UTC provenance in SQLite helper keeps datetime('now') consistent.
        let clock_ok = execute_sql(
            &mounted.conn,
            "SELECT datetime('now') AS a, datetime('now', '+1 hour') AS b",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap();
        assert_eq!(clock_ok.columns, vec!["a", "b"]);
        assert_eq!(
            clock_ok.rows,
            vec![json!(["2026-01-15 12:00:00", "2026-01-15 13:00:00"])]
        );
    }

    #[test]
    fn deferred_fk_repair_plus_new_orphan_cancellation_is_caught_and_rolled_back() {
        // Seed a DB with ONE pre-existing orphan row (child id=1 -> missing parent 999).
        let mut resources = BTreeMap::new();
        resources.insert(
            "app".into(),
            DatabaseResource {
                seed: "PRAGMA foreign_keys = OFF;
                       CREATE TABLE parents (id INTEGER PRIMARY KEY);
                       INSERT INTO parents VALUES (1);
                       CREATE TABLE children (
                         id INTEGER PRIMARY KEY,
                         parent_id INTEGER NOT NULL REFERENCES parents(id) DEFERRABLE INITIALLY DEFERRED
                       );
                       INSERT INTO children VALUES (1, 999);
                       PRAGMA foreign_keys = ON;"
                    .into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        let mut pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();
        assert!(!pool.dbs["app"].preexisting_fk_clean);

        // Transaction deletes the pre-existing orphan (id=1) AND inserts a NEW orphan (id=2 -> 888).
        // SQLite's deferred FK counter alone can cancel these out, so bounded foreign_key_check
        // multiset comparison MUST catch the newly introduced violation and roll back!
        pool.savepoint_begin("tx_cancel").unwrap();
        pool.dbs["app"]
            .conn
            .execute("DELETE FROM children WHERE id = 1", [])
            .unwrap();
        pool.dbs["app"]
            .conn
            .execute("INSERT INTO children VALUES (2, 888)", [])
            .unwrap();
        pool.mark_dirty("app");
        let err = pool.savepoint_release("tx_cancel").unwrap_err();
        assert_eq!(err.to_string(), "door-db-operation-failed");

        // Confirm rollback restored the pre-tx state (id=1 present, id=2 absent).
        let ids: Vec<i64> = {
            let mut stmt = pool.dbs["app"]
                .conn
                .prepare("SELECT id FROM children ORDER BY id")
                .unwrap();
            stmt.query_map([], |r| r.get(0))
                .unwrap()
                .map(|r| r.unwrap())
                .collect()
        };
        assert_eq!(ids, vec![1]);
    }

    #[test]
    fn round7_seed_attach_blocked_changed_orphan_value_caught_and_duplicate_columns_rejected() {
        // P1-02: Seed SQL attempting ATTACH DATABASE is rejected at initialization.
        let mut bad_res = BTreeMap::new();
        bad_res.insert(
            "bad".into(),
            DatabaseResource {
                seed: "ATTACH DATABASE ':memory:' AS ext; CREATE TABLE ext.x (id INT);".into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        assert_eq!(
            DbPool::open(&bad_res, "", None, None, Duration::from_secs(5))
                .err()
                .unwrap()
                .to_string(),
            "door-db-operation-failed"
        );

        // P1-05: Two pre-existing orphans; repairing row 2 while altering row 1's invalid FK
        // value from 999 -> 888 MUST be caught and rolled back!
        let mut fk_res = BTreeMap::new();
        fk_res.insert(
            "app".into(),
            DatabaseResource {
                seed: "PRAGMA foreign_keys = OFF;
                       CREATE TABLE parents (id INTEGER PRIMARY KEY);
                       INSERT INTO parents VALUES (1);
                       CREATE TABLE children (
                         id INTEGER PRIMARY KEY,
                         parent_id INTEGER NOT NULL REFERENCES parents(id) DEFERRABLE INITIALLY DEFERRED
                       );
                       INSERT INTO children VALUES (1, 999), (2, 999);
                       PRAGMA foreign_keys = ON;"
                    .into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        let mut pool = DbPool::open(&fk_res, "", None, None, Duration::from_secs(5)).unwrap();
        pool.savepoint_begin("tx_mutate_orphan").unwrap();
        pool.dbs["app"]
            .conn
            .execute("UPDATE children SET parent_id = 888 WHERE id = 1", [])
            .unwrap();
        pool.dbs["app"]
            .conn
            .execute("UPDATE children SET parent_id = 1 WHERE id = 2", [])
            .unwrap();
        pool.mark_dirty("app");
        assert_eq!(
            pool.savepoint_release("tx_mutate_orphan")
                .unwrap_err()
                .to_string(),
            "door-db-operation-failed"
        );
        let p1: i64 = pool.dbs["app"]
            .conn
            .query_row("SELECT parent_id FROM children WHERE id = 1", [], |r| {
                r.get(0)
            })
            .unwrap();
        assert_eq!(p1, 999, "altered orphan must be rolled back");

        // P2-08: Duplicate result column names are rejected instead of silently overwritten.
        let rw = DbGrants {
            read: true,
            write: true,
        };
        // Positional `sql.local_query` preserves duplicate column names cleanly...
        let dup_local = execute_sql(
            &pool.dbs["app"].conn,
            "SELECT 1 AS dup, 2 AS dup",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap();
        assert_eq!(dup_local.columns, vec!["dup", "dup"]);
        assert_eq!(dup_local.rows, vec![json!([1, 2])]);
        // ...while object-keyed `sql.execute` still rejects duplicate column names!
        let dup_err = execute_sql(
            &pool.dbs["app"].conn,
            "SELECT 1 AS dup, 2 AS dup",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: false,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap_err();
        assert_eq!(dup_err.to_string(), "door-invalid-action");
    }

    #[test]
    fn local_query_last_insert_id_only_reports_current_insert() {
        let mut dbs = BTreeMap::new();
        dbs.insert(
            "app".into(),
            DatabaseResource {
                seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT NOT NULL); CREATE TABLE audit (id INTEGER PRIMARY KEY AUTOINCREMENT, item_id INTEGER NOT NULL); CREATE TRIGGER trg_items_upd AFTER UPDATE ON items BEGIN INSERT INTO audit(item_id) VALUES (NEW.id); END;".into(),
                source_path: None,
                grants: DbGrants {
                    read: true,
                    write: true,
                },
            },
        );
        let pool = DbPool::open(&dbs, "", None, None, Duration::from_secs(5)).unwrap();
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let run = |sql: &str| {
            execute_sql(
                &pool.dbs["app"].conn,
                sql,
                &json!([]),
                SqlExecOptions {
                    grants: rw,
                    enforce_single_stmt: true,
                    local_query: true,
                    timeout: Duration::from_secs(5),
                    active_deadline: None,
                },
            )
            .unwrap()
            .wire_value
        };

        let ins = run("INSERT INTO items (id, name) VALUES (17, 'tea')");
        assert_eq!(ins["lastInsertId"], json!(17));

        let upd = run("UPDATE items SET name = 'coffee' WHERE id = 17");
        assert_eq!(upd["affectedRows"], json!(1));
        assert_eq!(upd["lastInsertId"], Value::Null);

        let upd_ret = run("UPDATE items SET name = 'cocoa' WHERE id = 17 RETURNING id");
        assert_eq!(upd_ret["rows"], json!([[17]]));
        assert_eq!(upd_ret["lastInsertId"], Value::Null);

        let ignored = run("INSERT OR IGNORE INTO items (id, name) VALUES (17, 'dup')");
        assert_eq!(ignored["affectedRows"], json!(0));
        assert_eq!(ignored["lastInsertId"], Value::Null);

        let conflict_upd = run(
            "INSERT INTO items (id, name) VALUES (17, 'upsert') ON CONFLICT(id) DO UPDATE SET name = excluded.name",
        );
        assert_eq!(conflict_upd["lastInsertId"], Value::Null);

        let del = run("DELETE FROM items WHERE id = 17");
        assert_eq!(del["affectedRows"], json!(1));
        assert_eq!(del["lastInsertId"], Value::Null);

        let ins_ret = run("INSERT INTO items (id, name) VALUES (42, 'matcha') RETURNING id");
        assert_eq!(ins_ret["rows"], json!([[42]]));
        assert_eq!(ins_ret["lastInsertId"], json!(42));

        // AFTER UPDATE trigger inserting into audit must not cause an UPSERT conflict update
        // to report an earlier insert's row ID!
        let re_ins = run("INSERT INTO items (id, name) VALUES (17, 'tea')");
        assert_eq!(re_ins["lastInsertId"], json!(17));
        let re_ins2 = run("INSERT INTO items (id, name) VALUES (55, 'oolong')");
        assert_eq!(re_ins2["lastInsertId"], json!(55));
        let upsert_with_trg = run(
            "INSERT INTO items (id, name) VALUES (17, 'earl-grey') ON CONFLICT(id) DO UPDATE SET name = excluded.name",
        );
        assert_eq!(
            upsert_with_trg["lastInsertId"],
            Value::Null,
            "UPSERT conflict update firing an AFTER UPDATE audit-insert trigger must report null"
        );

        // Self-table AFTER INSERT trigger inserting a child row into the same table must preserve
        // SQLite's restored caller rowid (1), NOT the trigger's child rowid (2)!
        let mut nodes_dbs = BTreeMap::new();
        nodes_dbs.insert(
            "tree".into(),
            DatabaseResource {
                seed: "CREATE TABLE nodes (id INTEGER PRIMARY KEY AUTOINCREMENT, parent INTEGER); CREATE TRIGGER trg_child AFTER INSERT ON nodes WHEN NEW.parent IS NULL BEGIN INSERT INTO nodes(parent) VALUES (NEW.id); END;".into(),
                source_path: None,
                grants: rw,
            },
        );
        let tree_pool = DbPool::open(&nodes_dbs, "", None, None, Duration::from_secs(5)).unwrap();
        let ins_node = execute_sql(
            &tree_pool.dbs["tree"].conn,
            "INSERT INTO nodes DEFAULT VALUES",
            &json!([]),
            SqlExecOptions {
                grants: rw,
                enforce_single_stmt: true,
                local_query: true,
                timeout: Duration::from_secs(5),
                active_deadline: None,
            },
        )
        .unwrap()
        .wire_value;
        assert_eq!(
            ins_node["lastInsertId"],
            json!(1),
            "self-table AFTER INSERT trigger must not overwrite caller's lastInsertId"
        );
    }

    #[test]
    fn local_query_transactions_commit_rollback_savepoints_and_enforce_guards() {
        let rw = DbGrants {
            read: true,
            write: true,
        };
        let ro = DbGrants {
            read: true,
            write: false,
        };
        let wo = DbGrants {
            read: false,
            write: true,
        };
        let none = DbGrants {
            read: false,
            write: false,
        };
        let resources = BTreeMap::from([
            (
                "shop".into(),
                DatabaseResource {
                    seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT NOT NULL);".into(),
                    source_path: None,
                    grants: rw,
                },
            ),
            (
                "ro_db".into(),
                DatabaseResource {
                    seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT NOT NULL); INSERT INTO items VALUES (1, 'tea');".into(),
                    source_path: None,
                    grants: ro,
                },
            ),
            (
                "wo_db".into(),
                DatabaseResource {
                    seed: "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT NOT NULL);".into(),
                    source_path: None,
                    grants: wo,
                },
            ),
        ]);
        let mut pool = DbPool::open(&resources, "", None, None, Duration::from_secs(5)).unwrap();

        let exec = |pool: &mut DbPool, res: &str, sql: &str, params: Value, grants: DbGrants| {
            pool.execute_local_query(res, sql, &params, grants, Duration::from_secs(5))
        };

        // 1. Inside an enclosing host savepoint (`pdd_turn`), BEGIN/COMMIT/END/ROLLBACK/SAVEPOINT work.
        pool.savepoint_begin("pdd_turn").unwrap();
        let begin_res = exec(
            &mut pool,
            "shop",
            "BEGIN IMMEDIATE TRANSACTION;",
            json!([]),
            rw,
        )
        .unwrap();
        assert!(!begin_res.did_write);
        assert_eq!(begin_res.wire_value["affectedRows"], json!(0));
        assert_eq!(begin_res.wire_value["lastInsertId"], Value::Null);
        // Double BEGIN at same host scope fails like SQLite.
        assert_eq!(
            exec(&mut pool, "shop", "BEGIN", json!([]), rw)
                .unwrap_err()
                .to_string(),
            "door-db-operation-failed"
        );
        exec(
            &mut pool,
            "shop",
            "INSERT INTO items VALUES (1, 'tea')",
            json!([]),
            rw,
        )
        .unwrap();
        // User SAVEPOINT colliding with Host savepoint name `pdd_turn` is safely namespaced.
        exec(&mut pool, "shop", "SAVEPOINT pdd_turn", json!([]), rw).unwrap();
        exec(
            &mut pool,
            "shop",
            "INSERT INTO items VALUES (2, 'milk')",
            json!([]),
            rw,
        )
        .unwrap();
        exec(
            &mut pool,
            "shop",
            "ROLLBACK TRANSACTION TO SAVEPOINT pdd_turn",
            json!([]),
            rw,
        )
        .unwrap();
        exec(
            &mut pool,
            "shop",
            "RELEASE SAVEPOINT pdd_turn",
            json!([]),
            rw,
        )
        .unwrap();
        exec(&mut pool, "shop", "COMMIT TRANSACTION", json!([]), rw).unwrap();

        let rows = exec(
            &mut pool,
            "shop",
            "SELECT id, name FROM items ORDER BY id",
            json!([]),
            rw,
        )
        .unwrap();
        assert_eq!(rows.rows, vec![json!([1, "tea"])]);

        // 2. BEGIN DEFERRED + write + ROLLBACK discards only the transaction writes.
        exec(&mut pool, "shop", "BEGIN DEFERRED", json!([]), rw).unwrap();
        exec(
            &mut pool,
            "shop",
            "INSERT INTO items VALUES (3, 'sugar')",
            json!([]),
            rw,
        )
        .unwrap();
        exec(&mut pool, "shop", "ROLLBACK", json!([]), rw).unwrap();
        let after_rb = exec(
            &mut pool,
            "shop",
            "SELECT id FROM items ORDER BY id",
            json!([]),
            rw,
        )
        .unwrap();
        assert_eq!(after_rb.rows, vec![json!([1])]);

        // 3. COMMIT or ROLLBACK without active transaction fails cleanly.
        assert_eq!(
            exec(&mut pool, "shop", "COMMIT", json!([]), rw)
                .unwrap_err()
                .to_string(),
            "door-db-operation-failed"
        );
        assert_eq!(
            exec(&mut pool, "shop", "ROLLBACK", json!([]), rw)
                .unwrap_err()
                .to_string(),
            "door-db-operation-failed"
        );
        assert_eq!(
            exec(&mut pool, "shop", "RELEASE missing_sp", json!([]), rw)
                .unwrap_err()
                .to_string(),
            "door-db-operation-failed"
        );
        assert_eq!(
            exec(&mut pool, "shop", "ROLLBACK TO missing_sp", json!([]), rw)
                .unwrap_err()
                .to_string(),
            "door-db-operation-failed"
        );

        // 4. Dangling uncommitted BEGIN is rolled back on host savepoint release (never silently committed).
        exec(&mut pool, "shop", "BEGIN", json!([]), rw).unwrap();
        exec(
            &mut pool,
            "shop",
            "INSERT INTO items VALUES (4, 'uncommitted')",
            json!([]),
            rw,
        )
        .unwrap();
        pool.savepoint_release("pdd_turn").unwrap();
        let after_release = exec(
            &mut pool,
            "shop",
            "SELECT id FROM items ORDER BY id",
            json!([]),
            rw,
        )
        .unwrap();
        assert_eq!(after_release.rows, vec![json!([1])]);

        // 5. Outer host savepoint rollback (comparison_only) still rolls back user COMMITted writes!
        pool.savepoint_begin("pdd_turn").unwrap();
        exec(&mut pool, "shop", "BEGIN", json!([]), rw).unwrap();
        exec(
            &mut pool,
            "shop",
            "INSERT INTO items VALUES (5, 'ephemeral')",
            json!([]),
            rw,
        )
        .unwrap();
        exec(&mut pool, "shop", "END TRANSACTION", json!([]), rw).unwrap();
        pool.savepoint_rollback("pdd_turn").unwrap();
        let after_host_rb = exec(
            &mut pool,
            "shop",
            "SELECT id FROM items ORDER BY id",
            json!([]),
            rw,
        )
        .unwrap();
        assert_eq!(after_host_rb.rows, vec![json!([1])]);

        // 6. Multi-statement, bad syntax, and non-empty params are rejected with `door-invalid-action`.
        for bad_sql in [
            "BEGIN; INSERT INTO items VALUES (9, 'x')",
            "BEGIN BOGUS",
            "COMMIT EXTRA",
            "ROLLBACK TO",
            "SAVEPOINT a b",
        ] {
            assert_eq!(
                exec(&mut pool, "shop", bad_sql, json!([]), rw)
                    .unwrap_err()
                    .to_string(),
                "door-invalid-action",
                "bad txn sql must be rejected: {bad_sql}"
            );
        }
        assert_eq!(
            exec(&mut pool, "shop", "BEGIN", json!([1]), rw)
                .unwrap_err()
                .to_string(),
            "door-invalid-action"
        );

        // 7. Read-only, write-only, and zero-grant enforcement inside user transactions.
        pool.savepoint_begin("pdd_turn").unwrap();
        exec(&mut pool, "ro_db", "BEGIN", json!([]), ro).unwrap();
        let ro_sel = exec(&mut pool, "ro_db", "SELECT name FROM items", json!([]), ro).unwrap();
        assert_eq!(ro_sel.rows, vec![json!(["tea"])]);
        assert_eq!(
            exec(
                &mut pool,
                "ro_db",
                "INSERT INTO items VALUES (2, 'bad')",
                json!([]),
                ro
            )
            .unwrap_err()
            .to_string(),
            "door-sql-grant-denied"
        );
        exec(&mut pool, "ro_db", "COMMIT", json!([]), ro).unwrap();

        exec(&mut pool, "wo_db", "BEGIN", json!([]), wo).unwrap();
        exec(
            &mut pool,
            "wo_db",
            "INSERT INTO items VALUES (2, 'ok')",
            json!([]),
            wo,
        )
        .unwrap();
        assert_eq!(
            exec(&mut pool, "wo_db", "SELECT id FROM items", json!([]), wo)
                .unwrap_err()
                .to_string(),
            "door-sql-grant-denied"
        );
        exec(&mut pool, "wo_db", "COMMIT", json!([]), wo).unwrap();
        assert_eq!(
            exec(&mut pool, "shop", "BEGIN", json!([]), none)
                .unwrap_err()
                .to_string(),
            "door-sql-grant-denied"
        );
        pool.savepoint_release("pdd_turn").unwrap();
    }
}

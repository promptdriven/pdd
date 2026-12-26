// Prompt: prompts/cli/code-space-jit.prompt.md

use super::executor::error;
use chrono::{DateTime, Utc};
use rusqlite::{
    types::{Value as Sql, ValueRef},
    Connection,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fs, io,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
    thread,
    time::Duration,
};
use tempfile::TempDir;

const MAX_SQL_ROWS: usize = 10_000;
const MAX_SQL_RESULT_BYTES: usize = 240 * 1024;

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
}

pub(super) struct SqlExecution {
    pub rows: Vec<Value>,
    pub affected_rows: Option<usize>,
    pub wire_value: Value,
}

impl DbPool {
    pub fn open(
        resources: &BTreeMap<String, DatabaseResource>,
        default_seed: &str,
        fixed_time: Option<DateTime<Utc>>,
        fixed_time_raw: Option<&str>,
    ) -> io::Result<Self> {
        let scratch = tempfile::tempdir()?;
        let mut dbs = BTreeMap::new();
        for (name, res) in resources {
            identifier(name)?;
            let conn = open_isolated_db(scratch.path(), name, res, fixed_time, fixed_time_raw)?;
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
                "default",
                &default_res,
                fixed_time,
                fixed_time_raw,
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
        })
    }

    pub fn savepoint_begin(&self, name: &str) -> io::Result<()> {
        let begin_sql = format!("SAVEPOINT {name}");
        let rollback_sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let mut started = Vec::with_capacity(self.dbs.len());
        for (res_name, mounted) in &self.dbs {
            if let Err(err) = mounted.conn.execute_batch(&begin_sql) {
                for prev in started {
                    if let Some(m) = self.dbs.get(prev) {
                        let _ = m.conn.execute_batch(&rollback_sql);
                    }
                }
                return Err(io::Error::other(err));
            }
            started.push(res_name.as_str());
        }
        Ok(())
    }

    pub fn savepoint_release(&self, name: &str) -> io::Result<()> {
        let sql = format!("RELEASE SAVEPOINT {name}");
        for mounted in self.dbs.values() {
            mounted.conn.execute_batch(&sql).map_err(io::Error::other)?;
        }
        Ok(())
    }

    pub fn savepoint_rollback(&self, name: &str) -> io::Result<()> {
        let sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let mut first_err = None;
        for mounted in self.dbs.values() {
            if let Err(err) = mounted.conn.execute_batch(&sql) {
                if first_err.is_none() {
                    first_err = Some(io::Error::other(err));
                }
            }
        }
        match first_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    pub fn snapshot_tables(&self) -> io::Result<TableSnapshots> {
        let mut out = BTreeMap::new();
        for (resource, mounted) in &self.dbs {
            out.insert(resource.clone(), snapshot_connection(&mounted.conn)?);
        }
        Ok(out)
    }
}

pub(super) fn parse_fixed_time(raw: &str) -> io::Result<DateTime<Utc>> {
    let dt = DateTime::parse_from_rfc3339(raw).map_err(|_| error("door-invalid-setup"))?;
    if dt.offset().local_minus_utc() != 0 {
        return Err(error("door-invalid-setup"));
    }
    Ok(dt.with_timezone(&Utc))
}

fn open_isolated_db(
    scratch: &Path,
    name: &str,
    res: &DatabaseResource,
    fixed_time: Option<DateTime<Utc>>,
    fixed_time_raw: Option<&str>,
) -> io::Result<Connection> {
    let conn = if let Some(source) = &res.source_path {
        let dest = scratch.join(format!("{name}.sqlite"));
        fs::copy(source, &dest)?;
        Connection::open(&dest).map_err(io::Error::other)?
    } else {
        Connection::open_in_memory().map_err(io::Error::other)?
    };
    if !res.seed.trim().is_empty() {
        let seed_sql = match (fixed_time, fixed_time_raw) {
            (Some(dt), Some(raw)) => rewrite_sql_clock(&res.seed, dt, raw),
            _ => res.seed.clone(),
        };
        conn.execute_batch(&seed_sql).map_err(io::Error::other)?;
    }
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
        "SELECT" | "VALUES" | "WITH" => Ok(SqlKind::Read),
        "INSERT" | "UPDATE" | "DELETE" | "REPLACE" | "CREATE" | "ALTER" | "DROP" => {
            Ok(SqlKind::Write)
        }
        // Block administrative, transaction-control, and attach/escape statements.
        _ => Err(invalid_action()),
    }
}

fn empty_call_end(bytes: &[u8], start: usize) -> Option<usize> {
    let mut j = start;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    if j >= bytes.len() || bytes[j] != b'(' {
        return None;
    }
    j += 1;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    if j < bytes.len() && bytes[j] == b')' {
        Some(j + 1)
    } else {
        None
    }
}

pub(super) fn rewrite_sql_clock(sql: &str, dt: DateTime<Utc>, raw_iso: &str) -> String {
    let iso_lit = format!("'{}'", raw_iso.replace('\'', "''"));
    let datetime_lit = format!("'{}'", dt.format("%Y-%m-%d %H:%M:%S"));
    let date_lit = format!("'{}'", dt.format("%Y-%m-%d"));
    let time_lit = format!("'{}'", dt.format("%H:%M:%S"));
    let unix_lit = dt.timestamp().to_string();

    let bytes = sql.as_bytes();
    let mut out = String::with_capacity(sql.len() + 32);
    let mut i = 0;
    let mut active_clock_fn_depth: Option<usize> = None;
    let mut paren_depth: usize = 0;
    let mut pending_clock_fn = false;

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
        // Single-quoted string literal: replace 'now' inside SQLite date/time functions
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
            let lit = &sql[start..i];
            if active_clock_fn_depth.is_some() && lit.eq_ignore_ascii_case("'now'") {
                out.push_str(&datetime_lit);
            } else {
                out.push_str(lit);
            }
            pending_clock_fn = false;
            continue;
        }
        // Quoted identifier verbatim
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
            pending_clock_fn = false;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &sql[start..i];
            let upper = word.to_ascii_uppercase();
            match upper.as_str() {
                "CLOCK_NOW" => {
                    if let Some(end) = empty_call_end(bytes, i) {
                        out.push_str(&iso_lit);
                        i = end;
                    } else {
                        out.push_str(word);
                    }
                    pending_clock_fn = false;
                }
                "CURRENT_TIMESTAMP" => {
                    out.push_str(&datetime_lit);
                    pending_clock_fn = false;
                }
                "CURRENT_DATE" => {
                    out.push_str(&date_lit);
                    pending_clock_fn = false;
                }
                "CURRENT_TIME" => {
                    out.push_str(&time_lit);
                    pending_clock_fn = false;
                }
                "DATETIME" | "DATE" | "TIME" | "STRFTIME" | "UNIXEPOCH" | "JULIANDAY" => {
                    if let Some(end) = empty_call_end(bytes, i) {
                        match upper.as_str() {
                            "DATETIME" => {
                                out.push_str(&datetime_lit);
                                i = end;
                            }
                            "DATE" => {
                                out.push_str(&date_lit);
                                i = end;
                            }
                            "TIME" => {
                                out.push_str(&time_lit);
                                i = end;
                            }
                            "UNIXEPOCH" => {
                                out.push_str(&unix_lit);
                                i = end;
                            }
                            _ => out.push_str(word),
                        }
                        pending_clock_fn = false;
                    } else {
                        out.push_str(word);
                        pending_clock_fn = true;
                    }
                }
                _ => {
                    out.push_str(word);
                    pending_clock_fn = false;
                }
            }
            continue;
        }
        if b == b'(' {
            paren_depth += 1;
            if pending_clock_fn && active_clock_fn_depth.is_none() {
                active_clock_fn_depth = Some(paren_depth);
            }
            pending_clock_fn = false;
            out.push('(');
            i += 1;
            continue;
        }
        if b == b')' {
            if active_clock_fn_depth == Some(paren_depth) {
                active_clock_fn_depth = None;
            }
            paren_depth = paren_depth.saturating_sub(1);
            pending_clock_fn = false;
            out.push(')');
            i += 1;
            continue;
        }
        if !b.is_ascii_whitespace() {
            pending_clock_fn = false;
        }
        let ch = sql[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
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
    let timed_out = Arc::new(AtomicBool::new(false));
    let done = Arc::new(AtomicBool::new(false));
    let handle = db.get_interrupt_handle();
    let timer_done = Arc::clone(&done);
    let timer_timed_out = Arc::clone(&timed_out);
    let watchdog = thread::spawn(move || {
        let step = Duration::from_millis(10);
        let mut elapsed = Duration::ZERO;
        while elapsed < timeout {
            if timer_done.load(Ordering::Acquire) {
                return;
            }
            let sleep_for = step.min(timeout.saturating_sub(elapsed));
            thread::sleep(sleep_for);
            elapsed += sleep_for;
        }
        if !timer_done.load(Ordering::Acquire) {
            timer_timed_out.store(true, Ordering::Release);
            handle.interrupt();
        }
    });
    struct WatchdogGuard {
        done: Arc<AtomicBool>,
        watchdog: Option<thread::JoinHandle<()>>,
    }
    impl Drop for WatchdogGuard {
        fn drop(&mut self) {
            self.done.store(true, Ordering::Release);
            if let Some(h) = self.watchdog.take() {
                let _ = h.join();
            }
        }
    }
    let _guard = WatchdogGuard {
        done,
        watchdog: Some(watchdog),
    };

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
        } else {
            error("door-db-operation-failed")
        }
    };

    let mut stmt = db.prepare(&effective_sql).map_err(&map_sql_err)?;
    let kind = if !stmt.readonly() {
        SqlKind::Write
    } else {
        provisional_kind.unwrap_or(SqlKind::Read)
    };
    match kind {
        SqlKind::Read if !grants.read => return Err(error("door-sql-grant-denied")),
        SqlKind::Write if !grants.write => return Err(error("door-sql-grant-denied")),
        _ => {}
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

    if stmt.column_count() == 0 {
        let affected = stmt.raw_execute().map_err(&map_sql_err)?;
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
    let mut rows = stmt.raw_query();
    let mut result = vec![];
    let mut approx_bytes: usize = 64;
    while let Some(row) = rows.next().map_err(&map_sql_err)? {
        if result.len() >= MAX_SQL_ROWS {
            return Err(error("door-result-limit"));
        }
        let mut item = serde_json::Map::new();
        for (i, name) in names.iter().enumerate() {
            let val = match row.get_ref(i).map_err(&map_sql_err)? {
                ValueRef::Null => Value::Null,
                ValueRef::Integer(n) => json!(n),
                ValueRef::Real(n) => json!(n),
                ValueRef::Text(s) => json!(std::str::from_utf8(s).map_err(|_| invalid_action())?),
                ValueRef::Blob(b) => json!(b),
            };
            approx_bytes += name.len() + 6 + serde_json::to_vec(&val).map_or(0, |b| b.len());
            item.insert(name.clone(), val);
        }
        if approx_bytes > MAX_SQL_RESULT_BYTES {
            return Err(error("door-result-limit"));
        }
        result.push(Value::Object(item));
    }
    let row_count = result.len();
    let wire_value = if local_query {
        json!({"rows": result.clone(), "rowCount": row_count, "affectedRows": 0})
    } else {
        Value::Array(result.clone())
    };
    Ok(SqlExecution {
        rows: result,
        affected_rows: None,
        wire_value,
    })
}

fn snapshot_connection(conn: &Connection) -> io::Result<BTreeMap<String, Vec<Value>>> {
    let mut tables = BTreeMap::new();
    let mut list_stmt = conn
        .prepare(
            "SELECT name FROM sqlite_master WHERE type = 'table' AND name NOT LIKE 'sqlite_%' ORDER BY name",
        )
        .map_err(io::Error::other)?;
    let table_names: Vec<String> = list_stmt
        .query_map([], |row| row.get::<_, String>(0))
        .map_err(io::Error::other)?
        .collect::<Result<Vec<_>, _>>()
        .map_err(io::Error::other)?;
    for table in table_names {
        let escaped = table.replace('"', "\"\"");
        let ordered_sql = format!(r#"SELECT * FROM "{escaped}" ORDER BY rowid"#);
        let fallback_sql = format!(r#"SELECT * FROM "{escaped}""#);
        let mut stmt = match conn.prepare(&ordered_sql) {
            Ok(s) => s,
            Err(_) => conn.prepare(&fallback_sql).map_err(io::Error::other)?,
        };
        let col_names: Vec<String> = stmt.column_names().into_iter().map(String::from).collect();
        let mut rows = stmt.query([]).map_err(io::Error::other)?;
        let mut items = Vec::new();
        while let Some(row) = rows.next().map_err(io::Error::other)? {
            let mut obj = serde_json::Map::new();
            for (i, col) in col_names.iter().enumerate() {
                let val = match row.get_ref(i).map_err(io::Error::other)? {
                    ValueRef::Null => Value::Null,
                    ValueRef::Integer(n) => json!(n),
                    ValueRef::Real(n) => json!(n),
                    ValueRef::Text(s) => {
                        json!(std::str::from_utf8(s).map_err(io::Error::other)?)
                    }
                    ValueRef::Blob(b) => json!(b),
                };
                obj.insert(col.clone(), val);
            }
            items.push(Value::Object(obj));
        }
        tables.insert(table, items);
    }
    Ok(tables)
}

// Prompt: prompts/cli/code-space-jit.prompt.md

use super::executor::error;
use chrono::{DateTime, Utc};
use rusqlite::{
    functions::FunctionFlags,
    hooks::{AuthAction, AuthContext, Authorization},
    limits::Limit,
    types::{Value as Sql, ValueRef},
    Connection,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    cell::Cell,
    collections::BTreeMap,
    fs, io,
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
const MAX_CLOCK_FN_ARGS: usize = 64;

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
    savepoint_depth: Cell<usize>,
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

impl DbPool {
    pub fn open(
        resources: &BTreeMap<String, DatabaseResource>,
        default_seed: &str,
        fixed_time: Option<DateTime<Utc>>,
        fixed_time_raw: Option<&str>,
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
            savepoint_depth: Cell::new(0),
        })
    }

    pub fn set_fixed_time(&mut self, dt: DateTime<Utc>, raw: &str) -> io::Result<()> {
        for mounted in self.dbs.values() {
            install_clock_functions(&mounted.conn, Some((dt, raw)))?;
        }
        self.fixed_time = Some((dt, raw.to_owned()));
        Ok(())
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
        self.savepoint_depth
            .set(self.savepoint_depth.get().saturating_add(1));
        Ok(())
    }

    pub fn savepoint_release(&self, name: &str) -> io::Result<()> {
        let depth = self.savepoint_depth.get();
        // Before committing the outermost savepoint across multiple databases, validate
        // deferred foreign-key constraints on EVERY mounted DB so a violation on DB #2
        // never leaves DB #1 already committed.
        if depth == 1 {
            for mounted in self.dbs.values() {
                let fk_enabled: i64 = mounted
                    .conn
                    .pragma_query_value(None, "foreign_keys", |row| row.get(0))
                    .unwrap_or(0);
                if fk_enabled != 0 {
                    let has_violation = {
                        let mut fk_stmt = mounted
                            .conn
                            .prepare("PRAGMA foreign_key_check")
                            .map_err(io::Error::other)?;
                        let mut rows = fk_stmt.query([]).map_err(io::Error::other)?;
                        rows.next().map_err(io::Error::other)?.is_some()
                    };
                    if has_violation {
                        let _ = self.savepoint_rollback(name);
                        return Err(error("door-db-operation-failed"));
                    }
                }
            }
        }
        let release_sql = format!("RELEASE SAVEPOINT {name}");
        let rollback_sql = format!("ROLLBACK TO SAVEPOINT {name}; RELEASE SAVEPOINT {name}");
        let mut iter = self.dbs.values();
        while let Some(mounted) = iter.next() {
            if mounted.conn.execute_batch(&release_sql).is_err() {
                let _ = mounted.conn.execute_batch(&rollback_sql);
                for rest in iter {
                    let _ = rest.conn.execute_batch(&rollback_sql);
                }
                self.savepoint_depth.set(depth.saturating_sub(1));
                return Err(error("door-db-operation-failed"));
            }
        }
        self.savepoint_depth.set(depth.saturating_sub(1));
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
        self.savepoint_depth
            .set(self.savepoint_depth.get().saturating_sub(1));
        match first_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    pub fn snapshot_tables(&self) -> io::Result<TableSnapshots> {
        let mut out = BTreeMap::new();
        let mut remaining_rows = MAX_SNAPSHOT_ROWS;
        let mut used_bytes = 0usize;
        for (resource, mounted) in &self.dbs {
            let tables = snapshot_connection(&mounted.conn, &mut remaining_rows, &mut used_bytes)?;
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
    Ok(dt.with_timezone(&Utc))
}

fn is_now_literal(val: ValueRef<'_>) -> bool {
    matches!(
        val,
        ValueRef::Text(bytes)
            if std::str::from_utf8(bytes).is_ok_and(|s| s.trim().eq_ignore_ascii_case("now"))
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
    guard.query_row(&sql, rusqlite::params_from_iter(args.iter()), |row| {
        row.get::<_, Sql>(0)
    })
}

fn install_clock_functions(
    conn: &Connection,
    fixed_time: Option<(DateTime<Utc>, &str)>,
) -> io::Result<()> {
    let Some((dt, raw)) = fixed_time else {
        conn.create_scalar_function("clock_now", 0, FunctionFlags::SQLITE_UTF8, |_| {
            Ok(Utc::now().to_rfc3339())
        })
        .map_err(io::Error::other)?;
        return Ok(());
    };

    let raw_owned = raw.to_owned();
    let fixed_sql_ts = if dt.timestamp_subsec_nanos() == 0 {
        dt.format("%Y-%m-%d %H:%M:%S").to_string()
    } else {
        dt.format("%Y-%m-%d %H:%M:%S%.3f").to_string()
    };
    let helper = Arc::new(Mutex::new(
        Connection::open_in_memory().map_err(io::Error::other)?,
    ));
    let flags = FunctionFlags::SQLITE_UTF8 | FunctionFlags::SQLITE_DETERMINISTIC;

    conn.create_scalar_function("clock_now", 0, flags, move |_| Ok(raw_owned.clone()))
        .map_err(io::Error::other)?;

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
                (0..n)
                    .map(|idx| {
                        let raw_val = ctx.get_raw(idx);
                        if idx == 0 && is_now_literal(raw_val) {
                            Sql::Text(ts_ref.clone())
                        } else {
                            Sql::from(raw_val)
                        }
                    })
                    .collect()
            };
            eval_helper_datetime(&helper_ref, fn_name, &args)
        })
        .map_err(io::Error::other)?;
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
                (0..n)
                    .map(|idx| {
                        let raw_val = ctx.get_raw(idx);
                        if idx == 1 && is_now_literal(raw_val) {
                            Sql::Text(ts_ref.clone())
                        } else {
                            Sql::from(raw_val)
                        }
                    })
                    .collect()
            };
            eval_helper_datetime(&helper_ref, "strftime", &args)
        })
        .map_err(io::Error::other)?;
    }

    {
        let helper_ref = Arc::clone(&helper);
        let ts_ref = fixed_sql_ts;
        conn.create_scalar_function("timediff", 2, flags, move |ctx| {
            let args: Vec<Sql> = (0..2)
                .map(|idx| {
                    let raw_val = ctx.get_raw(idx);
                    if is_now_literal(raw_val) {
                        Sql::Text(ts_ref.clone())
                    } else {
                        Sql::from(raw_val)
                    }
                })
                .collect();
            eval_helper_datetime(&helper_ref, "timediff", &args)
        })
        .map_err(io::Error::other)?;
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
) -> io::Result<Connection> {
    let conn = if let Some(source) = &res.source_path {
        let dest = scratch.join(scratch_db_filename(slot_idx, name));
        fs::copy(source, &dest)?;
        Connection::open(&dest).map_err(io::Error::other)?
    } else {
        Connection::open_in_memory().map_err(io::Error::other)?
    };
    install_clock_functions(&conn, fixed_time.zip(fixed_time_raw))?;
    if !res.seed.trim().is_empty() {
        let seed_sql = match (fixed_time, fixed_time_raw) {
            (Some(dt), Some(raw)) => rewrite_sql_clock(&res.seed, dt, raw),
            _ => res.seed.clone(),
        };
        conn.execute_batch(&seed_sql).map_err(io::Error::other)?;
    }
    conn.set_limit(Limit::SQLITE_LIMIT_LENGTH, MAX_SQL_RESULT_BYTES as i32);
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
    let overhead = col_name.len().saturating_add(6);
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

    let timed_out = Arc::new(AtomicBool::new(false));
    let done = Arc::new(AtomicBool::new(false));
    let handle = db.get_interrupt_handle();
    let timer_done = Arc::clone(&done);
    let timer_timed_out = Arc::clone(&timed_out);
    let deadline = Instant::now() + timeout;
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
        } else if matches!(
            err,
            rusqlite::Error::SqliteFailure(
                rusqlite::ffi::Error {
                    code: rusqlite::ErrorCode::TooBig,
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

    if timed_out.load(Ordering::Acquire) {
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

    if timed_out.load(Ordering::Acquire) {
        return Err(error("door-timeout"));
    }

    if !returns_rows {
        let affected = stmt.raw_execute().map_err(&map_sql_err)?;
        if timed_out.load(Ordering::Acquire) {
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
            if timed_out.load(Ordering::Acquire) {
                return Err(error("door-timeout"));
            }
            if result.len() >= MAX_SQL_ROWS {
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
    if timed_out.load(Ordering::Acquire) {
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
    remaining_rows: &mut usize,
    used_bytes: &mut usize,
) -> io::Result<BTreeMap<String, Vec<Value>>> {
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
        let limit = remaining_rows.saturating_add(1);
        let ordered_sql = format!(r#"SELECT * FROM "{escaped}" ORDER BY rowid LIMIT {limit}"#);
        let fallback_sql = format!(r#"SELECT * FROM "{escaped}" LIMIT {limit}"#);
        let mut stmt = match conn.prepare(&ordered_sql) {
            Ok(s) => s,
            Err(_) => conn.prepare(&fallback_sql).map_err(io::Error::other)?,
        };
        let col_names: Vec<String> = stmt.column_names().into_iter().map(String::from).collect();
        let mut rows = stmt.query([]).map_err(io::Error::other)?;
        let mut items = Vec::new();
        while let Some(row) = rows.next().map_err(io::Error::other)? {
            if *remaining_rows == 0 {
                return Err(error("door-result-limit"));
            }
            *remaining_rows -= 1;
            let mut obj = serde_json::Map::new();
            for (i, col) in col_names.iter().enumerate() {
                let cell = row.get_ref(i).map_err(io::Error::other)?;
                let val = bounded_cell_to_json(cell, col, used_bytes, MAX_SNAPSHOT_BYTES)?;
                obj.insert(col.clone(), val);
            }
            items.push(Value::Object(obj));
        }
        tables.insert(table, items);
    }
    Ok(tables)
}

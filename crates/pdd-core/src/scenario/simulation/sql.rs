// Prompt: prompts/cli/scenario-compile.prompt.md

use super::{
    format_field_list, lookup_world_value, require_pointer, validate_result_slot,
    validate_template_value, world_has_unresolved_seed, FileReader, SQL_DYNAMIC_FIELDS,
    SQL_FIXED_FIELDS, SQL_RESULT_MODES,
};
use crate::scenario::checks::ScenarioRefusal;
use serde_json::{Map, Value};
use std::collections::{BTreeSet, HashSet};

const MAX_SQL_STATEMENTS: usize = 100;
const MAX_SQL_STMT_BYTES: usize = 4096;
const MAX_SQL_SEED_ROWS: usize = 1000;
const SQLITE3_HEADER: &[u8; 16] = b"SQLite format 3\0";
const SQLITE3_MIN_BYTES: usize = 100;
const MAX_SQLITE_SNAPSHOT_B64_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, PartialEq, Eq)]
enum SqlToken<'a> {
    Word(&'a str),
    QuotedIdent,
    StringLit,
    LParen,
    RParen,
    Comma,
    Dot,
    Semicolon,
    Other,
}

fn is_safe_sql_schema_path(path: &str) -> bool {
    if path.is_empty()
        || !path.ends_with(".sql")
        || path.starts_with('/')
        || path.contains('\\')
        || path.contains('\0')
        || (path.len() >= 2
            && path.as_bytes()[0].is_ascii_alphabetic()
            && path.as_bytes()[1] == b':')
    {
        return false;
    }
    if path
        .split('/')
        .any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return false;
    }
    path.rsplit('/')
        .next()
        .is_some_and(|base| base.len() > ".sql".len())
}

fn is_valid_sql_identifier(name: &str) -> bool {
    let bytes = name.as_bytes();
    !bytes.is_empty()
        && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes[1..]
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn scan_quoted(bytes: &[u8], start: usize, quote: u8) -> Result<(usize, usize), &'static str> {
    let mut i = start + 1;
    let mut inner_len = 0usize;
    while i < bytes.len() {
        if bytes[i] == quote {
            if bytes.get(i + 1) == Some(&quote) {
                inner_len += 1;
                i += 2;
                continue;
            }
            return Ok((i + 1, inner_len));
        }
        inner_len += 1;
        i += 1;
    }
    Err("unterminated SQL quoted token")
}

fn split_sql_statements(src: &str) -> Result<Vec<&str>, &'static str> {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut stmt_start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'-' if bytes.get(i + 1) == Some(&b'-') => {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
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
                    return Err("unterminated SQL block comment");
                }
            }
            b'\'' | b'"' | b'`' => {
                let (next, _) = scan_quoted(bytes, i, bytes[i])?;
                i = next;
            }
            b'[' => {
                i += 1;
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b']' {
                        i += 1;
                        closed = true;
                        break;
                    }
                    i += 1;
                }
                if !closed {
                    return Err("unterminated bracketed SQL identifier");
                }
            }
            b';' => {
                out.push(&src[stmt_start..i]);
                i += 1;
                stmt_start = i;
            }
            _ => {
                i += 1;
            }
        }
    }
    out.push(&src[stmt_start..]);
    Ok(out)
}

fn tokenize_sql(src: &str) -> Result<Vec<SqlToken<'_>>, &'static str> {
    let bytes = src.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() || (0x1c..=0x1f).contains(&b) {
            i += 1;
            continue;
        }
        if b == b'-' && bytes.get(i + 1) == Some(&b'-') {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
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
                return Err("unterminated SQL block comment");
            }
            continue;
        }
        match b {
            b'\'' => {
                let (next, _) = scan_quoted(bytes, i, b'\'')?;
                tokens.push(SqlToken::StringLit);
                i = next;
            }
            b'"' | b'`' => {
                let (next, inner_len) = scan_quoted(bytes, i, b)?;
                if inner_len == 0 {
                    return Err("empty quoted SQL identifier");
                }
                tokens.push(SqlToken::QuotedIdent);
                i = next;
            }
            b'[' => {
                let start = i + 1;
                i += 1;
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b']' {
                        if i == start {
                            return Err("empty bracketed SQL identifier");
                        }
                        i += 1;
                        closed = true;
                        break;
                    }
                    i += 1;
                }
                if !closed {
                    return Err("unterminated bracketed SQL identifier");
                }
                tokens.push(SqlToken::QuotedIdent);
            }
            b'(' => {
                tokens.push(SqlToken::LParen);
                i += 1;
            }
            b')' => {
                tokens.push(SqlToken::RParen);
                i += 1;
            }
            b',' => {
                tokens.push(SqlToken::Comma);
                i += 1;
            }
            b'.' => {
                tokens.push(SqlToken::Dot);
                i += 1;
            }
            b';' => {
                tokens.push(SqlToken::Semicolon);
                i += 1;
            }
            _ if b.is_ascii_alphabetic() || b == b'_' => {
                let start = i;
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                tokens.push(SqlToken::Word(&src[start..i]));
            }
            _ => {
                let step = src[i..].chars().next().map_or(1, char::len_utf8);
                tokens.push(SqlToken::Other);
                i += step;
            }
        }
    }
    Ok(tokens)
}

fn is_kw(tok: Option<&SqlToken<'_>>, kw: &str) -> bool {
    matches!(tok, Some(SqlToken::Word(w)) if w.eq_ignore_ascii_case(kw))
}

fn is_disallowed_bare_ident(word: &str) -> bool {
    matches!(
        word.to_ascii_uppercase().as_str(),
        "SELECT"
            | "FROM"
            | "WHERE"
            | "ON"
            | "AS"
            | "IF"
            | "NOT"
            | "EXISTS"
            | "CREATE"
            | "DROP"
            | "INSERT"
            | "UPDATE"
            | "DELETE"
            | "ALTER"
            | "ATTACH"
            | "PRAGMA"
            | "TABLE"
            | "INDEX"
            | "UNIQUE"
    )
}

fn is_ident(tok: Option<&SqlToken<'_>>) -> bool {
    match tok {
        Some(SqlToken::QuotedIdent) => true,
        Some(SqlToken::Word(w)) => !is_disallowed_bare_ident(w),
        _ => false,
    }
}

fn consume_optional_if_not_exists(tokens: &[SqlToken<'_>], idx: usize) -> Option<usize> {
    if is_kw(tokens.get(idx), "IF") {
        if is_kw(tokens.get(idx + 1), "NOT") && is_kw(tokens.get(idx + 2), "EXISTS") {
            Some(idx + 3)
        } else {
            None
        }
    } else {
        Some(idx)
    }
}

fn consume_object_name(tokens: &[SqlToken<'_>], idx: usize) -> Option<usize> {
    if !is_ident(tokens.get(idx)) {
        return None;
    }
    if matches!(tokens.get(idx + 1), Some(SqlToken::Dot)) {
        if !is_kw(tokens.get(idx), "MAIN") {
            return None;
        }
        if !is_ident(tokens.get(idx + 2)) {
            return None;
        }
        Some(idx + 3)
    } else {
        Some(idx + 1)
    }
}

fn consume_balanced_parens(tokens: &[SqlToken<'_>], idx: usize) -> Option<(usize, usize)> {
    if !matches!(tokens.get(idx), Some(SqlToken::LParen)) {
        return None;
    }
    let mut depth = 1usize;
    let mut i = idx + 1;
    while i < tokens.len() {
        match tokens[i] {
            SqlToken::LParen => depth += 1,
            SqlToken::RParen => {
                depth -= 1;
                if depth == 0 {
                    return Some((idx + 1, i));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn has_balanced_parens(tokens: &[SqlToken<'_>]) -> bool {
    let mut depth = 0isize;
    for tok in tokens {
        match tok {
            SqlToken::LParen => depth += 1,
            SqlToken::RParen => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn validate_ddl_tokens(tokens: &[SqlToken<'_>]) -> bool {
    if tokens.is_empty() || !is_kw(tokens.first(), "CREATE") {
        return false;
    }
    if tokens.iter().any(|t| matches!(t, SqlToken::Semicolon)) {
        return false;
    }
    if !has_balanced_parens(tokens) {
        return false;
    }

    let mut i = 1usize;
    if is_kw(tokens.get(i), "TABLE") {
        i += 1;
        let Some(next) = consume_optional_if_not_exists(tokens, i) else {
            return false;
        };
        let Some(after_name) = consume_object_name(tokens, next) else {
            return false;
        };
        let Some((inner_start, close_idx)) = consume_balanced_parens(tokens, after_name) else {
            return false;
        };
        let inner = &tokens[inner_start..close_idx];
        if inner.is_empty() || !matches!(inner[0], SqlToken::Word(_) | SqlToken::QuotedIdent) {
            return false;
        }
        let mut j = close_idx + 1;
        while j < tokens.len() {
            if is_kw(tokens.get(j), "WITHOUT") && is_kw(tokens.get(j + 1), "ROWID") {
                j += 2;
            } else if is_kw(tokens.get(j), "STRICT") {
                j += 1;
            } else {
                return false;
            }
            if j < tokens.len() {
                if !matches!(tokens.get(j), Some(SqlToken::Comma)) || j + 1 >= tokens.len() {
                    return false;
                }
                j += 1;
            }
        }
        return true;
    }

    if is_kw(tokens.get(i), "UNIQUE") {
        i += 1;
    }
    if !is_kw(tokens.get(i), "INDEX") {
        return false;
    }
    i += 1;
    let Some(next) = consume_optional_if_not_exists(tokens, i) else {
        return false;
    };
    let Some(after_idx_name) = consume_object_name(tokens, next) else {
        return false;
    };
    if !is_kw(tokens.get(after_idx_name), "ON") {
        return false;
    }
    let Some(after_tbl) = consume_object_name(tokens, after_idx_name + 1) else {
        return false;
    };
    let Some((inner_start, close_idx)) = consume_balanced_parens(tokens, after_tbl) else {
        return false;
    };
    let inner = &tokens[inner_start..close_idx];
    if inner.is_empty()
        || !inner
            .iter()
            .any(|t| matches!(t, SqlToken::Word(_) | SqlToken::QuotedIdent))
    {
        return false;
    }
    let tail = &tokens[close_idx + 1..];
    if tail.is_empty() {
        return true;
    }
    if !is_kw(tail.first(), "WHERE") || tail.len() < 2 {
        return false;
    }
    !tail[1..].iter().any(|t| {
        matches!(
            t,
            SqlToken::Word(w)
                if matches!(
                    w.to_ascii_uppercase().as_str(),
                    "DROP" | "DELETE" | "INSERT" | "UPDATE" | "CREATE" | "ALTER" | "ATTACH" | "PRAGMA"
                )
        )
    })
}

pub(super) fn is_valid_sql_ddl_statement(stmt: &str) -> bool {
    if stmt.len() > MAX_SQL_STMT_BYTES || stmt.contains('\0') {
        return false;
    }
    let Ok(mut tokens) = tokenize_sql(stmt) else {
        return false;
    };
    if tokens.is_empty() {
        return false;
    }
    if matches!(tokens.last(), Some(SqlToken::Semicolon)) {
        tokens.pop();
    }
    validate_ddl_tokens(&tokens)
}

fn validate_sql_schema_file(
    path: &str,
    content: &str,
    total_stmts: &mut usize,
) -> Result<(), String> {
    if content.contains('\0') {
        return Err(format!("SQL schema file \"{path}\" contains NUL bytes"));
    }
    let pieces = split_sql_statements(content)
        .map_err(|reason| format!("SQL schema file \"{path}\" is malformed ({reason})"))?;
    let mut file_stmts = 0usize;
    for piece in pieces {
        let tokens = tokenize_sql(piece)
            .map_err(|reason| format!("SQL schema file \"{path}\" is malformed ({reason})"))?;
        if tokens.is_empty() {
            continue;
        }
        if piece.trim().len() > MAX_SQL_STMT_BYTES {
            return Err(format!(
                "SQL schema file \"{path}\" contains a DDL statement exceeding {MAX_SQL_STMT_BYTES} chars"
            ));
        }
        if !validate_ddl_tokens(&tokens) {
            return Err(format!(
                "SQL schema file \"{path}\" contains an invalid or non-DDL statement (only CREATE TABLE and CREATE [UNIQUE] INDEX are allowed)"
            ));
        }
        file_stmts += 1;
        *total_stmts += 1;
        if *total_stmts > MAX_SQL_STATEMENTS {
            return Err(format!(
                "SQL seed schema statements exceed maximum of {MAX_SQL_STATEMENTS} statements"
            ));
        }
    }
    if file_stmts == 0 {
        return Err(format!(
            "SQL schema file \"{path}\" contains no CREATE TABLE or CREATE [UNIQUE] INDEX DDL statements"
        ));
    }
    Ok(())
}

fn decode_b64_char(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

fn decode_strict_base64(raw: &str) -> Option<Vec<u8>> {
    let bytes = raw.as_bytes();
    if bytes.is_empty()
        || bytes.len() > MAX_SQLITE_SNAPSHOT_B64_BYTES
        || !bytes.len().is_multiple_of(4)
    {
        return None;
    }
    let mut out = Vec::with_capacity((bytes.len() / 4) * 3);
    let (chunks, remainder) = bytes.as_chunks::<4>();
    if !remainder.is_empty() {
        return None;
    }
    let total_chunks = chunks.len();
    for (idx, chunk) in chunks.iter().enumerate() {
        let is_last = idx + 1 == total_chunks;
        let a = decode_b64_char(chunk[0])?;
        let b = decode_b64_char(chunk[1])?;
        match (chunk[2], chunk[3]) {
            (b'=', b'=') if is_last => {
                if (b & 0x0f) != 0 {
                    return None;
                }
                out.push((a << 2) | (b >> 4));
            }
            (c_byte, b'=') if is_last => {
                let c = decode_b64_char(c_byte)?;
                if (c & 0x03) != 0 {
                    return None;
                }
                out.push((a << 2) | (b >> 4));
                out.push((b << 4) | (c >> 2));
            }
            (c_byte, d_byte) => {
                let c = decode_b64_char(c_byte)?;
                let d = decode_b64_char(d_byte)?;
                out.push((a << 2) | (b >> 4));
                out.push((b << 4) | (c >> 2));
                out.push((c << 6) | d);
            }
        }
    }
    Some(out)
}

fn is_valid_sqlite_snapshot_b64(raw: &str) -> bool {
    decode_strict_base64(raw).is_some_and(|decoded| {
        decoded.len() >= SQLITE3_MIN_BYTES && decoded.starts_with(SQLITE3_HEADER)
    })
}

fn validate_sql_rows_map(rows_val: &Value) -> Result<usize, String> {
    let Some(rows_map) = rows_val.as_object() else {
        return Err("a SQL seed object with a \"rows\" map of table names to row arrays".into());
    };
    let mut total_rows = 0usize;
    for (table, items) in rows_map {
        if !is_valid_sql_identifier(table) {
            return Err(format!("invalid SQL seed table name \"{table}\""));
        }
        let Some(arr) = items.as_array() else {
            return Err(format!("SQL seed rows[\"{table}\"] must be an array"));
        };
        if arr.iter().any(|row| !row.is_object()) {
            return Err(format!(
                "SQL seed rows[\"{table}\"] entries must be JSON objects"
            ));
        }
        total_rows += arr.len();
    }
    if total_rows > MAX_SQL_SEED_ROWS {
        return Err(format!(
            "SQL seed rows must contain at most {MAX_SQL_SEED_ROWS} rows in total"
        ));
    }
    Ok(rows_map.len())
}

pub(super) fn validate_sql_world_state(
    state: &Value,
    mut read_file: Option<&mut FileReader<'_>>,
    declared_deps: Option<&BTreeSet<String>>,
) -> Result<(), String> {
    if state.is_null() {
        return Ok(());
    }
    if let Some(s) = state.as_str() {
        if is_valid_sqlite_snapshot_b64(s) {
            return Ok(());
        }
        return Err(
            "SQL snapshot string must be a valid base64-encoded SQLite 3 database image (starting with \"SQLite format 3\\0\")"
                .into(),
        );
    }
    let Some(obj) = state.as_object() else {
        return Err(
            "a SQL seed object {\"schema\"|\"schema_paths\": [...], \"rows\": {...}} or SQLite snapshot"
                .into(),
        );
    };
    if obj.len() == 2 && obj.contains_key("snapshot") && obj.contains_key("rows") {
        let table_count = validate_sql_rows_map(&obj["rows"])?;
        match &obj["snapshot"] {
            Value::Null => {
                if table_count > 0 {
                    return Err(
                        "SQL snapshot projection with null \"snapshot\" must have empty \"rows\""
                            .into(),
                    );
                }
                return Ok(());
            }
            Value::String(s) if is_valid_sqlite_snapshot_b64(s) => return Ok(()),
            _ => {
                return Err(
                    "SQL snapshot projection \"snapshot\" must be null or a valid base64-encoded SQLite 3 database image"
                        .into(),
                );
            }
        }
    }
    if obj
        .keys()
        .any(|k| !matches!(k.as_str(), "schema" | "schema_paths" | "rows"))
    {
        return Err(
            "a SQL seed object with only \"schema\", \"schema_paths\", and \"rows\" keys".into(),
        );
    }
    let Some(rows_val) = obj.get("rows") else {
        return Err("a SQL seed object with a \"rows\" map of table names to row arrays".into());
    };
    validate_sql_rows_map(rows_val)?;

    let mut schema_sources = 0usize;
    let mut total_statements = 0usize;
    if let Some(schema_val) = obj.get("schema") {
        let Some(arr) = schema_val.as_array() else {
            return Err("SQL seed \"schema\" must be an array of CREATE DDL strings".into());
        };
        if arr.len() > MAX_SQL_STATEMENTS {
            return Err(format!(
                "SQL seed \"schema\" must contain at most {MAX_SQL_STATEMENTS} statements"
            ));
        }
        for stmt in arr {
            let Some(s) = stmt.as_str() else {
                return Err("SQL seed \"schema\" entries must be strings".into());
            };
            if !is_valid_sql_ddl_statement(s) {
                return Err(format!(
                    "SQL seed \"schema\" statement must be a single valid CREATE TABLE (...) or CREATE [UNIQUE] INDEX ... ON ... (...) statement (<= {MAX_SQL_STMT_BYTES} chars): \"{s}\""
                ));
            }
        }
        total_statements += arr.len();
        schema_sources += arr.len();
    }
    if let Some(paths_val) = obj.get("schema_paths") {
        let Some(arr) = paths_val.as_array() else {
            return Err("SQL seed \"schema_paths\" must be an array of .sql paths".into());
        };
        if arr.len() > MAX_SQL_STATEMENTS {
            return Err(format!(
                "SQL seed \"schema_paths\" must contain at most {MAX_SQL_STATEMENTS} paths"
            ));
        }
        let mut seen = HashSet::new();
        for p in arr {
            let Some(ps) = p.as_str() else {
                return Err("SQL seed \"schema_paths\" entries must be strings".into());
            };
            if !is_safe_sql_schema_path(ps) {
                return Err(format!(
                    "SQL seed schema_paths entry \"{ps}\" must be a safe repo-relative .sql path"
                ));
            }
            if !seen.insert(ps) {
                return Err(format!(
                    "SQL seed schema_paths contains duplicate path \"{ps}\""
                ));
            }
            let file_content = if let Some(rf) = read_file.as_deref_mut() {
                let Some(content) = rf(ps) else {
                    return Err(format!(
                        "SQL seed schema_paths entry \"{ps}\" does not exist in the repository"
                    ));
                };
                Some(content)
            } else {
                None
            };
            if let Some(deps) = declared_deps {
                if !deps.contains(ps) {
                    return Err(format!(
                        "SQL seed schema_paths entry \"{ps}\" must be declared in the prompt closure's ## Dependencies"
                    ));
                }
            }
            if let Some(content) = file_content {
                validate_sql_schema_file(ps, &content, &mut total_statements)?;
            }
        }
        schema_sources += arr.len();
    }
    if schema_sources == 0 {
        return Err("SQL seed requires a non-empty \"schema\" or \"schema_paths\" array".into());
    }
    Ok(())
}

pub(super) fn validate_sql_binding_offline(
    binding: &Value,
    fields: &Map<String, Value>,
    world: Option<&Value>,
    section: &str,
    step: Option<usize>,
    read_file: Option<&mut FileReader<'_>>,
    declared_deps: Option<&BTreeSet<String>>,
) -> Result<(), ScenarioRefusal> {
    let dynamic = fields.contains_key("statement_argument_pointer");
    let expected: Vec<&str> = if dynamic {
        SQL_DYNAMIC_FIELDS.to_vec()
    } else {
        let mut f = SQL_FIXED_FIELDS.to_vec();
        if fields.contains_key("result_mode") {
            f.push("result_mode");
        }
        f
    };
    let mut extra: Vec<&str> = fields
        .keys()
        .map(String::as_str)
        .filter(|k| !expected.contains(k))
        .collect();
    let mut missing: Vec<&str> = expected
        .iter()
        .copied()
        .filter(|k| !fields.contains_key(*k))
        .collect();
    if !extra.is_empty() || !missing.is_empty() {
        extra.sort_unstable();
        missing.sort_unstable();
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            section,
            format!(
                "sql.execute binding has unexpected fields {} and missing fields {}.",
                format_field_list(&extra),
                format_field_list(&missing),
            ),
            None,
            step,
        ));
    }

    let wp = require_pointer(binding, section, "world_pointer", step)?;
    let mode = match binding.get("result_mode") {
        None => "native",
        Some(Value::String(m)) if SQL_RESULT_MODES.contains(&m.as_str()) => m.as_str(),
        _ => {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.result_mode"),
                format!(
                    "sql.execute result_mode must be one of: {}.",
                    SQL_RESULT_MODES.join(", ")
                ),
                None,
                step,
            ));
        }
    };
    if dynamic {
        let sp = require_pointer(binding, section, "statement_argument_pointer", step)?;
        if sp.is_empty() {
            return Err(ScenarioRefusal::new(
                "invalid-pointer",
                format!("{section}.statement_argument_pointer"),
                "sql.execute statement_argument_pointer must be a non-empty JSON pointer (e.g. \"/sql\").",
                None,
                step,
            ));
        }
        if binding
            .get("parameters_argument_pointer")
            .is_some_and(|v| !v.is_null())
        {
            let pp = require_pointer(binding, section, "parameters_argument_pointer", step)?;
            if pp.is_empty() {
                return Err(ScenarioRefusal::new(
                    "invalid-pointer",
                    format!("{section}.parameters_argument_pointer"),
                    "sql.execute parameters_argument_pointer must be null or a non-empty JSON pointer.",
                    None,
                    step,
                ));
            }
        }
    } else {
        let stmt_ok = binding
            .get("statement")
            .and_then(Value::as_str)
            .is_some_and(|s| {
                !s.trim().is_empty() && s.len() <= MAX_SQL_STMT_BYTES && !s.contains(';')
            });
        if !stmt_ok {
            return Err(ScenarioRefusal::new(
                "invalid-simulation-binding",
                format!("{section}.statement"),
                format!(
                    "sql.execute \"statement\" must be a non-empty single SQL statement without ';' (<= {MAX_SQL_STMT_BYTES} chars)."
                ),
                None,
                step,
            ));
        }
    }
    if binding
        .get("result_value_pointer")
        .is_none_or(Value::is_null)
        && mode != "empty"
    {
        return Err(ScenarioRefusal::new(
            "invalid-simulation-binding",
            format!("{section}.result_value_pointer"),
            format!(
                "sql.execute with result_mode \"{mode}\" requires a non-null result_value_pointer."
            ),
            None,
            step,
        ));
    }
    validate_result_slot(binding, section, step)?;
    if let Some(template) = binding.get("result_template") {
        validate_template_value(template, format!("{section}.result_template"), step)?;
    }
    if let Some(world_val) = world.filter(|w| w.is_object()) {
        let unresolved_seed = world_has_unresolved_seed(world_val);
        match lookup_world_value(world_val, wp) {
            Some(state) => {
                if let Err(reason) = validate_sql_world_state(state, read_file, declared_deps) {
                    return Err(ScenarioRefusal::new(
                        "invalid-simulation-binding",
                        format!("{section}.world_pointer"),
                        format!("initial_world at \"{wp}\": {reason}."),
                        None,
                        step,
                    ));
                }
            }
            None if unresolved_seed => {}
            None => {
                return Err(ScenarioRefusal::new(
                    "invalid-simulation-binding",
                    format!("{section}.world_pointer"),
                    format!(
                        "initial_world is missing \"{wp}\" (must be a SQL seed object {{\"schema\"|\"schema_paths\": [...], \"rows\": {{...}}}} or SQLite snapshot)."
                    ),
                    None,
                    step,
                ));
            }
        }
    }
    Ok(())
}

// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Deterministic offline `Takes` argument-key parity guard (`mocked-port-owner-mismatch`).
//!
//! Validates non-empty `fixture.lookup` `cases[].args` objects (in top-level `simulation`
//! and step-level `simulation_overrides`) against the unique checkable owning prompt's
//! declared structured `Takes` top-level keys.

use crate::rules::RawFinding;
use pdd_core::discovery::preflight::{
    extract_prose_operations, parse_plain_markdown_calls, parse_plain_markdown_ports,
};
use pdd_core::markdown::{is_separator_row, table_cells};
use pdd_core::prompt_meta::{is_native_only_prompt, scan_markdown_lines_and_fences};
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};

pub use crate::rules::registry::CODE_MOCKED_PORT_OWNER_MISMATCH;

pub(crate) fn normalize_prompt_path(raw: &str) -> String {
    let trimmed = raw.trim();
    trimmed.strip_prefix("./").unwrap_or(trimmed).to_string()
}

/// Strip the enclosing prompt root (`prompts/` at repo root or `<pkg>/prompts/` in nested
/// monorepo packages) so enclosing package names never masquerade as part directories or port prefixes.
pub(crate) fn path_under_prompts_root(prompt_path: &str) -> &str {
    let norm = prompt_path
        .trim()
        .strip_prefix("./")
        .unwrap_or(prompt_path.trim());
    if let Some(rest) = norm.strip_prefix("prompts/") {
        return rest;
    }
    if let Some(idx) = norm.find("/prompts/") {
        return &norm[idx + "/prompts/".len()..];
    }
    norm
}

/// Package-qualified part directory for same-part comparisons (e.g. `prompts/billing/a.prompt.md`
/// -> `Some("prompts/billing")`, `packages/api/prompts/billing/a.prompt.md` ->
/// `Some("packages/api/prompts/billing")`, `prompts/mail.prompt.md` -> `None`).
pub(crate) fn prompt_part_dir(prompt_path: &str) -> Option<&str> {
    let norm = prompt_path
        .trim()
        .strip_prefix("./")
        .unwrap_or(prompt_path.trim());
    let (prefix_root, under) = if let Some(rest) = norm.strip_prefix("prompts/") {
        ("prompts/", rest)
    } else if let Some(idx) = norm.find("/prompts/") {
        let split = idx + "/prompts/".len();
        (&norm[..split], &norm[split..])
    } else {
        ("", norm)
    };
    let (part, _) = under.split_once('/')?;
    if prefix_root.is_empty() {
        Some(part)
    } else {
        Some(&norm[..prefix_root.len() + part.len()])
    }
}

fn normalize_ident_token(raw: &str) -> String {
    raw.chars()
        .filter(|c| !matches!(c, '-' | '_'))
        .flat_map(char::to_lowercase)
        .collect()
}

/// Canonical owner-prefix matcher shared by Guards 4a, 4b, and 4c.
/// Resolves the prompt root (`prompts/` or `<pkg>/prompts/`) first, then normalizes `-`/`_`
/// and ASCII case across every directory segment underneath that prompt root, filename stem,
/// and `<part>_<stem>`, without loose coincidental `-<prefix>` suffix matching.
pub(crate) fn prompt_matches_port_prefix(prompt_path: &str, prefix: &str) -> bool {
    let norm_prefix = normalize_ident_token(prefix);
    if norm_prefix.is_empty() {
        return false;
    }
    let norm = normalize_prompt_path(prompt_path).to_ascii_lowercase();
    let under_prompts = path_under_prompts_root(&norm);
    if let Some((dir_part, _)) = under_prompts.rsplit_once('/') {
        if dir_part
            .split('/')
            .any(|seg| normalize_ident_token(seg) == norm_prefix)
        {
            return true;
        }
    }
    let stem = under_prompts
        .rsplit('/')
        .next()
        .unwrap_or("")
        .strip_suffix(".prompt.md")
        .unwrap_or("");
    if normalize_ident_token(stem) == norm_prefix {
        return true;
    }
    if let Some((part, _)) = under_prompts.split_once('/') {
        if normalize_ident_token(&format!("{part}_{stem}")) == norm_prefix {
            return true;
        }
    }
    false
}

pub(crate) struct FixtureArgCheck {
    pub(crate) scope_label: String,
    pub(crate) port_name: String,
    pub(crate) arg_objects: Vec<serde_json::Map<String, Value>>,
}

/// Strip repeated trailing array/optional type suffixes (`[]`, `?`).
fn strip_type_suffixes(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim();
        if let Some(r) = trimmed.strip_suffix("[]") {
            s = r;
        } else if let Some(r) = trimmed.strip_suffix('?') {
            s = r;
        } else {
            return trimmed;
        }
    }
}

/// Validate that the RHS of a braced `{ key: Type }` field is non-empty and does not conceal
/// a second unseparated field (such as `{ a: text; b: int }` or `{ a: text b: int }`), while
/// permitting descriptive braced types (`ISO 8601 text`, `int >= 1`, `{ id: text }[]`, `Map<text, text>`).
/// Recognize unambiguous type expressions (`text[]`, `bool`, `int`, `UserId`, `"a" | "b"`, etc.)
/// used to disambiguate real mixed PDD schemas (`{ cwd, paths: text[], check: bool, theme }`)
/// from braced prose lists (`{ options: fast, safe }`).
fn is_recognizable_schema_type_expr(raw: &str) -> bool {
    let t = raw.trim().trim_matches('`').trim();
    if t.is_empty() {
        return false;
    }
    if t.contains('[')
        || t.contains('{')
        || t.contains('<')
        || t.contains('|')
        || t.contains('"')
        || t.contains('\'')
        || t.contains('(')
        || t.contains('>')
        || t.ends_with('?')
    {
        return true;
    }
    let first_word = t.split_whitespace().next().unwrap_or("");
    if first_word
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_uppercase())
    {
        return true;
    }
    matches!(
        first_word.to_ascii_lowercase().as_str(),
        "text"
            | "string"
            | "str"
            | "int"
            | "integer"
            | "float"
            | "double"
            | "number"
            | "num"
            | "decimal"
            | "bool"
            | "boolean"
            | "object"
            | "obj"
            | "record"
            | "map"
            | "dict"
            | "array"
            | "list"
            | "set"
            | "tuple"
            | "bytes"
            | "binary"
            | "blob"
            | "json"
            | "value"
            | "any"
            | "unknown"
            | "null"
            | "none"
            | "nil"
            | "void"
            | "unit"
            | "never"
            | "date"
            | "datetime"
            | "time"
            | "timestamp"
            | "duration"
            | "uuid"
            | "ulid"
            | "id"
            | "slug"
            | "path"
            | "filepath"
            | "url"
            | "uri"
            | "email"
            | "html"
            | "css"
            | "svg"
            | "markdown"
            | "md"
            | "regex"
            | "enum"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "f32"
            | "f64"
    )
}

fn is_plausible_braced_type_expr(raw: &str) -> bool {
    let trimmed = raw.trim().trim_matches('`').trim();
    if trimmed.is_empty() {
        return false;
    }
    let mut depth = 0usize;
    let mut angle_depth = 0usize;
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    let bytes = trimmed.as_bytes();
    for (i, ch) in trimmed.char_indices() {
        if let Some(q) = in_quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' => in_quote = Some('"'),
            '\'' => {
                // An apostrophe immediately after an ASCII letter/digit (e.g. `customer's id`)
                // signals English prose rather than a quoted string-literal type — fail open.
                if i > 0 && bytes[i - 1].is_ascii_alphanumeric() {
                    return false;
                }
                in_quote = Some('\'');
            }
            '{' | '[' | '(' => depth += 1,
            '}' | ']' | ')' => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            '<' => {
                let prev_ident = i > 0 && bytes[i - 1].is_ascii_alphanumeric();
                let next_is_type_start = bytes.get(i + 1).is_some_and(|&b| {
                    b.is_ascii_alphabetic() || matches!(b, b'_' | b'{' | b'[' | b'(' | b'"' | b'\'')
                });
                if prev_ident && next_is_type_start {
                    angle_depth += 1;
                }
            }
            '>' => {
                let prev_eq = i > 0 && bytes[i - 1] == b'=';
                let next_eq = bytes.get(i + 1) == Some(&b'=');
                if !prev_eq && !next_eq && angle_depth > 0 {
                    angle_depth -= 1;
                }
            }
            // Reject unquoted `:` at brace depth 0 even inside `<...>` so numeric constraints like
            // `int<10, high: int>0` can never smuggle a second field inside a supposed generic!
            ':' if depth == 0 => return false,
            ';' if depth == 0 && angle_depth == 0 => return false,
            _ => {}
        }
    }
    in_quote.is_none() && depth == 0 && angle_depth == 0
}

/// Validate that the RHS of an UNBRACED `key: Type, key2: Type` cell looks like a compact type
/// expression (including `{ id: text }[]`, `Map<text, text>`, union literals) rather than
/// multi-word natural-language prose (`example: send the full name`, `Options: fast, safe`).
fn is_plausible_unbraced_type_expr(raw: &str) -> bool {
    let trimmed = raw.trim().trim_matches('`').trim();
    if trimmed.is_empty() {
        return false;
    }
    let mut branches = Vec::new();
    let mut depth = 0usize;
    let mut angle_depth = 0usize;
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    let mut start = 0usize;
    let bytes = trimmed.as_bytes();
    for (i, ch) in trimmed.char_indices() {
        if let Some(q) = in_quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' => in_quote = Some('"'),
            '\'' => {
                // An apostrophe immediately after an ASCII letter/digit (e.g. `customer's id`)
                // signals English prose rather than a quoted string-literal type — fail open.
                if i > 0 && bytes[i - 1].is_ascii_alphanumeric() {
                    return false;
                }
                in_quote = Some('\'');
            }
            '{' | '[' | '(' => depth += 1,
            '}' | ']' | ')' => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            '<' => angle_depth += 1,
            '>' => {
                if angle_depth == 0 {
                    return false;
                }
                angle_depth -= 1;
            }
            '|' if depth == 0 && angle_depth == 0 => {
                let end = if i > start && bytes[i - 1] == b'\\' {
                    i - 1
                } else {
                    i
                };
                branches.push(&trimmed[start..end]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if in_quote.is_some() || depth != 0 || angle_depth != 0 {
        return false;
    }
    branches.push(&trimmed[start..]);

    branches.into_iter().all(|b| {
        let bt = strip_type_suffixes(b.trim().trim_matches('`').trim());
        if bt.is_empty() {
            return false;
        }
        if (bt.starts_with('"') && bt.ends_with('"') && bt.len() >= 2)
            || (bt.starts_with('\'') && bt.ends_with('\'') && bt.len() >= 2)
            || (bt.starts_with('{') && bt.ends_with('}'))
            || (bt.starts_with('[') && bt.ends_with(']'))
            || (bt.starts_with('(') && bt.ends_with(')'))
        {
            return true;
        }
        if let Some((head, tail)) = bt.split_once('<') {
            if tail.ends_with('>')
                && !head.is_empty()
                && head
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
            {
                return true;
            }
        }
        !bt.contains(char::is_whitespace)
            && bt.chars().all(|c| {
                c.is_ascii_alphanumeric()
                    || matches!(c, '_' | '-' | '[' | ']' | '<' | '>' | '?' | '.' | ',')
            })
    })
}

/// Parse a structured `Takes` or `Returns` cell into its declared top-level keys.
/// When `include_optional` is `true`, both required and optional `?` keys are included (`Takes`).
/// When `include_optional` is `false`, optional `?` keys are omitted (`Returns` required keys).
/// Accepts only a single balanced `{ key1, key2?: Type }` object or an unbraced lowercase
/// `key1: Type, key2: Type` list where every entry has an explicit `: Type` and valid type
/// expression. Rejects semicolon-separated schemas, labeled prose, union object shapes,
/// contract links, empty `{}`, and open `...` / `…` objects.
pub(crate) fn parse_structured_object_keys(
    cell: &str,
    include_optional: bool,
) -> Option<Vec<String>> {
    let takes_cell = cell;
    let inner = takes_cell.trim().trim_matches('`').trim();
    let (body, is_braced, min_keys) =
        if let Some(b) = inner.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
            (b, true, 1usize)
        } else if inner.contains(':') && inner.contains(',') {
            (inner, false, 2usize)
        } else {
            return None;
        };

    let mut stack: Vec<char> = Vec::new();
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    let mut start = 0usize;
    let mut parts: Vec<&str> = Vec::new();
    let bytes = body.as_bytes();
    for (i, ch) in body.char_indices() {
        if let Some(q) = in_quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' => in_quote = Some('"'),
            '\'' if !(i > 0 && bytes[i - 1].is_ascii_alphanumeric()) => in_quote = Some('\''),
            '{' | '[' | '(' => stack.push(ch),
            '}' | ']' | ')' => {
                let expected = match ch {
                    '}' => '{',
                    ']' => '[',
                    ')' => '(',
                    _ => unreachable!(),
                };
                if stack.pop() != Some(expected) {
                    return None;
                }
            }
            '<' => {
                let prev_ident = i > 0 && bytes[i - 1].is_ascii_alphanumeric();
                let next_is_type_start = bytes.get(i + 1).is_some_and(|&b| {
                    b.is_ascii_alphabetic() || matches!(b, b'_' | b'{' | b'[' | b'(' | b'"' | b'\'')
                });
                if prev_ident && next_is_type_start {
                    stack.push('<');
                }
            }
            '>' => {
                let prev_eq = i > 0 && bytes[i - 1] == b'=';
                let next_eq = bytes.get(i + 1) == Some(&b'=');
                if !prev_eq && !next_eq && stack.last() == Some(&'<') {
                    stack.pop();
                }
            }
            '…' if stack.is_empty() => return None,
            '.' if stack.is_empty() && bytes[i..].starts_with(b"...") => return None,
            ';' if stack.is_empty() => return None,
            ',' if stack.is_empty() => {
                parts.push(&body[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if in_quote.is_some() || !stack.is_empty() {
        return None;
    }
    parts.push(&body[start..]);

    let mut keys = Vec::new();
    let mut parsed_key_count = 0usize;
    let mut saw_typed_braced = false;
    let mut saw_untyped_braced = false;
    let mut all_braced_rhs_recognizable = true;
    for part in parts {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let raw_key = if is_braced {
            if let Some((lhs, rhs)) = p.split_once(':') {
                if !is_plausible_braced_type_expr(rhs) {
                    return None;
                }
                saw_typed_braced = true;
                if !is_recognizable_schema_type_expr(rhs) {
                    all_braced_rhs_recognizable = false;
                }
                lhs.trim().trim_matches('`')
            } else {
                saw_untyped_braced = true;
                p.trim().trim_matches('`')
            }
        } else {
            let (lhs, rhs) = p.split_once(':')?;
            if !is_plausible_unbraced_type_expr(rhs) {
                return None;
            }
            lhs.trim().trim_matches('`')
        };
        let is_optional = raw_key.ends_with('?');
        let key = raw_key.strip_suffix('?').unwrap_or(raw_key);
        let mut chars = key.chars();
        let valid_start = chars.next().is_some_and(|c| {
            if is_braced {
                c.is_ascii_alphabetic() || c == '_'
            } else {
                c.is_ascii_lowercase() || c == '_'
            }
        });
        let valid_rest = chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'));
        if valid_start && valid_rest {
            parsed_key_count += 1;
            if include_optional || !is_optional {
                keys.push(key.to_string());
            }
        } else {
            return None;
        }
    }
    // When a braced object mixes `k: v` with bare entries, require every `v` to be a
    // recognizable schema type expression (e.g. `text[]`, `bool`, `UserId`) so real mixed
    // schemas like `{ cwd, paths: text[], check: bool, theme }` pass while braced prose like
    // `{ options: fast, safe }` is safely rejected.
    if is_braced && saw_typed_braced && saw_untyped_braced && !all_braced_rhs_recognizable {
        return None;
    }
    if parsed_key_count >= min_keys && !keys.is_empty() {
        Some(keys)
    } else {
        None
    }
}

fn parse_structured_takes_cell(takes_cell: &str) -> Option<Vec<String>> {
    parse_structured_object_keys(takes_cell, true)
}

/// Match interface H2 titles per `scenario-hygiene.prompt.md` (`## Interface`, `## Commands`,
/// `## Routes`, plus non-example parenthetical qualifiers like `## Interface (public)`) while
/// rejecting `## Interface Examples` or `## Interface Notes`.
fn is_interface_h2_heading(raw_lower: &str) -> bool {
    let base = match raw_lower.split_once('(') {
        Some((prefix, tail)) => {
            if !tail.trim_end().ends_with(')')
                || tail.contains("example")
                || tail.contains("sample")
                || tail.contains("mock")
                || tail.contains("demo")
            {
                return false;
            }
            prefix.trim()
        }
        None => raw_lower.trim(),
    };
    matches!(base, "interface" | "commands" | "routes")
}

fn is_non_normative_h3_subheading(raw_lower: &str) -> bool {
    let words: Vec<&str> = raw_lower
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|w| !w.is_empty())
        .collect();
    words.iter().any(|w| {
        matches!(
            *w,
            "example"
                | "examples"
                | "sample"
                | "samples"
                | "demo"
                | "mock"
                | "mocks"
                | "notes"
                | "changelog"
        )
    })
}

/// Shared Markdown interface-table extractor used by both `Takes` (Guard 4c) and `Returns`
/// (Guard 4b) so heading state transitions and column parsing never drift.
fn extract_interface_op_cell(
    prompt_text: &str,
    target_op: &str,
    want_col: impl Fn(&str) -> bool,
) -> Option<String> {
    let scan = scan_markdown_lines_and_fences(prompt_text);
    let mut in_interface_h2 = false;
    let mut in_table_section = false;
    let mut in_table = false;
    let mut header_cols: Option<(usize, usize)> = None;

    for item in scan.prose_lines() {
        let trimmed = item.text().trim();
        if trimmed.starts_with("# ") {
            in_interface_h2 = false;
            in_table_section = false;
            in_table = false;
            header_cols = None;
            continue;
        }
        if trimmed.starts_with("## ") {
            let h = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
            in_interface_h2 = is_interface_h2_heading(&h);
            in_table_section = in_interface_h2;
            in_table = false;
            header_cols = None;
            continue;
        }
        if trimmed.starts_with("### ") {
            if in_interface_h2 {
                let sub = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
                in_table_section = !is_non_normative_h3_subheading(&sub);
            } else {
                in_table_section = false;
            }
            in_table = false;
            header_cols = None;
            continue;
        }
        if !in_table_section {
            continue;
        }
        if trimmed.is_empty() || trimmed.starts_with('#') || !trimmed.contains('|') {
            in_table = false;
            header_cols = None;
            continue;
        }
        let cells = table_cells(trimmed);
        if is_separator_row(&cells) {
            continue;
        }
        if !in_table {
            in_table = true;
            let op_idx = cells.iter().position(|c| {
                c.eq_ignore_ascii_case("operation")
                    || c.eq_ignore_ascii_case("op")
                    || c.eq_ignore_ascii_case("command")
                    || c.eq_ignore_ascii_case("route")
            });
            let target_idx = cells.iter().position(|c| want_col(c));
            if let (Some(o), Some(t)) = (op_idx, target_idx) {
                header_cols = Some((o, t));
            }
            continue;
        }
        let Some((oi, ti)) = header_cols else {
            continue;
        };
        let op_cell = cells
            .get(oi)
            .map(|s| s.trim_matches('`').trim())
            .unwrap_or("");
        if op_cell != target_op {
            continue;
        }
        return Some(cells.get(ti).cloned().unwrap_or_default());
    }
    None
}

/// Extract required top-level `Returns` keys from a prompt's `## Interface`, `## Commands`,
/// or `## Routes` table for `target_op`, reusing `pdd-core::markdown::table_cells` and the
/// hardened structured object cell parser (handles escaped `\|`, single-key `{ id: text }`,
/// multi-table resets, and safely rejects prose, unions, and open `...` objects).
pub(crate) fn extract_interface_required_return_keys(
    prompt_text: &str,
    target_op: &str,
) -> Option<Vec<String>> {
    let cell = extract_interface_op_cell(prompt_text, target_op, |c| {
        c.eq_ignore_ascii_case("returns") || c.eq_ignore_ascii_case("output")
    })?;
    parse_structured_object_keys(&cell, false)
}

/// Extract all declared top-level `Takes` keys (required and optional `?`) from a prompt's
/// `## Interface`, `## Commands`, or `## Routes` table for `target_op`.
/// Returns `None` for prose, contract links, union objects, empty `{}`, or open `...` objects
/// so callers never produce false positives on untyped cells.
fn extract_interface_takes_keys(prompt_text: &str, target_op: &str) -> Option<Vec<String>> {
    let cell = extract_interface_op_cell(prompt_text, target_op, |c| {
        c.eq_ignore_ascii_case("takes")
            || c.eq_ignore_ascii_case("input")
            || c.eq_ignore_ascii_case("inputs")
    })?;
    parse_structured_takes_cell(&cell)
}

fn is_excluded_owner_path(path: &str) -> bool {
    let norm = normalize_prompt_path(path);
    norm.starts_with(".pdd/")
        || norm.starts_with("fixtures/")
        || norm.starts_with("testdata/")
        || norm.contains("/.pdd/")
        || norm.contains("/fixtures/")
        || norm.contains("/testdata/")
}

fn is_builtin_port_prefix(prefix: &str) -> bool {
    matches!(
        prefix.to_ascii_lowercase().as_str(),
        "compute"
            | "clock"
            | "time"
            | "state"
            | "world"
            | "kv"
            | "key-value"
            | "collection"
            | "blob"
            | "sql"
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_mocked_port_takes_findings<F>(
    rel_path: &str,
    fixture_arg_checks: Vec<FixtureArgCheck>,
    visible_set: &HashSet<String>,
    linked_prompts: &[String],
    entry_prompts: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    if fixture_arg_checks.is_empty() {
        return;
    }

    let mut all_prompt_paths: BTreeSet<String> = BTreeSet::new();
    for p in visible_set {
        if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
            all_prompt_paths.insert(normalize_prompt_path(p));
        }
    }
    for p in linked_prompts {
        if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
            all_prompt_paths.insert(normalize_prompt_path(p));
        }
    }
    for p in entry_prompts {
        if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
            all_prompt_paths.insert(normalize_prompt_path(p));
        }
    }

    let mut prompt_text_cache: HashMap<String, Option<String>> = HashMap::new();
    let mut reported_takes_ports: HashSet<String> = HashSet::new();

    for FixtureArgCheck {
        scope_label,
        port_name,
        arg_objects,
    } in fixture_arg_checks
    {
        if reported_takes_ports.contains(&port_name) {
            continue;
        }
        let Some((prefix, op)) = port_name.split_once('.') else {
            continue;
        };
        if is_builtin_port_prefix(prefix) {
            continue;
        }

        let mut matching_owners: Vec<(String, String)> = Vec::new();
        let mut wrapper_exempts_port = false;
        let mut incomplete_candidates = false;
        for cand in &all_prompt_paths {
            if !prompt_matches_port_prefix(cand, prefix) {
                continue;
            }
            let text_opt = prompt_text_cache
                .entry(cand.clone())
                .or_insert_with(|| read_file(cand));
            let Some(text) = text_opt.as_deref() else {
                // An unreadable matching candidate prevents establishing a unique owner.
                incomplete_candidates = true;
                break;
            };
            if is_native_only_prompt(text) {
                continue;
            }
            let ext_ports = parse_plain_markdown_ports(text);
            // A current scenario entry prompt matching `<prefix>` that declares `port_name`
            // in `## External ports` explicitly marks `port_name` as an external boundary for
            // this scenario (without letting an unrelated non-entry sibling prompt globally
            // turn off Guard 4c for other scenarios!).
            if entry_prompts.contains(cand) && ext_ports.contains(port_name.as_str()) {
                wrapper_exempts_port = true;
                break;
            }
            let ops = extract_prose_operations(text);
            if !ops.contains(op) && extract_interface_takes_keys(text, op).is_none() {
                continue;
            }
            // Any matching prompt (entry or linked) owning `<op>` that declares `port_name` in
            // `## External ports` or explicitly calls `port_name` wraps an external boundary of
            // the same name — exempt `port_name` cleanly without manufacturing a bogus owner.
            if ext_ports.contains(port_name.as_str())
                || parse_plain_markdown_calls(text)
                    .into_iter()
                    .any(|c| c.valid && c.full == port_name)
            {
                wrapper_exempts_port = true;
                break;
            }
            matching_owners.push((cand.clone(), text.to_string()));
        }

        if incomplete_candidates || wrapper_exempts_port || matching_owners.len() != 1 {
            continue;
        }
        let (owner_path, owner_text) = &matching_owners[0];
        let Some(takes_keys) = extract_interface_takes_keys(owner_text, op) else {
            continue;
        };
        let allowed: HashSet<&str> = takes_keys.iter().map(String::as_str).collect();

        for arg_obj in &arg_objects {
            let mut unknown: Vec<&str> = arg_obj
                .keys()
                .map(String::as_str)
                .filter(|k| !allowed.contains(*k))
                .collect();
            if !unknown.is_empty() {
                unknown.sort_unstable();
                if reported_takes_ports.insert(port_name.clone()) {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            14,
                            CODE_MOCKED_PORT_OWNER_MISMATCH,
                            "scenario",
                            crate::rules::registry::rule_default_severity(
                                CODE_MOCKED_PORT_OWNER_MISMATCH,
                            ),
                            format!(
                                "({scope_label}) Mock `fixture.lookup` `cases[].args` uses undeclared top-level key(s) [{}] not in `{owner_path}#{op}` `Takes` schema.",
                                unknown.join(", ")
                            ),
                            Some(format!(
                                "Align `cases[].args` keys for `{port_name}` with `{owner_path}#{op}` `Takes` keys ({}).",
                                takes_keys.join(", ")
                            )),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn as_map(v: Value) -> serde_json::Map<String, Value> {
        v.as_object().cloned().expect("object")
    }

    #[test]
    fn catches_unknown_takes_arg_keys_and_deduplicates_per_port() {
        let invoices = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, mode?: \"soft\" \\| \"hard\", reason?: text }` | `{ closed: bool }` |\n";
        let draw = "# Draw\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `draw_paths_in` | `{ cwd, paths: text[], check: bool, theme, out_dir? }` | `{ ok: bool }` |\n";
        let checks = vec![
            FixtureArgCheck {
                scope_label: "simulation.billing.closeInvoice".to_string(),
                port_name: "billing.closeInvoice".to_string(),
                arg_objects: vec![
                    as_map(json!({ "invoiceId": "inv-1" })),
                    as_map(json!({ "wrong_field": "inv-2" })),
                ],
            },
            FixtureArgCheck {
                scope_label: "simulation.prompt-draw.draw_paths_in".to_string(),
                port_name: "prompt-draw.draw_paths_in".to_string(),
                arg_objects: vec![as_map(
                    json!({ "cwd": "/repo", "paths": ["a.prompt.md"], "colour": "auto" }),
                )],
            },
        ];
        let vis: HashSet<String> = [
            "prompts/billing/invoices.prompt.md".to_string(),
            "prompts/cli/prompt-draw.prompt.md".to_string(),
            "prompts/web/checkout.prompt.md".to_string(),
        ]
        .into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            checks,
            &vis,
            &[],
            &HashSet::new(),
            &mut |p| match p {
                "prompts/billing/invoices.prompt.md" => Some(invoices.to_string()),
                "prompts/cli/prompt-draw.prompt.md" => Some(draw.to_string()),
                _ => None,
            },
            &mut findings,
        );
        assert_eq!(findings.len(), 2, "{findings:?}");
        assert_eq!(findings[0].code(), CODE_MOCKED_PORT_OWNER_MISMATCH);
        assert_eq!(findings[0].default_severity(), "error");
        assert!(
            findings[0].detail().contains("invoiceId"),
            "{:?}",
            findings[0]
        );
        assert!(
            findings[0]
                .detail()
                .contains("prompts/billing/invoices.prompt.md#closeInvoice"),
            "{:?}",
            findings[0]
        );
        assert_eq!(findings[1].code(), CODE_MOCKED_PORT_OWNER_MISMATCH);
        assert!(findings[1].detail().contains("colour"), "{:?}", findings[1]);
        assert!(
            findings[1]
                .detail()
                .contains("prompts/cli/prompt-draw.prompt.md#draw_paths_in"),
            "{:?}",
            findings[1]
        );
    }

    #[test]
    fn allows_valid_subset_optional_and_nested_takes_args() {
        let invoices = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, mode?: \"soft\" \\| \"hard\", meta?: object }` | `{ closed: bool }` |\n";
        let checks = vec![FixtureArgCheck {
            scope_label: "simulation.billing.closeInvoice".to_string(),
            port_name: "billing.closeInvoice".to_string(),
            arg_objects: vec![
                as_map(json!({ "invoice_id": "inv-1" })),
                as_map(
                    json!({ "invoice_id": "inv-2", "mode": "hard", "meta": { "nested_extra": 42 } }),
                ),
            ],
        }];
        let vis: HashSet<String> = ["prompts/billing/invoices.prompt.md".to_string()].into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            checks,
            &vis,
            &[],
            &HashSet::new(),
            &mut |p| (p == "prompts/billing/invoices.prompt.md").then(|| invoices.to_string()),
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn skips_ambiguous_native_builtin_untyped_and_shadowed_takes_owners() {
        let email = "# Email\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ account_id: text }` | `{ ok: bool }` |\n";
        let lead = "# Lead\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ project_id: text }` | `{ ok: bool }` |\n";
        let native = "---\nkind: native-only\nreason: host\n---\n# Gateway\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `charge` | `{ amount_cents: int }` | `{ ok: bool }` |\n";
        let untyped = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `sync` | Prose description | `{ ok: bool }` |\n| `open_call` | `{ invoice_id: text, ... }` | `{ ok: bool }` |\n| `closeInvoice` | `{ invoice_id: text }` | `{ closed: bool }` |\n";
        let checks = vec![
            FixtureArgCheck {
                scope_label: "simulation.agents.run".to_string(),
                port_name: "agents.run".to_string(),
                arg_objects: vec![as_map(json!({ "anything": 1 }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.billing.charge".to_string(),
                port_name: "billing.charge".to_string(),
                arg_objects: vec![as_map(json!({ "wrong_key": 100 }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.billing.sync".to_string(),
                port_name: "billing.sync".to_string(),
                arg_objects: vec![as_map(json!({ "any_key": true }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.billing.open_call".to_string(),
                port_name: "billing.open_call".to_string(),
                arg_objects: vec![as_map(json!({ "extra_key": true }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.clock.now".to_string(),
                port_name: "clock.now".to_string(),
                arg_objects: vec![as_map(json!({ "tz": "UTC" }))],
            },
        ];
        let vis: HashSet<String> = [
            "prompts/agents/email.prompt.md".to_string(),
            "prompts/agents/lead.prompt.md".to_string(),
            "prompts/billing/native-gateway.prompt.md".to_string(),
            "prompts/billing/invoices.prompt.md".to_string(),
        ]
        .into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            checks,
            &vis,
            &[],
            &HashSet::new(),
            &mut |p| match p {
                "prompts/agents/email.prompt.md" => Some(email.to_string()),
                "prompts/agents/lead.prompt.md" => Some(lead.to_string()),
                "prompts/billing/native-gateway.prompt.md" => Some(native.to_string()),
                "prompts/billing/invoices.prompt.md" => Some(untyped.to_string()),
                _ => None,
            },
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn bails_out_on_labeled_prose_union_objects_open_without_comma_and_multi_table_headers() {
        // P1-1: Labeled prose (`Options: fast, safe`, `Body: email, password`, `options: a, b`).
        assert_eq!(parse_structured_takes_cell("Options: fast, safe"), None);
        assert_eq!(parse_structured_takes_cell("Body: email, password"), None);
        assert_eq!(parse_structured_takes_cell("options: fast, safe"), None);
        assert_eq!(
            parse_structured_takes_cell("user_id: text, limit?: int"),
            Some(vec!["user_id".to_string(), "limit".to_string()])
        );

        // P1-2: Union object shapes (`{ a: text } | { b: text }`, nested `{ a: { x: 1 } } | { b: 2 }`).
        assert_eq!(
            parse_structured_takes_cell("`{ a: text } | { b: text }`"),
            None
        );
        assert_eq!(
            parse_structured_takes_cell("`{ a: { x: 1 } } | { b: 2 }`"),
            None
        );
        assert_eq!(
            parse_structured_takes_cell("`{ a: text } or { b: text }`"),
            None
        );

        // P1-3: Open object without comma (`{ user_id: text ... }`, `{ user_id: text … }`, `{ ... }`).
        assert_eq!(parse_structured_takes_cell("`{ user_id: text ... }`"), None);
        assert_eq!(parse_structured_takes_cell("`{ user_id: text … }`"), None);
        assert_eq!(parse_structured_takes_cell("`{ ... }`"), None);
        assert_eq!(
            parse_structured_takes_cell("`{ user_id: text, ... }`"),
            None
        );
        // Closed top-level object with nested open sub-object still parses top-level keys cleanly.
        assert_eq!(
            parse_structured_takes_cell("`{ user_id: text, opts?: { a: int, ... } }`"),
            Some(vec!["user_id".to_string(), "opts".to_string()])
        );

        // P1-4: Multiple Markdown tables in the same `## Interface` section must reset headers.
        let multi_table_prompt = concat!(
            "# Multi-table\n\n",
            "## Interface\n\n",
            "| Operation | Takes | Returns |\n",
            "|---|---|---|\n",
            "| `first_op` | `{ alpha: text }` | `{ ok: bool }` |\n",
            "\n",
            "| Error | Example |\n",
            "|---|---|\n",
            "| `second_op` | `{ not_takes: text }` |\n",
            "\n",
            "Additional operations:\n",
            "| Notes | Operation | Takes |\n",
            "|---|---|---|\n",
            "| Reordered | `third_op` | `{ gamma: text }` |\n",
        );
        assert_eq!(
            extract_interface_takes_keys(multi_table_prompt, "first_op"),
            Some(vec!["alpha".to_string()])
        );
        // Second table has no Operation/Takes header; Table 1's header_cols must NOT leak into it.
        assert_eq!(
            extract_interface_takes_keys(multi_table_prompt, "second_op"),
            None
        );
        // Third table reorders Operation/Takes into columns 1 and 2 and parses accurately.
        assert_eq!(
            extract_interface_takes_keys(multi_table_prompt, "third_op"),
            Some(vec!["gamma".to_string()])
        );

        // End-to-end check: all 4 false-positive shapes produce 0 findings while genuine mismatch
        // on the reordered third table still emits 1 error.
        let prompt = concat!(
            "# Safety\n\n",
            "## Interface\n\n",
            "| Operation | Takes | Returns |\n",
            "|---|---|---|\n",
            "| `labeled_opts` | Options: fast, safe | `{ ok: bool }` |\n",
            "| `labeled_body` | Body: email, password | `{ ok: bool }` |\n",
            "| `union_input` | `{ a: text } \\| { b: text }` | `{ ok: bool }` |\n",
            "| `open_nocomma` | `{ user_id: text ... }` | `{ ok: bool }` |\n",
            "\n",
            "| Error | Example |\n",
            "|---|---|\n",
            "| `error_row_op` | `{ fake_key: text }` |\n",
            "\n",
            "| Notes | Operation | Takes |\n",
            "|---|---|---|\n",
            "| Reordered | `reordered_op` | `{ expected_key: text }` |\n",
        );
        let vis: HashSet<String> = ["prompts/svc/safety.prompt.md".to_string()].into();
        let checks = vec![
            FixtureArgCheck {
                scope_label: "simulation.svc.labeled_opts".to_string(),
                port_name: "svc.labeled_opts".to_string(),
                arg_objects: vec![as_map(json!({ "fast": true }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.svc.labeled_body".to_string(),
                port_name: "svc.labeled_body".to_string(),
                arg_objects: vec![as_map(json!({ "email": "a@b.c", "password": "secret" }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.svc.union_input".to_string(),
                port_name: "svc.union_input".to_string(),
                arg_objects: vec![as_map(json!({ "b": "branch-b" }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.svc.open_nocomma".to_string(),
                port_name: "svc.open_nocomma".to_string(),
                arg_objects: vec![as_map(json!({ "user_id": "u1", "extra": 42 }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.svc.error_row_op".to_string(),
                port_name: "svc.error_row_op".to_string(),
                arg_objects: vec![as_map(json!({ "anything": true }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.svc.reordered_op".to_string(),
                port_name: "svc.reordered_op".to_string(),
                arg_objects: vec![as_map(json!({ "wrong_key": "nope" }))],
            },
        ];
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/safety.json",
            checks,
            &vis,
            &[],
            &HashSet::new(),
            &mut |p| (p == "prompts/svc/safety.prompt.md").then(|| prompt.to_string()),
            &mut findings,
        );
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].code(), CODE_MOCKED_PORT_OWNER_MISMATCH);
        assert!(
            findings[0].detail().contains("wrong_key")
                && findings[0].detail().contains("reordered_op"),
            "{:?}",
            findings[0]
        );
    }

    #[test]
    fn unbraced_returns_keeps_required_keys_when_optional_keys_present() {
        let prompt = "# Service\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `create` | `name: text, note?: text` | `id: text, reason?: text` |\n";
        assert_eq!(
            extract_interface_required_return_keys(prompt, "create"),
            Some(vec!["id".to_string()])
        );
    }

    #[test]
    fn thin_wrapper_entry_with_different_external_arg_names_is_not_flagged() {
        let wrapper = "# Mail\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n- `mail.send`\n";
        let checks = vec![FixtureArgCheck {
            scope_label: "simulation.mail.send".to_string(),
            port_name: "mail.send".to_string(),
            arg_objects: vec![as_map(json!({ "to": "alice@example.com" }))],
        }];
        let vis: HashSet<String> = ["prompts/mail.prompt.md".to_string()].into();
        let entry: HashSet<String> = ["prompts/mail.prompt.md".to_string()].into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/mail.json",
            checks,
            &vis,
            &[],
            &entry,
            &mut |p| (p == "prompts/mail.prompt.md").then(|| wrapper.to_string()),
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn unbraced_natural_language_prose_is_rejected_and_nested_segments_normalize() {
        let prose = "# Svc\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `send` | `example: send the full name, note: omit for guests` | `{ ok: bool }` |\n";
        assert_eq!(extract_interface_takes_keys(prose, "send"), None);

        assert!(prompt_matches_port_prefix(
            "prompts/mail-gateway.prompt.md",
            "mail_gateway"
        ));
        assert!(prompt_matches_port_prefix(
            "prompts/partners/pay-roll/worker.prompt.md",
            "payroll"
        ));
        assert!(
            !prompt_matches_port_prefix("prompts/ops/order-mail.prompt.md", "mail"),
            "coincidental -mail suffix must NOT match unrelated mail port"
        );
    }

    #[test]
    fn thin_wrapper_does_not_manufacture_unique_owner_from_unrelated_prompt() {
        let wrapper = "# Mail\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ sent: bool }` | `mail.send` |\n\n## External ports\n- `mail.send`\n";
        let unrelated = "# Staff Mail\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `send` | `{ recipient: text }` | `{ ok: bool }` |\n";
        let checks = vec![FixtureArgCheck {
            scope_label: "simulation.mail.send".to_string(),
            port_name: "mail.send".to_string(),
            arg_objects: vec![as_map(json!({ "to": "alice@example.com" }))],
        }];
        let vis: HashSet<String> = [
            "prompts/mail.prompt.md".to_string(),
            "prompts/mail/staff.prompt.md".to_string(),
        ]
        .into();
        let entry: HashSet<String> = ["prompts/mail.prompt.md".to_string()].into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/mail.json",
            checks,
            &vis,
            &[],
            &entry,
            &mut |p| match p {
                "prompts/mail.prompt.md" => Some(wrapper.to_string()),
                "prompts/mail/staff.prompt.md" => Some(unrelated.to_string()),
                _ => None,
            },
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn braced_semicolon_nested_prompt_root_unreadable_and_linked_wrappers_are_sound() {
        assert_eq!(
            parse_structured_object_keys("{ id: text; name: text }", true),
            None
        );

        assert!(!prompt_matches_port_prefix(
            "shop/prompts/mail/gateway.prompt.md",
            "shop"
        ));
        assert!(!prompt_matches_port_prefix(
            "shop/prompts/mail/gateway.prompt.md",
            "prompts"
        ));
        assert!(prompt_matches_port_prefix(
            "shop/prompts/mail/gateway.prompt.md",
            "mail"
        ));
        assert_eq!(
            prompt_part_dir("packages/api/prompts/billing/invoices.prompt.md"),
            Some("packages/api/prompts/billing")
        );
        assert_ne!(
            prompt_part_dir("packages/api/prompts/billing/invoices.prompt.md"),
            prompt_part_dir("packages/web/prompts/billing/checkout.prompt.md")
        );

        // Wrapper with different operation name (`notify_customer`) declaring `## External ports: mail.send`
        // alongside unrelated `prompts/mail/staff.prompt.md#send` -> 0 findings!
        let wrapper_diff_op = "# Mail\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `notify_customer` | `{ user: text }` | `{ ok: bool }` | `mail.send` |\n\n## External ports\n- `mail.send`\n";
        let staff = "# Staff\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `send` | `{ recipient: text }` | `{ ok: bool }` |\n";
        let mut f1 = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/mail.json",
            vec![FixtureArgCheck {
                scope_label: "simulation.mail.send".to_string(),
                port_name: "mail.send".to_string(),
                arg_objects: vec![as_map(json!({ "to": "a@b.com" }))],
            }],
            &[
                "prompts/mail.prompt.md".to_string(),
                "prompts/mail/staff.prompt.md".to_string(),
            ]
            .into(),
            &[],
            &["prompts/mail.prompt.md".to_string()].into(),
            &mut |p| match p {
                "prompts/mail.prompt.md" => Some(wrapper_diff_op.to_string()),
                "prompts/mail/staff.prompt.md" => Some(staff.to_string()),
                _ => None,
            },
            &mut f1,
        );
        assert!(
            f1.is_empty(),
            "wrapper with different op name must exempt port: {f1:?}"
        );

        // Linked wrapper calling `mail.send` (without `## External ports`) -> 0 findings!
        let linked_wrapper = "# Gateway\n\n## Interface\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `send` | `{ recipient: text }` | `{ ok: bool }` | `mail.send` |\n";
        let mut f2 = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            vec![FixtureArgCheck {
                scope_label: "simulation.mail.send".to_string(),
                port_name: "mail.send".to_string(),
                arg_objects: vec![as_map(json!({ "to": "a@b.com" }))],
            }],
            &["prompts/mail/gateway.prompt.md".to_string()].into(),
            &["prompts/mail/gateway.prompt.md".to_string()],
            &["prompts/checkout.prompt.md".to_string()].into(),
            &mut |p| (p == "prompts/mail/gateway.prompt.md").then(|| linked_wrapper.to_string()),
            &mut f2,
        );
        assert!(
            f2.is_empty(),
            "linked wrapper calling mail.send must exempt port: {f2:?}"
        );

        // Unreadable second matching candidate prevents manufacturing a unique owner!
        let mut f3 = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            vec![FixtureArgCheck {
                scope_label: "simulation.mail.send".to_string(),
                port_name: "mail.send".to_string(),
                arg_objects: vec![as_map(json!({ "to": "a@b.com" }))],
            }],
            &[
                "prompts/mail/staff.prompt.md".to_string(),
                "prompts/mail/unreadable.prompt.md".to_string(),
            ]
            .into(),
            &[],
            &["prompts/checkout.prompt.md".to_string()].into(),
            &mut |p| (p == "prompts/mail/staff.prompt.md").then(|| staff.to_string()),
            &mut f3,
        );
        assert!(
            f3.is_empty(),
            "unreadable matching candidate must prevent uniqueness claim: {f3:?}"
        );
    }
}

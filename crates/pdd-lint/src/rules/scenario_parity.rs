// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Four 100%-deterministic offline runtime-parity guards for scenarios:
//! 1. `self-bound-port-prompt` (+ `port-prompt-recursion-cycle`) [error]
//! 2. `unbacked-world-mutation` + `unbacked-world-seed` [error]
//! 3. `undeclared-html-selector` + `undeclared-screen-action` [error]
//! 4. Structural `mocked-port-owner-mismatch` [error]
//!
//! Every rule supports clean suppression via scenario JSON `"lint_suppress": ["<code>"]`
//! or prompt Markdown `<!-- pdd-lint-disable <code> -->`.

use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::{markdown_context_paths, parse_prompt_frontmatter};
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::prompt_meta::scan_markdown_lines_and_fences;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::OnceLock;

pub const CODE_SELF_BOUND_PORT_PROMPT: &str = "self-bound-port-prompt";
pub const CODE_PORT_PROMPT_CYCLE: &str = "port-prompt-recursion-cycle";
pub const CODE_UNBACKED_WORLD_MUTATION: &str = "unbacked-world-mutation";
pub const CODE_UNBACKED_WORLD_SEED: &str = "unbacked-world-seed";
pub const CODE_UNDECLARED_HTML_SELECTOR: &str = "undeclared-html-selector";
pub const CODE_UNDECLARED_SCREEN_ACTION: &str = "undeclared-screen-action";
pub const CODE_MOCKED_PORT_OWNER_MISMATCH: &str = "mocked-port-owner-mismatch";

fn normalize_prompt_path(raw: &str) -> String {
    let trimmed = raw.trim();
    trimmed.strip_prefix("./").unwrap_or(trimmed).to_string()
}

fn scenario_suppresses(doc: &Value, code: &str) -> bool {
    for key in ["lint_suppress", "pdd_lint_suppress"] {
        if let Some(arr) = doc.get(key).and_then(Value::as_array) {
            for item in arr {
                if let Some(s) = item.as_str() {
                    if s.eq_ignore_ascii_case(code) || s.eq_ignore_ascii_case("all") {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn prompt_suppresses(prompt_text: &str, code: &str) -> bool {
    for line in prompt_text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("<!--") {
            if let Some(inner) = rest.strip_suffix("-->") {
                if let Some(codes) = inner.trim().strip_prefix("pdd-lint-disable") {
                    for tok in codes.split(|c: char| c.is_whitespace() || c == ',' || c == ':') {
                        if tok.eq_ignore_ascii_case(code) || tok.eq_ignore_ascii_case("all") {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

#[derive(Debug, Clone)]
struct ParsedBinding {
    action: String,
    target_prompt: Option<String>,
    target_op: Option<String>,
    read_pointers: Vec<String>,
    write_pointers: Vec<String>,
    is_mock: bool,
    mock_return_objects: Vec<serde_json::Map<String, Value>>,
    mock_arg_objects: Vec<serde_json::Map<String, Value>>,
}

fn parse_shorthand_first_arg(inner: &str) -> Option<String> {
    let first = inner.split(',').next()?.trim();
    if first.is_empty() {
        return None;
    }
    let unquoted = first.trim_matches('"').trim_matches('\'').trim();
    Some(unquoted.to_string())
}

fn parse_shorthand_named_arg(inner: &str, name: &str) -> Option<String> {
    for part in inner.split(',') {
        let trimmed = part.trim();
        if let Some((k, v)) = trimmed.split_once('=') {
            if k.trim() == name {
                return Some(v.trim().trim_matches('"').trim_matches('\'').to_string());
            }
        }
    }
    None
}

fn parse_binding(val: &Value) -> Option<ParsedBinding> {
    if let Some(raw) = val.as_str() {
        let s = raw.trim();
        if s == "clock.now" || s.starts_with("clock.") {
            return Some(ParsedBinding {
                action: "clock.now".to_string(),
                target_prompt: None,
                target_op: None,
                read_pointers: vec!["/clock".to_string()],
                write_pointers: vec!["/clock".to_string()],
                is_mock: false,
                mock_return_objects: Vec::new(),
                mock_arg_objects: Vec::new(),
            });
        }
        let (head, inner) = if let Some((h, rest)) = s.split_once('(') {
            (h.trim(), rest.trim_end_matches(')').trim())
        } else {
            (s, "")
        };
        let mut read_pointers = Vec::new();
        let mut write_pointers = Vec::new();
        let mut target_prompt = None;
        let mut target_op = None;
        let mut is_mock = false;

        match head {
            "port.prompt" | "fake.prompt" | "http.prompt" => {
                if let Some(first) = parse_shorthand_first_arg(inner) {
                    if let Some((p, op)) = first.split_once('#') {
                        target_prompt = Some(normalize_prompt_path(p));
                        target_op = Some(op.trim().to_string());
                    } else {
                        target_prompt = Some(normalize_prompt_path(&first));
                    }
                }
            }
            "world.write" | "kv.put" | "key-value.put" | "collection.merge" | "collection.put"
            | "collection.write" | "collection.delete" | "collection.append" | "blob.write"
            | "sql.execute" => {
                let ptr = parse_shorthand_first_arg(inner).unwrap_or_default();
                read_pointers.push(ptr.clone());
                write_pointers.push(ptr);
            }
            "port.write" => {
                let ptr = parse_shorthand_first_arg(inner).unwrap_or_default();
                read_pointers.push(ptr.clone());
                write_pointers.push(ptr);
                is_mock = true;
            }
            "world.read"
            | "kv.get"
            | "key-value.get"
            | "collection.get"
            | "collection.get-or-null"
            | "collection.list"
            | "collection.query"
            | "blob.read"
            | "blob.stat"
            | "sql.query" => {
                let ptr = parse_shorthand_first_arg(inner).unwrap_or_default();
                read_pointers.push(ptr);
            }
            _ => {
                is_mock = !head.starts_with("compute.");
                if let Some(lp) = parse_shorthand_named_arg(inner, "log")
                    .or_else(|| parse_shorthand_named_arg(inner, "log_world_pointer"))
                {
                    read_pointers.push(lp.clone());
                    write_pointers.push(lp);
                }
                if let Some(wp) = parse_shorthand_named_arg(inner, "world")
                    .or_else(|| parse_shorthand_named_arg(inner, "world_pointer"))
                {
                    read_pointers.push(wp.clone());
                    write_pointers.push(wp);
                }
            }
        }
        return Some(ParsedBinding {
            action: head.to_string(),
            target_prompt,
            target_op,
            read_pointers,
            write_pointers,
            is_mock,
            mock_return_objects: Vec::new(),
            mock_arg_objects: Vec::new(),
        });
    }

    let obj = val.as_object()?;
    let action = obj
        .get("action")
        .or_else(|| obj.get("kind"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_string();

    let mut read_pointers = Vec::new();
    let mut write_pointers = Vec::new();
    let mut target_prompt = None;
    let mut target_op = None;
    let mut mock_return_objects = Vec::new();
    let mut mock_arg_objects = Vec::new();

    if matches!(
        action.as_str(),
        "port.prompt" | "fake.prompt" | "http.prompt"
    ) {
        if let Some(t) = obj.get("target").and_then(Value::as_str) {
            if let Some((p, op)) = t.split_once('#') {
                target_prompt = Some(normalize_prompt_path(p));
                target_op = Some(op.trim().to_string());
            } else {
                target_prompt = Some(normalize_prompt_path(t));
            }
        }
        if target_op.is_none() {
            if let Some(op) = obj
                .get("operation")
                .or_else(|| obj.get("op"))
                .and_then(Value::as_str)
            {
                target_op = Some(op.trim().to_string());
            }
        }
    }

    let wp = obj
        .get("world_pointer")
        .and_then(Value::as_str)
        .map(str::to_string);
    let lp = obj
        .get("log_world_pointer")
        .and_then(Value::as_str)
        .map(str::to_string);

    let is_write_action = matches!(
        action.as_str(),
        "world.write"
            | "key-value.put"
            | "kv.put"
            | "collection.merge"
            | "collection.put"
            | "collection.write"
            | "collection.delete"
            | "collection.append"
            | "blob.write"
            | "sql.execute"
            | "port.write"
            | "fixture.lookup"
    );
    let is_read_action = matches!(
        action.as_str(),
        "world.read"
            | "key-value.get"
            | "kv.get"
            | "collection.get"
            | "collection.get-or-null"
            | "collection.list"
            | "collection.query"
            | "blob.read"
            | "blob.stat"
            | "sql.query"
            | "clock.now"
    );

    if let Some(p) = wp {
        read_pointers.push(p.clone());
        if is_write_action {
            write_pointers.push(p);
        }
    }
    if let Some(p) = lp {
        read_pointers.push(p.clone());
        write_pointers.push(p);
    }

    let is_builtin = is_read_action
        || matches!(
            action.as_str(),
            "world.write"
                | "key-value.put"
                | "kv.put"
                | "collection.merge"
                | "collection.put"
                | "collection.write"
                | "collection.delete"
                | "collection.append"
                | "blob.write"
                | "sql.execute"
                | "port.prompt"
                | "fake.prompt"
                | "http.prompt"
                | "compute.hash_utf8"
                | "compute.hash_json"
        )
        || action.starts_with("compute.")
        || action.starts_with("clock.");

    let is_mock = !is_builtin;
    if is_mock {
        if let Some(cases) = obj.get("cases").and_then(Value::as_array) {
            for c in cases {
                if let Some(res) = c.get("result").and_then(Value::as_object) {
                    mock_return_objects.push(res.clone());
                }
                if action == "fixture.lookup" {
                    if let Some(args) = c
                        .get("args")
                        .and_then(Value::as_object)
                        .filter(|m| !m.is_empty())
                    {
                        mock_arg_objects.push(args.clone());
                    }
                }
            }
        }
        if let Some(rt) = obj.get("result_template").and_then(Value::as_object) {
            mock_return_objects.push(rt.clone());
        }
    }

    Some(ParsedBinding {
        action,
        target_prompt,
        target_op,
        read_pointers,
        write_pointers,
        is_mock,
        mock_return_objects,
        mock_arg_objects,
    })
}

fn collect_step_overrides(step: &Value) -> Vec<(String, Value)> {
    let mut out = Vec::new();
    match step.get("simulation_overrides") {
        Some(Value::Object(map)) => {
            for (k, v) in map {
                out.push((k.clone(), v.clone()));
            }
        }
        Some(Value::Array(arr)) => {
            for item in arr {
                if let Some(port) = item
                    .get("port")
                    .or_else(|| item.get("operation"))
                    .and_then(Value::as_str)
                {
                    if let Some(binding) = item.get("binding") {
                        out.push((port.to_string(), binding.clone()));
                    }
                }
            }
        }
        _ => {}
    }
    out
}

fn ptr_is_ancestor_or_eq(bound: &str, target: &str) -> bool {
    if bound.is_empty() || bound == "/" {
        return true;
    }
    if target == bound {
        return true;
    }
    let b = bound.trim_end_matches('/');
    target
        .strip_prefix(b)
        .is_some_and(|rest| rest.starts_with('/'))
}

fn ptr_covers_seed_root(bound: &str, top_key: &str) -> bool {
    if bound.is_empty() || bound == "/" {
        return true;
    }
    let root_ptr = format!("/{top_key}");
    bound == root_ptr
        || bound
            .strip_prefix(&root_ptr)
            .is_some_and(|rest| rest.starts_with('/'))
}

fn is_empty_seed_placeholder(v: &Value) -> bool {
    match v {
        Value::Null => true,
        Value::Bool(b) => !b,
        Value::Number(n) => {
            n.as_i64() == Some(0) || n.as_u64() == Some(0) || n.as_f64() == Some(0.0)
        }
        Value::String(s) => s.is_empty(),
        Value::Array(arr) => arr.is_empty(),
        Value::Object(map) => map.is_empty() || map.values().all(is_empty_seed_placeholder),
    }
}

/// Extract individual checks from either grouped object `{"AC1": [[...]]}` or flat array `[["AC1", ...]]`.
fn iter_step_checks(step: &Value) -> Vec<(String, Vec<Value>)> {
    let mut out = Vec::new();
    match step.get("checks") {
        Some(Value::Object(map)) => {
            for (crit, list) in map {
                if let Some(arr) = list.as_array() {
                    for chk in arr {
                        if let Some(items) = chk.as_array() {
                            out.push((crit.clone(), items.clone()));
                        }
                    }
                }
            }
        }
        Some(Value::Array(arr)) => {
            for chk in arr {
                if let Some(items) = chk.as_array() {
                    if items.len() >= 2 {
                        let crit = items[0].as_str().unwrap_or("check").to_string();
                        out.push((crit, items[1..].to_vec()));
                    }
                } else if let Some(obj) = chk.as_object() {
                    // Compiled v1 check object: {"criterion": ..., "world": {...}} or {"html": {...}}
                    let crit = obj
                        .get("criterion")
                        .or_else(|| obj.get("criterion_id"))
                        .and_then(Value::as_str)
                        .unwrap_or("check")
                        .to_string();
                    if obj.get("target").and_then(Value::as_str) == Some("world") {
                        if let Some(ptr) = obj.get("path").and_then(Value::as_str) {
                            let op = obj.get("op").and_then(Value::as_str).unwrap_or("=");
                            let norm_op = match op {
                                "equals" | "eq" => "=",
                                "not_equals" | "ne" => "!=",
                                "length" => "len",
                                other => other,
                            };
                            let mut v = vec![
                                Value::String("world".to_string()),
                                Value::String(ptr.to_string()),
                                Value::String(norm_op.to_string()),
                            ];
                            if let Some(exp) = obj.get("value").or_else(|| obj.get("expected")) {
                                v.push(exp.clone());
                            }
                            out.push((crit.clone(), v));
                        }
                    }
                    if let Some(w) = obj.get("world").and_then(Value::as_object) {
                        if let Some(ptr) = w
                            .get("pointer")
                            .or_else(|| w.get("path"))
                            .and_then(Value::as_str)
                        {
                            let op = w
                                .get("op")
                                .or_else(|| w.get("operator"))
                                .or_else(|| w.get("kind"))
                                .and_then(Value::as_str)
                                .unwrap_or("=");
                            let norm_op = match op {
                                "equals" | "eq" => "=",
                                "not_equals" | "ne" => "!=",
                                "length" => "len",
                                other => other,
                            };
                            let mut v = vec![
                                Value::String("world".to_string()),
                                Value::String(ptr.to_string()),
                                Value::String(norm_op.to_string()),
                            ];
                            if let Some(exp) = w.get("expected").or_else(|| w.get("value")) {
                                v.push(exp.clone());
                            }
                            out.push((crit.clone(), v));
                        }
                    }
                    if let Some(h) = obj.get("html").and_then(Value::as_object) {
                        if let Some(sel) = h.get("selector").and_then(Value::as_str) {
                            out.push((
                                crit,
                                vec![
                                    Value::String("html_compiled".to_string()),
                                    Value::String(sel.to_string()),
                                ],
                            ));
                        }
                    }
                }
            }
        }
        _ => {}
    }
    out
}

fn initial_world_satisfies_unchanged(
    initial_world: Option<&Value>,
    ptr: &str,
    op: &str,
    expected: Option<&Value>,
) -> bool {
    let current = initial_world.and_then(|w| w.pointer(ptr));
    match op {
        "=" | "==" => current.is_some() && current == expected,
        "not_exists" | "absent" => current.is_none(),
        "exists" => current.is_some(),
        "len" => match (current, expected.and_then(Value::as_u64)) {
            (Some(Value::Array(a)), Some(n)) => a.len() as u64 == n,
            (Some(Value::Object(m)), Some(n)) => m.len() as u64 == n,
            (Some(Value::String(s)), Some(n)) => s.chars().count() as u64 == n,
            _ => false,
        },
        "contains" => match (current, expected) {
            (Some(Value::String(s)), Some(Value::String(needle))) => s.contains(needle.as_str()),
            (Some(Value::Array(arr)), Some(val)) => arr.contains(val),
            _ => false,
        },
        "not_contains" => match (current, expected) {
            (Some(Value::String(s)), Some(Value::String(needle))) => !s.contains(needle.as_str()),
            (Some(Value::Array(arr)), Some(val)) => !arr.contains(val),
            (None, _) => true,
            _ => false,
        },
        "!=" => current.is_some() && current != expected,
        _ => false,
    }
}

/// Declared element IDs extracted from a UI screen prompt (literals + parameterized templates).
#[derive(Debug, Default)]
struct DeclaredUiIds {
    is_ui_prompt: bool,
    literals: HashSet<String>,
    templates: Vec<Regex>,
}

impl DeclaredUiIds {
    fn matches(&self, id: &str) -> bool {
        if self.literals.contains(id) {
            return true;
        }
        self.templates.iter().any(|re| re.is_match(id))
    }
}

fn compile_template_id_regex(raw: &str) -> Option<Regex> {
    // Convert `item-<id>` or `row-{slug}` or `cell-*` into `^item-[^/\s]+$`
    let mut pattern = String::from("^");
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0;
    let mut has_wildcard = false;
    while i < chars.len() {
        if chars[i] == '<' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '>') {
                pattern.push_str("[A-Za-z0-9_.:-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '{' {
            if let Some(end) = chars[i + 1..].iter().position(|&c| c == '}') {
                pattern.push_str("[A-Za-z0-9_.:-]+");
                has_wildcard = true;
                i += end + 2;
                continue;
            }
        }
        if chars[i] == '*' {
            pattern.push_str("[A-Za-z0-9_.:-]*");
            has_wildcard = true;
            i += 1;
            continue;
        }
        pattern.push_str(&regex::escape(&chars[i].to_string()));
        i += 1;
    }
    if !has_wildcard {
        return None;
    }
    pattern.push('$');
    Regex::new(&pattern).ok()
}

fn extract_ui_ids_from_text(text: &str, out: &mut DeclaredUiIds) {
    static TAG_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static BACKTICK_HASH_RE: OnceLock<Regex> = OnceLock::new();
    static HTML_ID_ATTR_RE: OnceLock<Regex> = OnceLock::new();
    static CTRL_HEADING_RE: OnceLock<Regex> = OnceLock::new();

    let tag_hash_re = TAG_HASH_RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:a|article|aside|audio|button|canvas|code|dd|details|dialog|div|dl|dt|fieldset|figcaption|figure|footer|form|h[1-6]|header|hr|img|input|label|legend|li|main|menu|meter|nav|ol|option|output|p|pre|progress|section|select|small|span|strong|summary|svg|table|tbody|td|textarea|tfoot|th|thead|time|tr|ul|video)#([A-Za-z][A-Za-z0-9_.:<>\{\}*-]*)").expect("re")
    });
    let backtick_hash_re = BACKTICK_HASH_RE
        .get_or_init(|| Regex::new(r"`#([A-Za-z][A-Za-z0-9_.:<>\{\}*-]*)`").expect("re"));
    let html_id_re = HTML_ID_ATTR_RE.get_or_init(|| {
        Regex::new(r#"\bid\s*=\s*["']([A-Za-z][A-Za-z0-9_.:<>\{\}*-]*)["']"#).expect("re")
    });
    let ctrl_heading_re = CTRL_HEADING_RE
        .get_or_init(|| Regex::new(r"(?im)^##\s+(?:Controls|Screen|Layout|Views)\b").expect("re"));

    let ops = extract_prose_operations(text);
    if ctrl_heading_re.is_match(text) || ops.contains("render") || ops.contains("handle_event") {
        out.is_ui_prompt = true;
    }

    let mut add_id = |raw: &str| {
        let cleaned = raw.trim_end_matches(['.', ',', ';', ':', ')']);
        if cleaned.is_empty() {
            return;
        }
        if cleaned.contains('<') || cleaned.contains('{') || cleaned.contains('*') {
            if let Some(re) = compile_template_id_regex(cleaned) {
                out.templates.push(re);
            }
        } else {
            out.literals.insert(cleaned.to_string());
        }
    };

    for cap in tag_hash_re.captures_iter(text) {
        add_id(&cap[1]);
    }
    for cap in backtick_hash_re.captures_iter(text) {
        add_id(&cap[1]);
    }
    for cap in html_id_re.captures_iter(text) {
        add_id(&cap[1]);
    }
}

fn collect_declared_ui_ids<F>(
    entry_prompt: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> Option<DeclaredUiIds>
where
    F: FnMut(&str) -> Option<String>,
{
    let entry_text = read_file(entry_prompt)?;
    let mut out = DeclaredUiIds::default();
    extract_ui_ids_from_text(&entry_text, &mut out);
    if !out.is_ui_prompt {
        return Some(out);
    }
    // Also inspect linked `.prompt.md` files (e.g. shared navigation shell) so shared controls are valid
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    visited.insert(entry_prompt.to_string());
    queue.push_back((entry_prompt.to_string(), entry_text));
    while let Some((path, text)) = queue.pop_front() {
        for dep in markdown_context_paths(&text, &path, visible_set) {
            if dep.ends_with(".prompt.md") && visited.insert(dep.clone()) {
                if let Some(dep_text) = read_file(&dep) {
                    extract_ui_ids_from_text(&dep_text, &mut out);
                    queue.push_back((dep, dep_text));
                }
            }
        }
    }
    Some(out)
}

fn extract_selector_ids(selector: &str) -> Vec<String> {
    static ATTR_BRACKET_RE: OnceLock<Regex> = OnceLock::new();
    static SEL_ID_RE: OnceLock<Regex> = OnceLock::new();
    let attr_re = ATTR_BRACKET_RE.get_or_init(|| Regex::new(r"\[[^\]]*\]").expect("re"));
    let sel_id_re =
        SEL_ID_RE.get_or_init(|| Regex::new(r"#([A-Za-z][A-Za-z0-9_.:-]*)").expect("re"));
    let stripped = attr_re.replace_all(selector, "");
    sel_id_re
        .captures_iter(&stripped)
        .map(|c| c[1].to_string())
        .collect()
}

fn strip_target_id(raw: &str) -> String {
    let trimmed = raw.trim();
    if let Some((_tag, id)) = trimmed.split_once('#') {
        id.trim().to_string()
    } else {
        trimmed.trim_start_matches('#').to_string()
    }
}

/// Extract structured `Returns` required top-level keys from a prompt's `## Interface` table for `op`.
/// Only returns keys when the cell clearly uses `{ key1, key2 }` or `key1: Type, key2: Type` syntax.
fn extract_interface_required_return_keys(
    prompt_text: &str,
    target_op: &str,
) -> Option<Vec<String>> {
    let scan = scan_markdown_lines_and_fences(prompt_text);
    let mut in_interface = false;
    let mut header_cols: Option<(usize, usize)> = None; // (op_col, returns_col)

    for item in scan.prose_lines() {
        let trimmed = item.text().trim();
        if trimmed.starts_with("## ") {
            let h = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
            in_interface = h.starts_with("interface");
            header_cols = None;
            continue;
        }
        if !in_interface || !trimmed.contains('|') {
            continue;
        }
        let cells: Vec<String> = trimmed
            .trim_matches('|')
            .split('|')
            .map(|c| c.trim().to_string())
            .collect();
        if cells
            .iter()
            .all(|c| c.chars().all(|ch| matches!(ch, '-' | ':' | ' ')))
        {
            continue;
        }
        if header_cols.is_none() {
            let op_idx = cells
                .iter()
                .position(|c| c.eq_ignore_ascii_case("operation") || c.eq_ignore_ascii_case("op"));
            let ret_idx = cells.iter().position(|c| {
                c.eq_ignore_ascii_case("returns") || c.eq_ignore_ascii_case("output")
            });
            if let (Some(o), Some(r)) = (op_idx, ret_idx) {
                header_cols = Some((o, r));
            }
            continue;
        }
        let (oi, ri) = header_cols.unwrap();
        let op_cell = cells
            .get(oi)
            .map(|s| s.trim_matches('`').trim())
            .unwrap_or("");
        if op_cell != target_op {
            continue;
        }
        let ret_cell = cells.get(ri).map(String::as_str).unwrap_or("").trim();
        let inner = ret_cell.trim_matches('`').trim();
        let braced = if let Some(b) = inner.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
            b
        } else if inner.contains(':') && inner.contains(',') {
            inner
        } else {
            return None;
        };
        let mut keys = Vec::new();
        // Split top-level comma-separated entries (ignoring nested `{...}` / `[...]`)
        let mut depth = 0i32;
        let mut start = 0usize;
        let bytes = braced.as_bytes();
        let mut parts = Vec::new();
        for (i, &b) in bytes.iter().enumerate() {
            match b {
                b'{' | b'[' | b'(' => depth += 1,
                b'}' | b']' | b')' => depth -= 1,
                b',' if depth == 0 => {
                    parts.push(&braced[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
        parts.push(&braced[start..]);
        for part in parts {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            let raw_key = p.split(':').next().unwrap_or("").trim().trim_matches('`');
            if raw_key.ends_with('?') {
                continue; // optional key
            }
            if !raw_key.is_empty()
                && raw_key
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                keys.push(raw_key.to_string());
            } else {
                // Looks like prose rather than structured object keys
                return None;
            }
        }
        if keys.len() >= 2 {
            return Some(keys);
        }
        return None;
    }
    None
}

fn split_markdown_table_cells(line: &str) -> Vec<String> {
    let mut s = line.trim();
    if let Some(rest) = s.strip_prefix('|') {
        s = rest;
    }
    if s.ends_with('|') && !s.ends_with("\\|") {
        s = &s[..s.len() - 1];
    }
    let mut cells = Vec::new();
    let mut cur = String::new();
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' && chars.peek() == Some(&'|') {
            chars.next();
            cur.push('|');
        } else if ch == '|' {
            cells.push(cur.trim().to_string());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    cells.push(cur.trim().to_string());
    cells
}

/// Extract all declared top-level `Takes` keys (required and optional `?`) from a prompt's
/// `## Interface`, `## Commands`, or `## Routes` table for `target_op`.
/// Returns `None` for prose, contract links, empty `{}`, or open `...` objects so callers never
/// produce false positives on untyped cells.
fn extract_interface_takes_keys(prompt_text: &str, target_op: &str) -> Option<Vec<String>> {
    let scan = scan_markdown_lines_and_fences(prompt_text);
    let mut in_table_section = false;
    let mut header_cols: Option<(usize, usize)> = None; // (op_col, takes_col)

    for item in scan.prose_lines() {
        let trimmed = item.text().trim();
        if trimmed.starts_with("## ") {
            let h = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
            in_table_section =
                h.starts_with("interface") || h.starts_with("commands") || h.starts_with("routes");
            header_cols = None;
            continue;
        }
        if !in_table_section || !trimmed.contains('|') {
            continue;
        }
        let cells = split_markdown_table_cells(trimmed);
        if cells
            .iter()
            .all(|c| c.chars().all(|ch| matches!(ch, '-' | ':' | ' ')))
        {
            continue;
        }
        if header_cols.is_none() {
            let op_idx = cells.iter().position(|c| {
                c.eq_ignore_ascii_case("operation")
                    || c.eq_ignore_ascii_case("op")
                    || c.eq_ignore_ascii_case("command")
                    || c.eq_ignore_ascii_case("route")
            });
            let takes_idx = cells.iter().position(|c| {
                c.eq_ignore_ascii_case("takes")
                    || c.eq_ignore_ascii_case("input")
                    || c.eq_ignore_ascii_case("inputs")
            });
            if let (Some(o), Some(t)) = (op_idx, takes_idx) {
                header_cols = Some((o, t));
            }
            continue;
        }
        let (oi, ti) = header_cols.unwrap();
        let op_cell = cells
            .get(oi)
            .map(|s| s.trim_matches('`').trim())
            .unwrap_or("");
        if op_cell != target_op {
            continue;
        }
        let takes_cell = cells.get(ti).map(String::as_str).unwrap_or("").trim();
        let inner = takes_cell.trim_matches('`').trim();
        let (braced, min_keys) =
            if let Some(b) = inner.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
                (b, 1usize)
            } else if inner.contains(':') && inner.contains(',') {
                (inner, 2usize)
            } else {
                return None;
            };
        let mut depth = 0i32;
        let mut start = 0usize;
        let mut parts = Vec::new();
        for (i, ch) in braced.char_indices() {
            match ch {
                '{' | '[' | '(' => depth += 1,
                '}' | ']' | ')' => depth -= 1,
                ',' if depth == 0 => {
                    parts.push(&braced[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
        if depth != 0 {
            return None;
        }
        parts.push(&braced[start..]);
        let mut keys = Vec::new();
        for part in parts {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            if p == "..." || p == "…" || p.starts_with("...") {
                return None;
            }
            let raw_key = p.split(':').next().unwrap_or("").trim().trim_matches('`');
            let key = raw_key.strip_suffix('?').unwrap_or(raw_key);
            let mut chars = key.chars();
            let valid_start = chars
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
            let valid_rest = chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'));
            if valid_start && valid_rest {
                keys.push(key.to_string());
            } else {
                return None;
            }
        }
        if keys.len() >= min_keys {
            return Some(keys);
        }
        return None;
    }
    None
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

fn is_native_only_prompt(text: &str) -> bool {
    let fm = parse_prompt_frontmatter(text);
    fm.error.is_none() && fm.kind.as_deref() == Some("native-only")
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

fn normalize_ident_token(raw: &str) -> String {
    raw.chars()
        .filter(|c| !matches!(c, '-' | '_'))
        .flat_map(char::to_lowercase)
        .collect()
}

fn prompt_matches_takes_prefix(prompt_path: &str, prefix: &str) -> bool {
    if prompt_matches_part_prefix(prompt_path, prefix) {
        return true;
    }
    let norm_prefix = normalize_ident_token(prefix);
    if norm_prefix.is_empty() {
        return false;
    }
    let stem = prompt_path
        .rsplit('/')
        .next()
        .unwrap_or("")
        .strip_suffix(".prompt.md")
        .unwrap_or("");
    if normalize_ident_token(stem) == norm_prefix {
        return true;
    }
    if let Some(part) = prompt_part_dir(prompt_path) {
        if normalize_ident_token(part) == norm_prefix
            || normalize_ident_token(&format!("{part}_{stem}")) == norm_prefix
        {
            return true;
        }
    }
    false
}

fn prompt_part_dir(prompt_path: &str) -> Option<&str> {
    let rest = prompt_path.strip_prefix("prompts/").unwrap_or(prompt_path);
    rest.split_once('/').map(|(part, _)| part)
}

fn prompt_matches_part_prefix(prompt_path: &str, prefix: &str) -> bool {
    let lower_prefix = prefix.to_ascii_lowercase();
    let lower_path = prompt_path.to_ascii_lowercase();
    if lower_path.contains(&format!("/{lower_prefix}/"))
        || lower_path.starts_with(&format!("{lower_prefix}/"))
    {
        return true;
    }
    let stem = lower_path
        .rsplit('/')
        .next()
        .unwrap_or("")
        .strip_suffix(".prompt.md")
        .unwrap_or("");
    stem == lower_prefix || stem.ends_with(&format!("-{lower_prefix}"))
}

/// Extract static `Calls` targets for `op` from a prompt's `## Interface` table.
fn extract_interface_calls(prompt_text: &str, target_op: &str) -> Vec<String> {
    let scan = scan_markdown_lines_and_fences(prompt_text);
    let mut in_interface = false;
    let mut header_cols: Option<(usize, usize)> = None;
    let mut out = Vec::new();

    for item in scan.prose_lines() {
        let trimmed = item.text().trim();
        if trimmed.starts_with("## ") {
            let h = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
            in_interface = h.starts_with("interface");
            header_cols = None;
            continue;
        }
        if !in_interface || !trimmed.contains('|') {
            continue;
        }
        let cells: Vec<String> = trimmed
            .trim_matches('|')
            .split('|')
            .map(|c| c.trim().to_string())
            .collect();
        if cells
            .iter()
            .all(|c| c.chars().all(|ch| matches!(ch, '-' | ':' | ' ')))
        {
            continue;
        }
        if header_cols.is_none() {
            let op_idx = cells
                .iter()
                .position(|c| c.eq_ignore_ascii_case("operation") || c.eq_ignore_ascii_case("op"));
            let calls_idx = cells.iter().position(|c| c.eq_ignore_ascii_case("calls"));
            if let (Some(o), Some(c)) = (op_idx, calls_idx) {
                header_cols = Some((o, c));
            }
            continue;
        }
        let (oi, ci) = header_cols.unwrap();
        let op_cell = cells
            .get(oi)
            .map(|s| s.trim_matches('`').trim())
            .unwrap_or("");
        if op_cell != target_op {
            continue;
        }
        if let Some(calls_cell) = cells.get(ci) {
            for tok in calls_cell.split(|c: char| c == ',' || c == ';' || c.is_whitespace()) {
                let t = tok.trim().trim_matches('`');
                if t.contains('.') && !matches!(t, "-" | "—") {
                    out.push(t.to_string());
                }
            }
        }
    }
    out
}

/// Run all 4 deterministic offline parity guards on a single resolved scenario document.
pub fn collect_scenario_parity_findings<F>(
    doc: &Value,
    rel_path: &str,
    visible_set: &HashSet<String>,
    declared_deps: Option<&BTreeSet<String>>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let top_entry = doc
        .get("entry_path")
        .and_then(Value::as_str)
        .or_else(|| {
            doc.get("entry_paths").and_then(|eps| {
                eps.as_str().or_else(|| {
                    eps.as_array()
                        .and_then(|a| a.first())
                        .and_then(Value::as_str)
                })
            })
        })
        .map(normalize_prompt_path);
    let top_prompt_text = top_entry.as_deref().and_then(&mut *read_file);

    let suppressed = |code: &str| -> bool {
        scenario_suppresses(doc, code)
            || top_prompt_text
                .as_deref()
                .is_some_and(|t| prompt_suppresses(t, code))
    };

    let top_sim_map: BTreeMap<String, Value> = doc
        .get("simulation")
        .and_then(Value::as_object)
        .map(|m| m.iter().map(|(k, v)| (k.clone(), v.clone())).collect())
        .unwrap_or_default();

    let steps = doc
        .get("steps")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    // Parse all top-level and step-override simulation bindings
    let mut top_parsed: BTreeMap<String, ParsedBinding> = BTreeMap::new();
    let mut all_read_ptrs: Vec<String> = Vec::new();
    let mut all_write_ptrs: Vec<String> = Vec::new();

    for (port, val) in &top_sim_map {
        if let Some(pb) = parse_binding(val) {
            all_read_ptrs.extend(pb.read_pointers.iter().cloned());
            all_write_ptrs.extend(pb.write_pointers.iter().cloned());
            top_parsed.insert(port.clone(), pb);
        }
    }
    for step in steps {
        for (_port, val) in collect_step_overrides(step) {
            if let Some(pb) = parse_binding(&val) {
                all_read_ptrs.extend(pb.read_pointers.iter().cloned());
                all_write_ptrs.extend(pb.write_pointers.iter().cloned());
            }
        }
    }

    // =========================================================================
    // GUARD 1: `self-bound-port-prompt` (error) + `port-prompt-recursion-cycle` (error)
    // =========================================================================
    if !suppressed(CODE_SELF_BOUND_PORT_PROMPT) {
        for (idx, step) in steps.iter().enumerate() {
            let step_id = step
                .get("id")
                .and_then(Value::as_str)
                .map(String::from)
                .unwrap_or_else(|| format!("step[{idx}]"));
            let step_entry = step
                .get("entry_path")
                .and_then(Value::as_str)
                .map(normalize_prompt_path)
                .or_else(|| top_entry.clone());
            let step_op = step
                .get("op")
                .or_else(|| step.get("operation"))
                .and_then(Value::as_str)
                .map(|s| s.trim().to_string());
            let (Some(entry), Some(op)) = (step_entry, step_op) else {
                continue;
            };

            let mut eff_sim = top_sim_map.clone();
            for (port, val) in collect_step_overrides(step) {
                if val.is_null() {
                    eff_sim.remove(&port);
                } else {
                    eff_sim.insert(port, val);
                }
            }
            for (port, val) in &eff_sim {
                let Some(pb) = parse_binding(val) else {
                    continue;
                };
                if matches!(
                    pb.action.as_str(),
                    "port.prompt" | "fake.prompt" | "http.prompt"
                ) && pb.target_prompt.as_deref() == Some(entry.as_str())
                    && pb.target_op.as_deref() == Some(op.as_str())
                {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            11,
                            CODE_SELF_BOUND_PORT_PROMPT,
                            "scenario",
                            "error",
                            format!(
                                "(steps.{step_id}) Step directly enters `{entry}#{op}` while simulation port `{port}` binds `{}` to the same prompt operation; this risks infinite self-recursion (`max-stack-depth-exceeded`).",
                                pb.action
                            ),
                            Some(format!(
                                "Override or remove `{port}` in `steps.{step_id}.simulation_overrides`, or move direct unit steps for `{entry}#{op}` into a scenario without a self-bound `port.prompt`."
                            )),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
            }
        }
    }

    if !suppressed(CODE_PORT_PROMPT_CYCLE) {
        // Build static adapter-call graph `(prompt, op) -> [(prompt, op)]`
        let adapter_targets: BTreeMap<String, (String, String)> = top_parsed
            .iter()
            .filter_map(|(port, pb)| {
                if matches!(
                    pb.action.as_str(),
                    "port.prompt" | "fake.prompt" | "http.prompt"
                ) {
                    if let (Some(tp), Some(to)) = (&pb.target_prompt, &pb.target_op) {
                        return Some((port.clone(), (tp.clone(), to.clone())));
                    }
                }
                None
            })
            .collect();

        if !adapter_targets.is_empty() {
            let mut prompt_cache: HashMap<String, String> = HashMap::new();
            let mut adj: BTreeMap<(String, String), Vec<(String, String)>> = BTreeMap::new();
            for (tp, to) in adapter_targets.values() {
                let text = prompt_cache
                    .entry(tp.clone())
                    .or_insert_with(|| read_file(tp).unwrap_or_default());
                let calls = extract_interface_calls(text, to);
                for called_port in calls {
                    if let Some(next_node) = adapter_targets.get(&called_port) {
                        adj.entry((tp.clone(), to.clone()))
                            .or_default()
                            .push(next_node.clone());
                    }
                }
            }
            // DFS cycle check
            let mut state: HashMap<(String, String), u8> = HashMap::new();
            let mut reported_cycle = false;
            fn dfs_cycle(
                u: &(String, String),
                adj: &BTreeMap<(String, String), Vec<(String, String)>>,
                state: &mut HashMap<(String, String), u8>,
            ) -> Option<String> {
                state.insert(u.clone(), 1);
                if let Some(nbrs) = adj.get(u) {
                    for v in nbrs {
                        match state.get(v).copied().unwrap_or(0) {
                            1 => return Some(format!("{}#{} -> {}#{}", u.0, u.1, v.0, v.1)),
                            0 => {
                                if let Some(c) = dfs_cycle(v, adj, state) {
                                    return Some(c);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                state.insert(u.clone(), 2);
                None
            }
            for node in adj.keys() {
                if state.get(node).copied().unwrap_or(0) == 0 {
                    if let Some(edge) = dfs_cycle(node, &adj, &mut state) {
                        if !reported_cycle {
                            reported_cycle = true;
                            findings.push(
                                RawFinding::new(
                                    rel_path,
                                    1,
                                    11,
                                    CODE_PORT_PROMPT_CYCLE,
                                    "scenario",
                                    "error",
                                    format!(
                                        "(simulation) Adapter `port.prompt` bindings form a static call cycle ({edge})."
                                    ),
                                    Some(
                                        "Break the adapter cycle by mocking one boundary or removing the recursive `port.prompt` binding."
                                            .to_string(),
                                    ),
                                )
                                .with_rerun("pdd lint"),
                            );
                        }
                    }
                }
            }
        }
    }

    // =========================================================================
    // GUARD 2: `unbacked-world-mutation` (error) + `unbacked-world-seed` (error)
    // =========================================================================
    let initial_world = doc.get("initial_world");

    if !suppressed(CODE_UNBACKED_WORLD_MUTATION) {
        let mut reported_mut_ptrs: HashSet<String> = HashSet::new();
        let mut active_write_ptrs = all_write_ptrs.clone();
        // Keep deduped write pointers from top-level + all overrides
        active_write_ptrs.sort();
        active_write_ptrs.dedup();

        for (idx, step) in steps.iter().enumerate() {
            let step_id = step
                .get("id")
                .and_then(Value::as_str)
                .map(String::from)
                .unwrap_or_else(|| format!("step[{idx}]"));
            for (_crit, items) in iter_step_checks(step) {
                if items.len() < 3 {
                    continue;
                }
                if items[0].as_str() != Some("world") {
                    continue;
                }
                let Some(ptr) = items[1].as_str() else {
                    continue;
                };
                let Some(op) = items[2].as_str() else {
                    continue;
                };
                let expected = items.get(3);

                if active_write_ptrs
                    .iter()
                    .any(|bound| ptr_is_ancestor_or_eq(bound, ptr))
                {
                    continue;
                }
                if initial_world_satisfies_unchanged(initial_world, ptr, op, expected) {
                    continue;
                }
                if reported_mut_ptrs.insert(ptr.to_string()) {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            12,
                            CODE_UNBACKED_WORLD_MUTATION,
                            "scenario",
                            "error",
                            format!(
                                "(steps.{step_id}) World path `{ptr}` is asserted to change (`{op}`), but no write-capable storage port in `simulation` covers `{ptr}`."
                            ),
                            Some(format!(
                                "Bind a write-capable storage port covering `{ptr}` (such as `world.write`, `kv.put`, `collection.merge`, or `port.write`) in `simulation` and declare it in the owning prompt."
                            )),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
            }
        }
    }

    if !suppressed(CODE_UNBACKED_WORLD_SEED) && !top_sim_map.is_empty() {
        if let Some(iw_obj) = initial_world.and_then(Value::as_object) {
            let mut combined_ptrs: Vec<String> = all_read_ptrs
                .iter()
                .chain(all_write_ptrs.iter())
                .cloned()
                .collect();
            combined_ptrs.sort();
            combined_ptrs.dedup();

            for (key, val) in iw_obj {
                if key == "clock" || key == "$seed" {
                    continue;
                }
                if is_empty_seed_placeholder(val) {
                    continue;
                }
                if combined_ptrs
                    .iter()
                    .any(|bound| ptr_covers_seed_root(bound, key))
                {
                    continue;
                }
                findings.push(
                    RawFinding::new(
                        rel_path,
                        1,
                        12,
                        CODE_UNBACKED_WORLD_SEED,
                        "scenario",
                        "error",
                        format!(
                            "(initial_world.{key}) Seeded `initial_world.{key}` is non-empty, but no storage or log port in `simulation` reads or writes `/{key}`."
                        ),
                        Some(format!(
                            "Bind a storage port covering `/{key}` (such as `world.read(/{key})` / `world.write(/{key})` or `kv.get`/`kv.put`), or pass the value in step `input` instead of `initial_world.{key}`."
                        )),
                    )
                    .with_rerun("pdd lint"),
                );
            }
        }
    }

    // =========================================================================
    // GUARD 3: `undeclared-html-selector` (error) + `undeclared-screen-action` (error)
    // =========================================================================
    let check_html = !suppressed(CODE_UNDECLARED_HTML_SELECTOR);
    let check_action = !suppressed(CODE_UNDECLARED_SCREEN_ACTION);

    if check_html || check_action {
        let mut ui_cache: HashMap<String, Option<DeclaredUiIds>> = HashMap::new();
        let mut reported_selectors: HashSet<(String, String)> = HashSet::new();
        let mut reported_actions: HashSet<(String, String)> = HashSet::new();

        for (idx, step) in steps.iter().enumerate() {
            let step_id = step
                .get("id")
                .and_then(Value::as_str)
                .map(String::from)
                .unwrap_or_else(|| format!("step[{idx}]"));
            let Some(step_entry) = step
                .get("entry_path")
                .and_then(Value::as_str)
                .map(normalize_prompt_path)
                .or_else(|| top_entry.clone())
            else {
                continue;
            };
            if !visible_set.is_empty() && !visible_set.contains(&step_entry) {
                continue;
            }
            let declared = ui_cache
                .entry(step_entry.clone())
                .or_insert_with(|| collect_declared_ui_ids(&step_entry, visible_set, read_file));
            let Some(ui_ids) = declared.as_ref().filter(|u| u.is_ui_prompt) else {
                continue;
            };

            // Only enforce when the screen prompt actually declares at least one ID
            if ui_ids.literals.is_empty() && ui_ids.templates.is_empty() {
                continue;
            }

            if check_html {
                for (_crit, items) in iter_step_checks(step) {
                    if items.len() < 2 {
                        continue;
                    }
                    let Some(kind) = items[0].as_str() else {
                        continue;
                    };
                    if !kind.starts_with("html_") {
                        continue;
                    }
                    let Some(selector) = items[1].as_str() else {
                        continue;
                    };
                    for id in extract_selector_ids(selector) {
                        if !ui_ids.matches(&id)
                            && reported_selectors.insert((step_entry.clone(), id.clone()))
                        {
                            findings.push(
                                RawFinding::new(
                                    rel_path,
                                    1,
                                    13,
                                    CODE_UNDECLARED_HTML_SELECTOR,
                                    "scenario",
                                    "error",
                                    format!(
                                        "(steps.{step_id}) HTML check selector `{selector}` references `#{id}`, which is not declared in `{step_entry}` (or its linked UI prompts)."
                                    ),
                                    Some(format!(
                                        "Declare `Tag#{id}` under `## Controls` or `Display-only` in `{step_entry}`, or fix the selector typo in `{rel_path}`."
                                    )),
                                )
                                .with_rerun("pdd lint"),
                            );
                        }
                    }
                }
            }

            let cur_step_op = step
                .get("op")
                .or_else(|| step.get("operation"))
                .and_then(Value::as_str);
            if check_action && cur_step_op == Some("handle_event") {
                if let Some(ev) = step
                    .get("input")
                    .and_then(|i| i.get("event"))
                    .and_then(Value::as_object)
                {
                    let kind = ev
                        .get("kind")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .trim()
                        .to_ascii_lowercase();
                    let is_dom_control_event = matches!(
                        kind.as_str(),
                        "button"
                            | "click"
                            | "submit"
                            | "link"
                            | "input"
                            | "change"
                            | "toggle"
                            | "select"
                    );
                    if is_dom_control_event {
                        let raw_target = ev
                            .get("target")
                            .or_else(|| ev.get("id"))
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let target_id = strip_target_id(raw_target);
                        if !target_id.is_empty()
                            && !ui_ids.matches(&target_id)
                            && reported_actions.insert((step_entry.clone(), target_id.clone()))
                        {
                            findings.push(
                                RawFinding::new(
                                    rel_path,
                                    1,
                                    13,
                                    CODE_UNDECLARED_SCREEN_ACTION,
                                    "scenario",
                                    "error",
                                    format!(
                                        "(steps.{step_id}) Event `{kind}` targets control `{raw_target}`, which is not declared in `{step_entry}` (or its linked UI prompts)."
                                    ),
                                    Some(format!(
                                        "Declare `Tag#{target_id}` under `## Controls` in `{step_entry}`, or fix `event.target` in `{rel_path}`."
                                    )),
                                )
                                .with_rerun("pdd lint"),
                            );
                        }
                    }
                }
            }
        }
    }

    // =========================================================================
    // GUARD 4: Structural `mocked-port-owner-mismatch` (error)
    // =========================================================================
    if !suppressed(CODE_MOCKED_PORT_OWNER_MISMATCH) {
        let mut entry_prompts: HashSet<String> = HashSet::new();
        if let Some(ep) = &top_entry {
            entry_prompts.insert(ep.clone());
        }
        for step in steps {
            if let Some(ep) = step.get("entry_path").and_then(Value::as_str) {
                entry_prompts.insert(normalize_prompt_path(ep));
            }
        }

        // Collect all linked `.prompt.md` files in transitive `## Dependencies` closure
        let linked_prompts: Vec<String> = declared_deps
            .map(|deps| {
                deps.iter()
                    .filter(|p| p.ends_with(".prompt.md"))
                    .cloned()
                    .collect()
            })
            .unwrap_or_default();

        let mut reported_shadow_ports: HashSet<String> = HashSet::new();

        if !top_parsed.is_empty() {
            let entry_parts: HashSet<String> = entry_prompts
                .iter()
                .filter_map(|p| prompt_part_dir(p).map(String::from))
                .collect();

            // Preload operations and structured return keys for linked + entry prompts
            let mut candidate_owners: BTreeSet<String> = linked_prompts.iter().cloned().collect();
            for ep in &entry_prompts {
                candidate_owners.insert(ep.clone());
            }
            let mut owner_info: Vec<(String, BTreeSet<String>, String)> = Vec::new();
            for lp in &candidate_owners {
                if let Some(text) = read_file(lp) {
                    let ops = extract_prose_operations(&text);
                    owner_info.push((lp.clone(), ops, text));
                }
            }

            let entry_texts_joined: String = entry_prompts
                .iter()
                .filter_map(|ep| read_file(ep))
                .collect::<Vec<_>>()
                .join("\n");

            let mut reported_ports: HashSet<String> = HashSet::new();
            for (port_name, pb) in &top_parsed {
                if !pb.is_mock {
                    continue;
                }
                let Some((prefix, op)) = port_name.split_once('.') else {
                    continue;
                };
                let entry_declares_port = entry_texts_joined.contains(port_name.as_str());
                for (lp, ops, text) in &owner_info {
                    if !prompt_matches_part_prefix(lp, prefix) || !ops.contains(op) {
                        continue;
                    }
                    let same_part =
                        prompt_part_dir(lp).is_some_and(|part| entry_parts.contains(part));
                    let is_entry = entry_prompts.contains(lp);

                    // (a) Direct-entry or undeclared same-part linked owner conflict: mocking a prompt that is
                    //     directly entered in this scenario, or mocking a same-part sibling owner not declared as
                    //     an external/called port of any entry prompt, shadows its real owner!
                    if (is_entry || (same_part && !entry_declares_port))
                        && reported_ports.insert(port_name.clone())
                    {
                        reported_shadow_ports.insert(port_name.clone());
                        findings.push(
                            RawFinding::new(
                                rel_path,
                                1,
                                14,
                                CODE_MOCKED_PORT_OWNER_MISMATCH,
                                "scenario",
                                "error",
                                format!(
                                    "(simulation.{port_name}) Port `{port_name}` is mocked with `{}`, conflicting with real owner `{lp}#{op}` in the same scenario/part.",
                                    pb.action
                                ),
                                Some(format!(
                                    "Bind `{port_name}` via `port.prompt({lp}#{op})` or remove `{lp}` from direct entry / same-part dependencies."
                                )),
                            )
                            .with_rerun("pdd lint"),
                        );
                        continue;
                    }
                    // (b) Cross-part linked owner: mocking is allowed in unit tests ONLY if return keys
                    //     match all required top-level `Returns` keys declared by the linked owner!
                    if let Some(req_keys) = extract_interface_required_return_keys(text, op) {
                        for ret_obj in &pb.mock_return_objects {
                            if ret_obj
                                .get("error")
                                .is_some_and(|e| !e.is_null() && e != &Value::Bool(false))
                            {
                                continue;
                            }
                            let missing: Vec<&str> = req_keys
                                .iter()
                                .filter(|k| !ret_obj.contains_key(k.as_str()))
                                .map(String::as_str)
                                .collect();
                            if !missing.is_empty() && reported_ports.insert(port_name.clone()) {
                                findings.push(
                                    RawFinding::new(
                                        rel_path,
                                        1,
                                        14,
                                        CODE_MOCKED_PORT_OWNER_MISMATCH,
                                        "scenario",
                                        "error",
                                        format!(
                                            "(simulation.{port_name}) Mock return object is missing required top-level key(s) [{}] declared by `{lp}#{op}`.",
                                            missing.join(", ")
                                        ),
                                        Some(format!(
                                            "Align mock return keys for `{port_name}` with `{lp}#{op}` `Returns` schema."
                                        )),
                                    )
                                    .with_rerun("pdd lint"),
                                );
                            }
                        }
                    }
                }
            }
        }

        // (c) Deterministic `Takes` argument-key parity check for `fixture.lookup` `cases[].args`
        //     across top-level `simulation` and step `simulation_overrides`.
        struct FixtureArgCheck {
            scope_label: String,
            port_name: String,
            arg_objects: Vec<serde_json::Map<String, Value>>,
        }
        let mut fixture_arg_checks: Vec<FixtureArgCheck> = Vec::new();
        for (port_name, pb) in &top_parsed {
            if pb.action == "fixture.lookup" && !pb.mock_arg_objects.is_empty() {
                fixture_arg_checks.push(FixtureArgCheck {
                    scope_label: format!("simulation.{port_name}"),
                    port_name: port_name.clone(),
                    arg_objects: pb.mock_arg_objects.clone(),
                });
            }
        }
        for (idx, step) in steps.iter().enumerate() {
            let step_id = step
                .get("id")
                .and_then(Value::as_str)
                .map(String::from)
                .unwrap_or_else(|| format!("step[{idx}]"));
            for (port_name, val) in collect_step_overrides(step) {
                if let Some(pb) = parse_binding(&val) {
                    if pb.action == "fixture.lookup" && !pb.mock_arg_objects.is_empty() {
                        fixture_arg_checks.push(FixtureArgCheck {
                            scope_label: format!(
                                "steps.{step_id}.simulation_overrides.{port_name}"
                            ),
                            port_name,
                            arg_objects: pb.mock_arg_objects,
                        });
                    }
                }
            }
        }

        if !fixture_arg_checks.is_empty() {
            let mut all_prompt_paths: BTreeSet<String> = BTreeSet::new();
            for p in visible_set {
                if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
                    all_prompt_paths.insert(normalize_prompt_path(p));
                }
            }
            for p in &linked_prompts {
                if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
                    all_prompt_paths.insert(normalize_prompt_path(p));
                }
            }
            for p in &entry_prompts {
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
                if reported_shadow_ports.contains(&port_name)
                    || reported_takes_ports.contains(&port_name)
                {
                    continue;
                }
                let Some((prefix, op)) = port_name.split_once('.') else {
                    continue;
                };
                if is_builtin_port_prefix(prefix) {
                    continue;
                }

                let mut matching_owners: Vec<(String, String)> = Vec::new();
                for cand in &all_prompt_paths {
                    if !prompt_matches_takes_prefix(cand, prefix) {
                        continue;
                    }
                    let text_opt = prompt_text_cache
                        .entry(cand.clone())
                        .or_insert_with(|| read_file(cand));
                    let Some(text) = text_opt.as_deref() else {
                        continue;
                    };
                    if is_native_only_prompt(text) {
                        continue;
                    }
                    let ops = extract_prose_operations(text);
                    if ops.contains(op) || extract_interface_takes_keys(text, op).is_some() {
                        matching_owners.push((cand.clone(), text.to_string()));
                        if matching_owners.len() > 1 {
                            break;
                        }
                    }
                }

                if matching_owners.len() != 1 {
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
                                    "error",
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
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn catches_self_bound_port_prompt_as_error() {
        let doc = json!({
            "entry_path": "prompts/relay/logins.prompt.md",
            "simulation": {
                "relay.getSnapshot": "port.prompt(prompts/relay/logins.prompt.md#getSnapshot, max_calls=5)"
            },
            "steps": [
                { "id": "list", "op": "getSnapshot", "input": {} }
            ]
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/j4.json",
            &HashSet::new(),
            None,
            &mut |_| None,
            &mut findings,
        );
        assert!(findings
            .iter()
            .any(|f| f.code() == CODE_SELF_BOUND_PORT_PROMPT && f.default_severity() == "error"));
    }

    #[test]
    fn catches_unbacked_world_mutation_and_seed_while_ignoring_clock_and_empty_seed() {
        let doc = json!({
            "entry_path": "prompts/api/work.prompt.md",
            "initial_world": {
                "clock": "2026-07-01T00:00:00Z",
                "emptyArr": [],
                "state": { "items": [{ "id": "1" }] }
            },
            "simulation": {
                "clock.now": "clock.now"
            },
            "steps": [
                {
                    "id": "add",
                    "op": "create",
                    "input": {},
                    "checks": {
                        "1": [["world", "/state/items/1/id", "=", "2"]]
                    }
                }
            ]
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/work.json",
            &HashSet::new(),
            None,
            &mut |_| None,
            &mut findings,
        );
        let codes: Vec<&str> = findings.iter().map(|f| f.code()).collect();
        assert!(codes.contains(&CODE_UNBACKED_WORLD_MUTATION), "{codes:?}");
        assert!(codes.contains(&CODE_UNBACKED_WORLD_SEED), "{codes:?}");
        assert_eq!(
            findings.len(),
            2,
            "clock and emptyArr must not trigger: {findings:?}"
        );
    }

    #[test]
    fn catches_undeclared_html_selector_and_screen_action() {
        let prompt = "# Screen\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | `{}` | `{html}` |\n| `handle_event` | `{event}` | `{html}` |\n\n## Controls\n- `button#save`\nDisplay-only: `span#status`\n";
        let doc = json!({
            "entry_path": "prompts/ui/home.prompt.md",
            "steps": [
                {
                    "id": "open",
                    "op": "render",
                    "input": {},
                    "checks": { "1": [["html_text", "span#missing", "=", "ok"]] }
                },
                {
                    "id": "act",
                    "op": "handle_event",
                    "input": { "event": { "kind": "button", "target": "nope" } }
                }
            ]
        });
        let mut findings = Vec::new();
        let vis: HashSet<String> = ["prompts/ui/home.prompt.md".to_string()].into();
        collect_scenario_parity_findings(
            &doc,
            "tests/home.json",
            &vis,
            None,
            &mut |p| (p == "prompts/ui/home.prompt.md").then(|| prompt.to_string()),
            &mut findings,
        );
        let codes: Vec<&str> = findings.iter().map(|f| f.code()).collect();
        assert!(codes.contains(&CODE_UNDECLARED_HTML_SELECTOR), "{codes:?}");
        assert!(codes.contains(&CODE_UNDECLARED_SCREEN_ACTION), "{codes:?}");
    }

    #[test]
    fn lint_suppress_cleanly_silences_rule() {
        let doc = json!({
            "lint_suppress": ["self-bound-port-prompt"],
            "entry_path": "prompts/relay/logins.prompt.md",
            "simulation": {
                "relay.getSnapshot": "port.prompt(prompts/relay/logins.prompt.md#getSnapshot)"
            },
            "steps": [
                { "id": "list", "op": "getSnapshot", "input": {} }
            ]
        });
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/j4.json",
            &HashSet::new(),
            None,
            &mut |_| None,
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn catches_unknown_takes_arg_keys_and_deduplicates_per_port() {
        let invoices = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, mode?: \"soft\" \\| \"hard\", reason?: text }` | `{ closed: bool }` |\n";
        let draw = "# Draw\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `draw_paths_in` | `{ cwd, paths: text[], check: bool, theme, out_dir? }` | `{ ok: bool }` |\n";
        let doc = json!({
            "entry_path": "prompts/web/checkout.prompt.md",
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "cases": [
                        { "args": { "invoiceId": "inv-1" }, "result": { "closed": true } },
                        { "args": { "wrong_field": "inv-2" }, "result": { "closed": false } }
                    ]
                },
                "prompt-draw.draw_paths_in": {
                    "action": "fixture.lookup",
                    "cases": [
                        { "args": { "cwd": "/repo", "paths": ["a.prompt.md"], "colour": "auto" }, "result": { "ok": true } }
                    ]
                }
            },
            "steps": []
        });
        let vis: HashSet<String> = [
            "prompts/billing/invoices.prompt.md".to_string(),
            "prompts/cli/prompt-draw.prompt.md".to_string(),
            "prompts/web/checkout.prompt.md".to_string(),
        ]
        .into();
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/checkout.json",
            &vis,
            None,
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
    fn catches_step_override_takes_arg_key_mismatch() {
        let invoices = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, reason?: text }` | `{ closed: bool }` |\n";
        let doc = json!({
            "entry_path": "prompts/web/checkout.prompt.md",
            "simulation": {},
            "steps": [
                {
                    "id": "fault-step",
                    "op": "checkout",
                    "simulation_overrides": [
                        {
                            "operation": "billing.closeInvoice",
                            "binding": {
                                "action": "fixture.lookup",
                                "cases": [
                                    { "args": { "invoice_id": "inv-9", "stale_flag": true }, "result": { "closed": false } }
                                ]
                            }
                        }
                    ]
                }
            ]
        });
        let vis: HashSet<String> = ["prompts/billing/invoices.prompt.md".to_string()].into();
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/checkout.json",
            &vis,
            None,
            &mut |p| (p == "prompts/billing/invoices.prompt.md").then(|| invoices.to_string()),
            &mut findings,
        );
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].code(), CODE_MOCKED_PORT_OWNER_MISMATCH);
        assert!(
            findings[0].detail().contains("stale_flag"),
            "{:?}",
            findings[0]
        );
    }

    #[test]
    fn allows_valid_subset_optional_empty_and_nested_takes_args() {
        let invoices = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, mode?: \"soft\" \\| \"hard\", meta?: object }` | `{ closed: bool }` |\n";
        let doc = json!({
            "entry_path": "prompts/web/checkout.prompt.md",
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "cases": [
                        { "args": { "invoice_id": "inv-1" }, "result": { "closed": true } },
                        { "args": { "invoice_id": "inv-2", "mode": "hard", "meta": { "nested_extra": 42 } }, "result": { "closed": true } },
                        { "args": {}, "result": { "closed": false } }
                    ]
                }
            },
            "steps": []
        });
        let vis: HashSet<String> = ["prompts/billing/invoices.prompt.md".to_string()].into();
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/checkout.json",
            &vis,
            None,
            &mut |p| (p == "prompts/billing/invoices.prompt.md").then(|| invoices.to_string()),
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn skips_ambiguous_native_builtin_untyped_and_suppressed_takes_owners() {
        let email = "# Email\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ account_id: text }` | `{ ok: bool }` |\n";
        let lead = "# Lead\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ project_id: text }` | `{ ok: bool }` |\n";
        let native = "---\nkind: native-only\nreason: host\n---\n# Gateway\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `charge` | `{ amount_cents: int }` | `{ ok: bool }` |\n";
        let untyped = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `sync` | Prose description | `{ ok: bool }` |\n| `open_call` | `{ invoice_id: text, ... }` | `{ ok: bool }` |\n| `closeInvoice` | `{ invoice_id: text }` | `{ closed: bool }` |\n";
        let doc = json!({
            "entry_path": "prompts/web/checkout.prompt.md",
            "simulation": {
                "agents.run": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "anything": 1 }, "result": { "ok": true } }]
                },
                "billing.charge": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "wrong_key": 100 }, "result": { "ok": true } }]
                },
                "billing.sync": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "any_key": true }, "result": { "ok": true } }]
                },
                "billing.open_call": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "extra_key": true }, "result": { "ok": true } }]
                },
                "clock.now": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "tz": "UTC" }, "result": { "now": "2026-01-01T00:00:00Z" } }]
                }
            },
            "steps": []
        });
        let vis: HashSet<String> = [
            "prompts/agents/email.prompt.md".to_string(),
            "prompts/agents/lead.prompt.md".to_string(),
            "prompts/billing/native-gateway.prompt.md".to_string(),
            "prompts/billing/invoices.prompt.md".to_string(),
        ]
        .into();
        let mut findings = Vec::new();
        collect_scenario_parity_findings(
            &doc,
            "tests/checkout.json",
            &vis,
            None,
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

        let suppressed_doc = json!({
            "lint_suppress": ["mocked-port-owner-mismatch"],
            "entry_path": "prompts/web/checkout.prompt.md",
            "simulation": {
                "billing.closeInvoice": {
                    "action": "fixture.lookup",
                    "cases": [{ "args": { "invoiceId": "inv-1" }, "result": { "closed": true } }]
                }
            },
            "steps": []
        });
        let mut sup_findings = Vec::new();
        collect_scenario_parity_findings(
            &suppressed_doc,
            "tests/checkout.json",
            &vis,
            None,
            &mut |p| (p == "prompts/billing/invoices.prompt.md").then(|| untyped.to_string()),
            &mut sup_findings,
        );
        assert!(sup_findings.is_empty(), "{sup_findings:?}");
    }
}

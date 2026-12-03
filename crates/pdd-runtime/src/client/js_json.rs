//! Insertion-order-preserving JSON helper matching Node/V8 `JSON.stringify`
//! key ordering and number serialization (`15.0` -> `15`, `-0.0` -> `0`) for
//! deterministic compiled scenario bytes (`source_sha256`) and binding-plan
//! candidate declaration order without altering `Cargo.lock`.

use serde_json::{Map, Value};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone)]
pub enum OrderedJson {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<OrderedJson>),
    Object(Vec<(String, OrderedJson)>),
}

impl OrderedJson {
    pub fn as_object(&self) -> Option<&[(String, OrderedJson)]> {
        match self {
            Self::Object(entries) => Some(entries),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[OrderedJson]> {
        match self {
            Self::Array(items) => Some(items),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&OrderedJson> {
        self.as_object()?
            .iter()
            .rev()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    pub fn object_keys(&self) -> Vec<String> {
        let Some(entries) = self.as_object() else {
            return Vec::new();
        };
        let mut seen = HashSet::new();
        let mut out = Vec::with_capacity(entries.len());
        for (k, _) in entries {
            if seen.insert(k.as_str()) {
                out.push(k.clone());
            }
        }
        out
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Option<OrderedJson> {
        self.skip_ws();
        match self.peek()? {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(OrderedJson::Str),
            b't' => self.consume(b"true").then_some(OrderedJson::Bool(true)),
            b'f' => self.consume(b"false").then_some(OrderedJson::Bool(false)),
            b'n' => self.consume(b"null").then_some(OrderedJson::Null),
            b'-' | b'0'..=b'9' => self.parse_number().map(OrderedJson::Number),
            _ => None,
        }
    }

    fn consume(&mut self, lit: &[u8]) -> bool {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            true
        } else {
            false
        }
    }

    fn parse_string(&mut self) -> Option<String> {
        let start = self.pos;
        if self.peek()? != b'"' {
            return None;
        }
        self.pos += 1;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return None;
                }
                self.pos += 1;
            } else if b == b'"' {
                let slice = std::str::from_utf8(&self.bytes[start..self.pos]).ok()?;
                return serde_json::from_str::<String>(slice).ok();
            }
        }
        None
    }

    fn parse_number(&mut self) -> Option<String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos]).ok()?;
        if raw.is_empty() {
            return None;
        }
        Some(raw.to_string())
    }

    fn parse_array(&mut self) -> Option<OrderedJson> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Some(OrderedJson::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek()? {
                b',' => self.pos += 1,
                b']' => {
                    self.pos += 1;
                    return Some(OrderedJson::Array(items));
                }
                _ => return None,
            }
        }
    }

    fn parse_object(&mut self) -> Option<OrderedJson> {
        self.pos += 1;
        let mut entries = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Some(OrderedJson::Object(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek()? != b':' {
                return None;
            }
            self.pos += 1;
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek()? {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    return Some(OrderedJson::Object(entries));
                }
                _ => return None,
            }
        }
    }
}

/// Parse JSON text while preserving object key declaration order.
pub fn parse_ordered_json(input: &str) -> Option<OrderedJson> {
    let mut parser = JsonParser::new(input);
    let val = parser.parse_value()?;
    parser.skip_ws();
    (parser.pos == parser.bytes.len()).then_some(val)
}

/// Format a `serde_json::Number` using JavaScript `JSON.stringify` semantics:
/// exact integers remain exact, `-0.0` becomes `"0"`, and finite whole floats
/// (`15.0`, `1.0`) serialize without trailing `.0` (`"15"`, `"1"`).
pub fn format_js_number(n: &serde_json::Number) -> String {
    if let Some(i) = n.as_i64() {
        return i.to_string();
    }
    if let Some(u) = n.as_u64() {
        return u.to_string();
    }
    if let Some(f) = n.as_f64() {
        if !f.is_finite() {
            return "null".to_string();
        }
        if f == 0.0 {
            return "0".to_string();
        }
        if f.fract() == 0.0 && f.abs() < 1e21 {
            // Within 1e21, JS `Number.prototype.toString()` prints whole numbers
            // without decimal point or exponent.
            if f.abs() < (i128::MAX as f64) {
                return (f as i128).to_string();
            }
        }
        return serde_json::to_string(&f).unwrap_or_else(|_| n.to_string());
    }
    n.to_string()
}

/// Build lookup table mapping sorted key sets -> original declaration key order
/// for every object appearing in `raw`.
fn collect_key_order_hints(node: &OrderedJson, hints: &mut HashMap<Vec<String>, Vec<String>>) {
    match node {
        OrderedJson::Object(entries) => {
            let ordered = node.object_keys();
            let mut sig = ordered.clone();
            sig.sort();
            hints.entry(sig).or_insert(ordered);
            for (_, v) in entries {
                collect_key_order_hints(v, hints);
            }
        }
        OrderedJson::Array(items) => {
            for item in items {
                collect_key_order_hints(item, hints);
            }
        }
        _ => {}
    }
}

#[derive(Clone, Copy)]
enum ScenarioCtx {
    Root,
    Criterion,
    Step,
    Check,
    CheckHtml,
    CheckHtmlSelector,
    User,
}

fn push_key<'a>(
    obj: &'a Map<String, Value>,
    seen: &mut HashSet<&'a str>,
    out: &mut Vec<String>,
    k: &str,
) {
    if let Some((key, _)) = obj.get_key_value(k) {
        if seen.insert(key.as_str()) {
            out.push(key.clone());
        }
    }
}

fn ordered_keys_for_object(
    obj: &Map<String, Value>,
    ctx: ScenarioCtx,
    raw: Option<&OrderedJson>,
    hints: &HashMap<Vec<String>, Vec<String>>,
) -> Vec<String> {
    let mut out = Vec::with_capacity(obj.len());
    let mut seen: HashSet<&str> = HashSet::new();

    match ctx {
        ScenarioCtx::Root => {
            for k in ["schema_version", "story_path", "criteria", "initial_world"] {
                push_key(obj, &mut seen, &mut out, k);
            }
            if let Some(raw_obj) = raw {
                for k in raw_obj.object_keys() {
                    if k != "steps" {
                        push_key(obj, &mut seen, &mut out, &k);
                    }
                }
            }
            for k in obj.keys() {
                if k != "steps" && seen.insert(k.as_str()) {
                    out.push(k.clone());
                }
            }
            push_key(obj, &mut seen, &mut out, "steps");
            return out;
        }
        ScenarioCtx::Criterion => {
            for k in ["id", "text"] {
                push_key(obj, &mut seen, &mut out, k);
            }
        }
        ScenarioCtx::Step => {
            for k in [
                "step_id",
                "entry_path",
                "operation",
                "input",
                "expected_error",
                "simulation_overrides",
                "model",
                "checks",
            ] {
                push_key(obj, &mut seen, &mut out, k);
            }
        }
        ScenarioCtx::Check => {
            if let Some(raw_obj) = raw.filter(|r| r.as_object().is_some()) {
                for k in raw_obj.object_keys() {
                    push_key(obj, &mut seen, &mut out, &k);
                }
                for k in ["criterion_id", "op", "measure"] {
                    push_key(obj, &mut seen, &mut out, k);
                }
            } else {
                for k in [
                    "criterion_id",
                    "target",
                    "path",
                    "op",
                    "measure",
                    "value",
                    "html",
                ] {
                    push_key(obj, &mut seen, &mut out, k);
                }
            }
        }
        ScenarioCtx::CheckHtml => {
            for k in ["selector", "kind", "attribute"] {
                push_key(obj, &mut seen, &mut out, k);
            }
        }
        ScenarioCtx::CheckHtmlSelector => {
            for k in ["tag", "attributes"] {
                push_key(obj, &mut seen, &mut out, k);
            }
        }
        ScenarioCtx::User => {}
    }

    if let Some(raw_obj) = raw {
        for k in raw_obj.object_keys() {
            push_key(obj, &mut seen, &mut out, &k);
        }
    }

    if out.len() < obj.len() {
        let mut sig: Vec<String> = obj.keys().cloned().collect();
        sig.sort();
        if let Some(hint_order) = hints.get(&sig) {
            for k in hint_order {
                push_key(obj, &mut seen, &mut out, k);
            }
        }
    }

    for k in obj.keys() {
        if seen.insert(k.as_str()) {
            out.push(k.clone());
        }
    }
    out
}

fn write_indent(buf: &mut String, depth: usize) {
    for _ in 0..depth {
        buf.push_str("  ");
    }
}

fn write_value_compact(
    buf: &mut String,
    val: &Value,
    raw: Option<&OrderedJson>,
    hints: &HashMap<Vec<String>, Vec<String>>,
) {
    match val {
        Value::Null => buf.push_str("null"),
        Value::Bool(b) => buf.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => buf.push_str(&format_js_number(n)),
        Value::String(s) => {
            buf.push_str(&serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_string()));
        }
        Value::Array(items) => {
            let raw_items = raw.and_then(OrderedJson::as_array);
            buf.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    buf.push(',');
                }
                write_value_compact(buf, item, raw_items.and_then(|a| a.get(i)), hints);
            }
            buf.push(']');
        }
        Value::Object(obj) => {
            let keys = ordered_keys_for_object(obj, ScenarioCtx::User, raw, hints);
            buf.push('{');
            for (i, key) in keys.iter().enumerate() {
                if i > 0 {
                    buf.push(',');
                }
                buf.push_str(&serde_json::to_string(key).unwrap_or_else(|_| "\"\"".to_string()));
                buf.push(':');
                write_value_compact(buf, &obj[key], raw.and_then(|r| r.get(key)), hints);
            }
            buf.push('}');
        }
    }
}

fn write_value_pretty(
    buf: &mut String,
    val: &Value,
    depth: usize,
    ctx: ScenarioCtx,
    raw: Option<&OrderedJson>,
    hints: &HashMap<Vec<String>, Vec<String>>,
) {
    match val {
        Value::Null => buf.push_str("null"),
        Value::Bool(b) => buf.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => buf.push_str(&format_js_number(n)),
        Value::String(s) => {
            if let Some(json_inner) = raw
                .and_then(OrderedJson::as_object)
                .filter(|e| e.len() == 1 && e[0].0 == "$json")
                .map(|e| &e[0].1)
            {
                if let Ok(parsed_inner) = serde_json::from_str::<Value>(s) {
                    let mut compact = String::new();
                    write_value_compact(&mut compact, &parsed_inner, Some(json_inner), hints);
                    buf.push_str(
                        &serde_json::to_string(&compact).unwrap_or_else(|_| "\"\"".to_string()),
                    );
                    return;
                }
            }
            buf.push_str(&serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_string()));
        }
        Value::Array(items) => {
            if items.is_empty() {
                buf.push_str("[]");
                return;
            }
            let raw_items = raw.and_then(OrderedJson::as_array);
            buf.push_str("[\n");
            for (i, item) in items.iter().enumerate() {
                write_indent(buf, depth + 1);
                let item_raw = raw_items.and_then(|arr| arr.get(i));
                write_value_pretty(buf, item, depth + 1, ctx, item_raw, hints);
                if i + 1 < items.len() {
                    buf.push(',');
                }
                buf.push('\n');
            }
            write_indent(buf, depth);
            buf.push(']');
        }
        Value::Object(obj) => {
            if obj.is_empty() {
                buf.push_str("{}");
                return;
            }
            let keys = ordered_keys_for_object(obj, ctx, raw, hints);
            buf.push_str("{\n");
            for (i, key) in keys.iter().enumerate() {
                let child = &obj[key];
                write_indent(buf, depth + 1);
                buf.push_str(&serde_json::to_string(key).unwrap_or_else(|_| "\"\"".to_string()));
                buf.push_str(": ");
                let (child_ctx, child_raw) = match (ctx, key.as_str()) {
                    (ScenarioCtx::Root, "criteria") => {
                        (ScenarioCtx::Criterion, raw.and_then(|r| r.get("criteria")))
                    }
                    (ScenarioCtx::Root, "steps") => {
                        (ScenarioCtx::Step, raw.and_then(|r| r.get("steps")))
                    }
                    (ScenarioCtx::Step, "checks") => {
                        (ScenarioCtx::Check, raw.and_then(|r| r.get("checks")))
                    }
                    (ScenarioCtx::Check, "value") => {
                        let vraw = raw.and_then(|r| {
                            r.get("value")
                                .or_else(|| r.as_array().and_then(|arr| arr.first()))
                        });
                        (ScenarioCtx::User, vraw)
                    }
                    (ScenarioCtx::Check, "html") => {
                        let sraw = raw.and_then(|r| r.as_array().and_then(|arr| arr.get(1)));
                        (ScenarioCtx::CheckHtml, sraw)
                    }
                    (ScenarioCtx::CheckHtml, "selector") => (ScenarioCtx::CheckHtmlSelector, raw),
                    (ScenarioCtx::CheckHtmlSelector, "attributes") => (ScenarioCtx::User, raw),
                    _ => (ScenarioCtx::User, raw.and_then(|r| r.get(key))),
                };
                write_value_pretty(buf, child, depth + 1, child_ctx, child_raw, hints);
                if i + 1 < keys.len() {
                    buf.push(',');
                }
                buf.push('\n');
            }
            write_indent(buf, depth);
            buf.push('}');
        }
    }
}

fn merge_ordered_patch(base: OrderedJson, patch: OrderedJson) -> OrderedJson {
    let OrderedJson::Object(p_entries) = patch else {
        return patch;
    };
    let mut out = match base {
        OrderedJson::Object(b_entries) => b_entries,
        _ => Vec::new(),
    };
    for (k, pv) in p_entries {
        if matches!(pv, OrderedJson::Null) {
            out.retain(|(ek, _)| ek != &k);
        } else if let Some((_, existing)) = out.iter_mut().find(|(ek, _)| ek == &k) {
            let prev = std::mem::replace(existing, OrderedJson::Null);
            *existing = merge_ordered_patch(prev, pv);
        } else {
            let val = if matches!(pv, OrderedJson::Object(_)) {
                merge_ordered_patch(OrderedJson::Object(Vec::new()), pv)
            } else {
                pv
            };
            out.push((k, val));
        }
    }
    OrderedJson::Object(out)
}

fn unescape_json_ptr_seg(seg: &str) -> String {
    seg.replace("~1", "/").replace("~0", "~")
}

fn set_ordered_pointer(target: &mut OrderedJson, segs: &[String], val: OrderedJson) {
    let Some((first, rest)) = segs.split_first() else {
        *target = val;
        return;
    };
    match target {
        OrderedJson::Object(entries) => {
            if let Some((_, existing)) = entries.iter_mut().find(|(k, _)| k == first) {
                set_ordered_pointer(existing, rest, val);
            } else if rest.is_empty() {
                entries.push((first.clone(), val));
            } else {
                let mut child = OrderedJson::Object(Vec::new());
                set_ordered_pointer(&mut child, rest, val);
                entries.push((first.clone(), child));
            }
        }
        OrderedJson::Array(items) => {
            if let Ok(idx) = first.parse::<usize>() {
                if let Some(existing) = items.get_mut(idx) {
                    set_ordered_pointer(existing, rest, val);
                }
            }
        }
        _ => {}
    }
}

fn apply_ordered_set(mut base: OrderedJson, set_node: &OrderedJson) -> OrderedJson {
    if let Some(entries) = set_node.as_object() {
        for (ptr, val) in entries {
            if let Some(stripped) = ptr.strip_prefix('/') {
                let segs: Vec<String> = stripped.split('/').map(unescape_json_ptr_seg).collect();
                set_ordered_pointer(&mut base, &segs, val.clone());
            }
        }
    }
    base
}

fn resolve_ordered_ref(
    name: &str,
    seeds: &HashMap<String, OrderedJson>,
    step_inputs: &HashMap<String, OrderedJson>,
    stack: &mut HashSet<String>,
) -> Option<OrderedJson> {
    if !stack.insert(name.to_string()) {
        return None;
    }
    let resolved = if let Some(s) = seeds.get(name) {
        Some(expand_ordered_value(s, seeds, step_inputs, stack))
    } else {
        step_inputs.get(name).cloned()
    };
    stack.remove(name);
    resolved
}

fn expand_ordered_value(
    node: &OrderedJson,
    seeds: &HashMap<String, OrderedJson>,
    step_inputs: &HashMap<String, OrderedJson>,
    stack: &mut HashSet<String>,
) -> OrderedJson {
    match node {
        OrderedJson::Array(items) => OrderedJson::Array(
            items
                .iter()
                .map(|i| expand_ordered_value(i, seeds, step_inputs, stack))
                .collect(),
        ),
        OrderedJson::Object(entries) => {
            if entries.len() == 1 && entries[0].0 == "$step" {
                let inner = vec![
                    ("step_id".to_string(), OrderedJson::Bool(true)),
                    ("path".to_string(), OrderedJson::Bool(true)),
                ];
                return OrderedJson::Object(vec![(
                    "$step_result".to_string(),
                    OrderedJson::Object(inner),
                )]);
            }
            if entries.len() == 1 && entries[0].0 == "$json" {
                let inner = expand_ordered_value(&entries[0].1, seeds, step_inputs, stack);
                return OrderedJson::Object(vec![("$json".to_string(), inner)]);
            }
            let ref_name = node
                .get("$use")
                .or_else(|| node.get("$from"))
                .or_else(|| {
                    node.get("$seed")
                        .filter(|v| matches!(v, OrderedJson::Str(s) if seeds.contains_key(s)))
                })
                .and_then(|v| match v {
                    OrderedJson::Str(s) => Some(s.as_str()),
                    _ => None,
                });
            if let Some(name) = ref_name {
                if let Some(mut base) = resolve_ordered_ref(name, seeds, step_inputs, stack) {
                    if let Some(patch) = node.get("patch") {
                        let exp_p = expand_ordered_value(patch, seeds, step_inputs, stack);
                        base = merge_ordered_patch(base, exp_p);
                    }
                    if let Some(set_n) = node.get("set") {
                        let exp_s = expand_ordered_value(set_n, seeds, step_inputs, stack);
                        base = apply_ordered_set(base, &exp_s);
                    }
                    return base;
                }
            }
            OrderedJson::Object(
                entries
                    .iter()
                    .map(|(k, v)| {
                        (
                            k.clone(),
                            expand_ordered_value(v, seeds, step_inputs, stack),
                        )
                    })
                    .collect(),
            )
        }
        _ => node.clone(),
    }
}

fn selector_attr_order_ast(spec: &OrderedJson) -> OrderedJson {
    if spec.as_object().is_some() {
        return spec.get("attributes").cloned().unwrap_or(OrderedJson::Null);
    }
    let OrderedJson::Str(raw) = spec else {
        return OrderedJson::Null;
    };
    let mut rest = raw.trim();
    // Skip tag prefix
    let tag_end = rest
        .find(|c: char| !c.is_ascii_alphanumeric() && c != '-')
        .unwrap_or(rest.len());
    rest = &rest[tag_end..];
    let mut attrs: Vec<(String, OrderedJson)> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix('#') {
            if seen.insert("id".to_string()) {
                attrs.push(("id".to_string(), OrderedJson::Bool(true)));
            }
            let len = after
                .find(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '_' | ':' | '-'))
                .unwrap_or(after.len());
            rest = &after[len..];
        } else if let Some(after) = rest.strip_prefix('.') {
            if seen.insert("class".to_string()) {
                attrs.push(("class".to_string(), OrderedJson::Bool(true)));
            }
            let len = after
                .find(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '_' | ':' | '-'))
                .unwrap_or(after.len());
            rest = &after[len..];
        } else if let Some(after) = rest.strip_prefix('[') {
            if let Some(close) = after.find(']') {
                let inner = &after[..close];
                if let Some((name, _)) = inner.split_once('=') {
                    let k = name.trim().to_string();
                    if !k.is_empty() && seen.insert(k.clone()) {
                        attrs.push((k, OrderedJson::Bool(true)));
                    }
                }
                rest = &after[close + 1..];
            } else {
                break;
            }
        } else {
            break;
        }
    }
    OrderedJson::Object(attrs)
}

fn flatten_raw_check_item(item: &OrderedJson, out: &mut Vec<OrderedJson>) {
    if let Some(arr) = item.as_array() {
        // Tuple check — may expand to >1 compiled check (`contains_all`/`includes_all` or `html labels_include`).
        let is_labeled = arr.len() >= 4
            && !matches!(
                arr.first(),
                Some(OrderedJson::Str(s))
                    if matches!(
                        s.as_str(),
                        "result" | "world" | "calls" | "error" | "html" | "html_exists" | "html_text" | "html_attr"
                    )
            );
        let body = if is_labeled { &arr[1..] } else { arr };
        let count = match body {
            [OrderedJson::Str(head), _, OrderedJson::Str(op), OrderedJson::Array(labels), ..]
                if head == "html" && op == "labels_include" =>
            {
                1 + labels.len()
            }
            [OrderedJson::Str(head), _, OrderedJson::Str(op), OrderedJson::Array(items)]
                if (head == "result" || head == "world")
                    && (op == "contains_all" || op == "includes_all") =>
            {
                items.len()
            }
            _ => 1,
        };
        for idx in 0..count {
            let val_hint = match body {
                [OrderedJson::Str(head), _, val] if head == "error" => {
                    OrderedJson::Array(vec![val.clone()])
                }
                [OrderedJson::Str(head), sel, ..]
                    if matches!(head.as_str(), "html_exists" | "html_text" | "html_attr") =>
                {
                    let val = match head.as_str() {
                        "html_exists" => body.get(2).cloned().unwrap_or(OrderedJson::Null),
                        "html_text" => body.get(3).cloned().unwrap_or(OrderedJson::Null),
                        "html_attr" => body.get(4).cloned().unwrap_or(OrderedJson::Null),
                        _ => OrderedJson::Null,
                    };
                    OrderedJson::Array(vec![val, selector_attr_order_ast(sel)])
                }
                [OrderedJson::Str(head), sel, ..] if head == "html" && idx == 0 => {
                    OrderedJson::Array(vec![OrderedJson::Null, selector_attr_order_ast(sel)])
                }
                [_, _, _, val, ..] => OrderedJson::Array(vec![val.clone()]),
                _ => OrderedJson::Null,
            };
            out.push(val_hint);
        }
    } else if item.as_object().is_some() {
        out.push(item.clone());
    }
}

fn flatten_raw_checks(raw_checks: &OrderedJson) -> OrderedJson {
    let mut flat = Vec::new();
    if let Some(groups) = raw_checks.as_object() {
        for (_, group) in groups {
            if let Some(arr) = group.as_array() {
                if matches!(arr.first(), Some(OrderedJson::Str(_))) {
                    flatten_raw_check_item(group, &mut flat);
                } else {
                    for item in arr {
                        flatten_raw_check_item(item, &mut flat);
                    }
                }
            }
        }
    } else if let Some(arr) = raw_checks.as_array() {
        for item in arr {
            flatten_raw_check_item(item, &mut flat);
        }
    }
    OrderedJson::Array(flat)
}

/// Pre-expand a raw Short JSON `OrderedJson` AST so that `initial_world`,
/// `simulation`, `check_exemptions`, and each `steps[i].input` / `simulation_overrides`
/// preserve exact JS object key declaration order across `seeds`, `from`, `patch`, `set`,
/// `$use`, `$from`, `$seed`, and `$step`.
fn expand_raw_scenario_ast(raw: &OrderedJson) -> OrderedJson {
    let Some(root_entries) = raw.as_object() else {
        return raw.clone();
    };
    let mut seeds: HashMap<String, OrderedJson> = HashMap::new();
    if let Some(seed_entries) = raw.get("seeds").and_then(OrderedJson::as_object) {
        for (k, v) in seed_entries {
            seeds.insert(k.clone(), v.clone());
        }
    }
    let mut step_inputs: HashMap<String, OrderedJson> = HashMap::new();
    let mut stack = HashSet::new();

    let mut out_entries = Vec::with_capacity(root_entries.len());
    for (k, v) in root_entries {
        if k == "steps" {
            if let Some(steps) = v.as_array() {
                let mut new_steps = Vec::with_capacity(steps.len());
                for (idx, step) in steps.iter().enumerate() {
                    let step_id = step
                        .get("step_id")
                        .or_else(|| step.get("id"))
                        .and_then(|x| match x {
                            OrderedJson::Str(s) => Some(s.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| format!("step-{}", idx + 1));
                    let mut input_val = if let Some(OrderedJson::Str(from_ref)) = step.get("from") {
                        resolve_ordered_ref(from_ref, &seeds, &step_inputs, &mut stack)
                            .unwrap_or_else(|| OrderedJson::Object(Vec::new()))
                    } else if let Some(inp) = step.get("input") {
                        expand_ordered_value(inp, &seeds, &step_inputs, &mut stack)
                    } else {
                        OrderedJson::Object(Vec::new())
                    };
                    if let Some(patch) = step.get("patch") {
                        let exp_p = expand_ordered_value(patch, &seeds, &step_inputs, &mut stack);
                        input_val = merge_ordered_patch(input_val, exp_p);
                    }
                    if let Some(set_n) = step.get("set") {
                        let exp_s = expand_ordered_value(set_n, &seeds, &step_inputs, &mut stack);
                        input_val = apply_ordered_set(input_val, &exp_s);
                    }
                    step_inputs.insert(step_id, input_val.clone());

                    let mut step_obj = Vec::new();
                    step_obj.push(("input".to_string(), input_val));
                    if let Some(ov) = step.get("simulation_overrides") {
                        step_obj.push((
                            "simulation_overrides".to_string(),
                            expand_ordered_value(ov, &seeds, &step_inputs, &mut stack),
                        ));
                    }
                    if let Some(chks) = step.get("checks") {
                        let exp_c = expand_ordered_value(chks, &seeds, &step_inputs, &mut stack);
                        step_obj.push(("checks".to_string(), flatten_raw_checks(&exp_c)));
                    }
                    new_steps.push(OrderedJson::Object(step_obj));
                }
                out_entries.push((k.clone(), OrderedJson::Array(new_steps)));
                continue;
            }
        }
        let expanded = expand_ordered_value(v, &seeds, &step_inputs, &mut stack);
        out_entries.push((k.clone(), expanded));
    }
    OrderedJson::Object(out_entries)
}

/// Serialize a compiled v1 scenario JSON document to match Node `pdd@0.1.54`'s
/// `stringifyExactScenarioJson(compiled.doc, 2) + "\n"`, preserving original
/// declaration key order from `raw_text` and JavaScript number formatting.
pub fn stringify_compiled_scenario_js(raw_text: &str, compiled_doc: &Value) -> String {
    let orig_ast = parse_ordered_json(raw_text);
    let mut hints = HashMap::new();
    if let Some(ref ast) = orig_ast {
        collect_key_order_hints(ast, &mut hints);
    }
    let raw_ast = orig_ast.map(|ast| expand_raw_scenario_ast(&ast));
    if let Some(ref ast) = raw_ast {
        collect_key_order_hints(ast, &mut hints);
    }
    let mut buf = String::with_capacity(raw_text.len().saturating_mul(2));
    write_value_pretty(
        &mut buf,
        compiled_doc,
        0,
        ScenarioCtx::Root,
        raw_ast.as_ref(),
        &hints,
    );
    buf.push('\n');
    buf
}

/// Format any `serde_json::Value` with JS number formatting (`15.0` -> `15`) and
/// original object key order hints extracted from `raw_text` (used after inline
/// `$contract`/`$seed`/`$simulation` expansion).
pub fn stringify_value_js_pretty(raw_text: &str, doc: &Value) -> String {
    let raw_ast = parse_ordered_json(raw_text);
    let mut hints = HashMap::new();
    if let Some(ref ast) = raw_ast {
        collect_key_order_hints(ast, &mut hints);
    }
    let mut buf = String::with_capacity(raw_text.len().saturating_mul(2));
    write_value_pretty(
        &mut buf,
        doc,
        0,
        ScenarioCtx::User,
        raw_ast.as_ref(),
        &hints,
    );
    buf.push('\n');
    buf
}

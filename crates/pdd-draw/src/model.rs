// Prompt: prompts/cli/prompt-draw.prompt.md

//! Prompt + `contracts/world.md` -> V5.2 diagram model, matching `render_prompt_svg_v52.py` §2.

use crate::markdown::{
    bullets, cell_codes, extract_authoritative_details, extract_op_subtitles, find_code_spans,
    find_links, find_main_signature, parse_front, parse_object_cell, plain, sort_codes,
    split_sections, strip_fences, strip_nullable_suffix, tables, uniq, NestedObjectKind,
    ParsedObjectField, CALLS_COLS, EMPTY_CELLS, ERROR_COLS, EXIT_COLS, RETURNS_COLS, SUMMARY_COLS,
    TAG_COLS, TAKES_COLS,
};
use regex::Regex;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

pub type ContractKey = (String, String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypePill {
    pub label: String,
    pub tone: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TableField {
    pub name: String,
    pub optional: bool,
    pub type_pill: Option<TypePill>,
    pub children: Vec<TableField>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructuredTable {
    pub source: Option<String>,
    pub union_suffix: Option<String>,
    pub fields: Vec<TableField>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CellKind {
    Contract,
    Text,
    Table(StructuredTable),
    None,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubtitleSource {
    Table(String),
    Heading(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CellValue {
    pub text: String,
    pub kind: CellKind,
    pub keys: Vec<ContractKey>,
}

#[derive(Debug, Clone)]
pub struct Entry {
    pub name: String,
    pub code: bool,
    pub subtitle: Option<SubtitleSource>,
    pub tags: Vec<String>,
    pub takes: CellValue,
    pub returns: CellValue,
    pub calls: Vec<String>,
    pub call_labels: Vec<String>,
    pub errors: Vec<String>,
    pub exits: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct FlowGroup {
    pub text: String,
    pub kind: CellKind,
    pub keys: Vec<ContractKey>,
    pub rows: Vec<usize>,
    // layout fields populated during layout
    pub lines: Vec<String>,
    pub w: f64,
    pub h: f64,
    pub want: f64,
    pub y: f64,
}

#[derive(Debug, Clone)]
pub struct PillItem {
    pub name: String,
    pub tag: String,
    pub tone: String,
    pub contract: String,
    pub keys: Vec<ContractKey>,
}

#[derive(Debug, Clone)]
pub struct PromptModel {
    pub path: PathBuf,
    pub name: String,
    pub part: String,
    pub id: String,
    pub title: String,
    pub front: HashMap<String, String>,
    pub entries: Vec<Entry>,
    pub entry_word: String,
    pub table_sec: String,
    pub has_tags: bool,
    pub notes: Vec<String>,
    pub errors: Vec<String>,
    pub exits: Vec<String>,
    pub contracts: Vec<PillItem>,
    pub all_contracts: usize,
    pub loose_contracts: usize,
    pub drawn_keys: HashSet<ContractKey>,
    pub prompts: Vec<PillItem>,
    pub all_prompts: usize,
    pub inline: Vec<String>,
    pub state: Vec<PillItem>,
    pub port_groups: Vec<(String, Vec<PillItem>)>,
    pub ports: Vec<PillItem>,
    pub groups: Vec<(String, String, Vec<PillItem>)>,
    pub signature: String,
    pub in_groups: Vec<FlowGroup>,
    pub out_groups: Vec<FlowGroup>,
}

#[derive(Debug, Clone)]
pub enum LoadOutcome {
    Loaded(Box<PromptModel>),
    Skip(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrawError {
    pub message: String,
}

impl std::fmt::Display for DrawError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for DrawError {}

fn has_scheme(target: &str) -> bool {
    static SCHEME_RE: OnceLock<Regex> = OnceLock::new();
    let re = SCHEME_RE.get_or_init(|| Regex::new(r"^[a-z][a-z0-9+.-]*:").expect("re"));
    re.is_match(target)
}

pub fn find_world(path: &Path) -> Option<PathBuf> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().ok()?.join(path)
    };
    let mut dir = abs.parent()?;
    loop {
        let cand = dir.join("contracts").join("world.md");
        if cand.is_file() {
            return Some(cand);
        }
        match dir.parent() {
            Some(up) if up != dir => dir = up,
            _ => return None,
        }
    }
}

pub fn parse_world_str(raw: &str) -> HashMap<String, String> {
    let lines: Vec<&str> = raw.lines().collect();
    for (head, rows) in tables(&lines) {
        let keys: Vec<String> = head.iter().map(|h| h.to_lowercase()).collect();
        if keys.iter().any(|k| k == "key") && keys.iter().any(|k| k == "writer") {
            let mut map = HashMap::new();
            for r in rows {
                let k = plain(r.get("key").map(String::as_str).unwrap_or(""));
                let w = plain(r.get("writer").map(String::as_str).unwrap_or(""));
                map.insert(k, w);
            }
            return map;
        }
    }
    HashMap::new()
}

pub fn parse_world(path: Option<&Path>) -> HashMap<String, String> {
    let Some(path) = path else {
        return HashMap::new();
    };
    let Ok(raw) = fs::read_to_string(path) else {
        return HashMap::new();
    };
    parse_world_str(&raw)
}

fn pick<'a>(row: &'a HashMap<String, String>, names: &[&str]) -> Option<&'a str> {
    for &k in names {
        if let Some(v) = row.get(k) {
            return Some(v.as_str());
        }
    }
    None
}

/// True only for `.../contracts/<file>.md#anchor`. `world.md` is the state index.
pub fn is_contract(target: &str) -> bool {
    if has_scheme(target) {
        return false;
    }
    let Some((file, anchor)) = target.split_once('#') else {
        return false;
    };
    if anchor.is_empty() {
        return false;
    }
    let parts: Vec<&str> = file.split('/').collect();
    if parts.len() < 2 {
        return false;
    }
    let last = *parts.last().unwrap();
    parts[..parts.len() - 1].contains(&"contracts")
        && last.ends_with(".md")
        && !last.ends_with(".prompt.md")
        && last != "world.md"
}

pub fn contract_key(target: &str) -> ContractKey {
    let (file, anchor) = match target.split_once('#') {
        Some((f, a)) => (f, a),
        None => (target, ""),
    };
    let base = file.rsplit('/').next().unwrap_or(file).to_string();
    (base, anchor.to_lowercase())
}

/// Map a Markdown field type expression into an Option B compact color-coded pill.
///
/// Common primitives shorten (`string`/`text` -> `str`, `integer`/`int` -> `int`,
/// `boolean`/`bool` -> `bool`, `T or null`/`T | null` -> `T?`,
/// `array<open object> or null` -> `object[]?`), contract-linked types keep their exact label in
/// teal (`C`), and unrecognized/custom/literal-union types remain readable and untruncated in
/// neutral (`X`) pills.
pub fn compact_type_pill(raw_type: &str, contract_labels: &HashSet<String>) -> TypePill {
    let trimmed = raw_type.trim();
    let (core, nullable) = strip_nullable_suffix(trimmed);
    let q = if nullable { "?" } else { "" };

    // Contract-linked types stay untruncated in teal (`C`).
    if contract_labels.contains(core) {
        return TypePill {
            label: format!("{core}{q}"),
            tone: "C".to_string(),
        };
    }
    if let Some(base) = core.strip_suffix("[]") {
        let base = base.trim();
        if contract_labels.contains(base) {
            return TypePill {
                label: format!("{base}[]{q}"),
                tone: "C".to_string(),
            };
        }
    }
    let lc = core.to_ascii_lowercase();
    for prefix in ["array<", "list<"] {
        if lc.starts_with(prefix) && core.ends_with('>') {
            let inner = core[prefix.len()..core.len() - 1].trim();
            if contract_labels.contains(inner) {
                return TypePill {
                    label: format!("{inner}[]{q}"),
                    tone: "C".to_string(),
                };
            }
        }
    }

    let mapped: Option<(&str, &str, bool)> = match lc.as_str() {
        "string" | "text" => Some(("str", "P", true)),
        "integer" | "int" | "i32" | "i64" | "u32" | "u64" | "usize" | "isize" => {
            Some(("int", "E", true))
        }
        "number" | "decimal" => Some(("num", "E", true)),
        "float" | "double" | "f32" | "f64" => Some(("float", "E", true)),
        "boolean" | "bool" => Some(("bool", "C", true)),
        "object" | "open object" | "record" | "map" | "json" => Some(("object", "S", true)),
        "array<open object>" | "array<object>" => {
            if nullable {
                Some(("object[]?", "S", false))
            } else {
                Some(("array<object>", "S", false))
            }
        }
        "object[]" | "open object[]" => Some(("object[]", "S", true)),
        "string[]" | "text[]" | "array<string>" | "array<text>" => Some(("str[]", "P", true)),
        "integer[]" | "int[]" | "array<integer>" | "array<int>" => Some(("int[]", "E", true)),
        "number[]" | "array<number>" => Some(("num[]", "E", true)),
        "float[]" | "array<float>" => Some(("float[]", "E", true)),
        "boolean[]" | "bool[]" | "array<boolean>" | "array<bool>" => Some(("bool[]", "C", true)),
        _ => None,
    };
    if let Some((base, tone, append_q)) = mapped {
        return TypePill {
            label: if append_q {
                format!("{base}{q}")
            } else {
                base.to_string()
            },
            tone: tone.to_string(),
        };
    }

    // Other `array<T>` / `list<T>` generics keep structural amber tone without truncating.
    if (lc.starts_with("array<") || lc.starts_with("list<")) && core.ends_with('>') {
        return TypePill {
            label: format!("{core}{q}"),
            tone: "S".to_string(),
        };
    }

    // Unrecognized, custom, or literal-union types stay readable and untruncated in neutral (`X`).
    TypePill {
        label: if nullable {
            format!("{core}?")
        } else {
            trimmed.to_string()
        },
        tone: "X".to_string(),
    }
}

fn convert_parsed_fields(
    fields: Vec<ParsedObjectField>,
    contract_labels: &HashSet<String>,
) -> Vec<TableField> {
    fields
        .into_iter()
        .map(|f| {
            let type_pill = match f.nested_kind {
                Some(NestedObjectKind::Object { nullable }) => Some(TypePill {
                    label: if nullable {
                        "object?".to_string()
                    } else {
                        "object".to_string()
                    },
                    tone: "S".to_string(),
                }),
                Some(NestedObjectKind::ArrayOfObjects { nullable }) => Some(TypePill {
                    label: if nullable {
                        "object[]?".to_string()
                    } else {
                        "array<object>".to_string()
                    },
                    tone: "S".to_string(),
                }),
                None => f
                    .raw_type
                    .as_deref()
                    .map(|rt| compact_type_pill(rt, contract_labels)),
            };
            let children = convert_parsed_fields(f.children, contract_labels);
            TableField {
                name: f.name,
                optional: f.optional,
                type_pill,
                children,
            }
        })
        .collect()
}

pub fn cell_value(raw: Option<&str>) -> CellValue {
    let raw = raw.unwrap_or("").trim();
    let text = plain(raw);
    if EMPTY_CELLS.contains(&text.to_lowercase().as_str()) {
        return CellValue {
            text: "—".to_string(),
            kind: CellKind::None,
            keys: Vec::new(),
        };
    }
    let contract_links: Vec<(String, ContractKey)> = find_links(raw)
        .into_iter()
        .filter(|(_, t)| is_contract(t))
        .map(|(lab, t)| (plain(&lab), contract_key(&t)))
        .collect();
    let contract_labels: HashSet<String> =
        contract_links.iter().map(|(lab, _)| lab.clone()).collect();
    let keys = uniq(contract_links.into_iter().map(|(_, ck)| ck));

    if let Some(parsed) = parse_object_cell(&text) {
        let table = StructuredTable {
            source: parsed.source,
            union_suffix: parsed.union_suffix,
            fields: convert_parsed_fields(parsed.fields, &contract_labels),
        };
        return CellValue {
            text,
            kind: CellKind::Table(table),
            keys,
        };
    }

    let kind = if keys.is_empty() {
        CellKind::Text
    } else {
        CellKind::Contract
    };
    CellValue { text, kind, keys }
}

/// Group adjacent rows with the same value. Empty cells (`—`) emit no node and no arrow.
pub fn merge_adjacent(entries: &[Entry], is_takes: bool) -> Vec<FlowGroup> {
    let mut out: Vec<FlowGroup> = Vec::new();
    for (i, e) in entries.iter().enumerate() {
        let cell = if is_takes { &e.takes } else { &e.returns };
        if cell.kind == CellKind::None {
            continue;
        }
        let can_merge = out.last().is_some_and(|g| {
            g.rows.last().copied() == Some(i.saturating_sub(1))
                && i > 0
                && g.text == cell.text
                && g.kind == cell.kind
                && g.keys == cell.keys
        });
        if can_merge {
            out.last_mut().unwrap().rows.push(i);
        } else {
            out.push(FlowGroup {
                text: cell.text.clone(),
                kind: cell.kind.clone(),
                keys: cell.keys.clone(),
                rows: vec![i],
                lines: Vec::new(),
                w: 0.0,
                h: 0.0,
                want: 0.0,
                y: 0.0,
            });
        }
    }
    out
}

pub fn plural(word: &str, k: usize) -> String {
    let w = word.trim().to_lowercase();
    if k == 1 {
        return w;
    }
    let chars: Vec<char> = w.chars().collect();
    if chars.last() == Some(&'y') {
        let prev = if chars.len() >= 2 {
            Some(chars[chars.len() - 2])
        } else {
            None
        };
        if !matches!(prev, Some('a' | 'e' | 'i' | 'o' | 'u')) {
            let prefix: String = chars[..chars.len() - 1].iter().collect();
            return format!("{prefix}ies");
        }
    }
    if w.ends_with('s') || w.ends_with('x') || w.ends_with("ch") || w.ends_with("sh") {
        format!("{w}es")
    } else {
        format!("{w}s")
    }
}

pub fn norm(name: &str) -> String {
    name.to_lowercase().replace('-', "_")
}

fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp);
                }
            }
            other => out.push(other),
        }
    }
    out
}

pub fn prompt_id(path: &Path, target: &str) -> Option<String> {
    if has_scheme(target) {
        return None;
    }
    let file = target.split('#').next().unwrap_or("");
    let base = file.rsplit('/').next().unwrap_or(file);
    if !base.ends_with(".prompt.md") {
        return None;
    }
    let dir = path.parent().unwrap_or_else(|| Path::new(""));
    let joined = dir.join(file);
    let full = normalize_path(&joined);
    let parent_name = full
        .parent()
        .and_then(|p| p.file_name())
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let stem = &base[..base.len() - ".prompt.md".len()];
    Some(format!("{parent_name}/{stem}"))
}

pub fn state_tag(
    key: &str,
    said: &str,
    world: &HashMap<String, String>,
    part: &str,
    id: &str,
) -> (String, bool) {
    let Some(writer) = world.get(key) else {
        return ("not in world.md".to_string(), false);
    };
    if said.starts_with("store") {
        return ("stores".to_string(), true);
    }
    let lead = writer.split('(').next().unwrap_or(writer).trim();
    let mine = lead == part
        || lead == id
        || writer == part
        || writer == id
        || writer.ends_with(&format!("{id}.prompt.md"));
    if !mine {
        return ("reads".to_string(), true);
    }
    if matches!(said, "reads" | "read") {
        return ("reads".to_string(), true);
    }
    if matches!(said, "r/w" | "writes" | "write" | "read/write") {
        return ("r/w".to_string(), true);
    }
    (format!("{writer} writes"), true)
}

pub fn load_prompt(path: &Path) -> Result<LoadOutcome, DrawError> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| DrawError {
                message: format!("cannot resolve cwd: {e}"),
            })?
            .join(path)
    };
    let abs = normalize_path(&abs);
    let raw = fs::read_to_string(&abs).map_err(|e| DrawError {
        message: format!("{}: {e}", abs.display()),
    })?;
    let world = parse_world(find_world(&abs).as_deref());
    load_prompt_str(&abs, &raw, &world)
}

pub fn load_prompt_str(
    path: &Path,
    raw: &str,
    world: &HashMap<String, String>,
) -> Result<LoadOutcome, DrawError> {
    let fname = path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    if !fname.ends_with(".prompt.md") {
        return Err(DrawError {
            message: "not a .prompt.md file".to_string(),
        });
    }
    let name = fname[..fname.len() - ".prompt.md".len()].to_string();
    let part = path
        .parent()
        .and_then(|p| p.file_name())
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let id = format!("{part}/{name}");

    let (front, text) = parse_front(raw);
    let all_lines: Vec<&str> = text.lines().collect();
    let (doc_pre, _) = split_sections(&all_lines, "##");
    let title = doc_pre
        .iter()
        .find_map(|ln| ln.strip_prefix("# ").map(plain))
        .unwrap_or_else(|| name.clone());

    if front
        .get("prompt_svg")
        .is_some_and(|v| v.eq_ignore_ascii_case("false"))
    {
        return Ok(LoadOutcome::Skip("prompt_svg: false".to_string()));
    }

    let details_lines = match extract_authoritative_details(&all_lines) {
        Ok(Some(inner)) => inner,
        Ok(None) => {
            return Ok(LoadOutcome::Skip(
                "no Inputs, outputs & dependencies <details> block".to_string(),
            ));
        }
        Err(message) => return Err(DrawError { message }),
    };
    let (pre, secs) = split_sections(&details_lines, "##");
    let body_subtitles = extract_op_subtitles(&all_lines);

    // a. the ONE interface table: the first table inside the authoritative `<details>` block
    //    with a Takes or Returns column.
    let mut entries: Vec<Entry> = Vec::new();
    let mut calls_raw_list: Vec<String> = Vec::new();
    let mut entry_word: Option<String> = None;
    let mut table_sec = String::new();
    let mut has_tags = false;
    let mut notes: Vec<String> = Vec::new();

    let mut sections_with_pre: Vec<(&str, &[&str])> = Vec::with_capacity(secs.len() + 1);
    sections_with_pre.push(("", &pre));
    for (h, body) in &secs {
        sections_with_pre.push((h.as_str(), body.as_slice()));
    }

    for (h, body) in sections_with_pre {
        for (head, rows) in tables(body) {
            let keys: Vec<String> = head.iter().map(|k| k.to_lowercase()).collect();
            if keys.len() < 2
                || !keys[1..]
                    .iter()
                    .any(|k| TAKES_COLS.contains(&k.as_str()) || RETURNS_COLS.contains(&k.as_str()))
            {
                continue;
            }
            entry_word = Some(head[0].clone());
            table_sec = plain(h).to_lowercase();
            has_tags = keys.iter().any(|k| TAG_COLS.contains(&k.as_str()));
            for r in rows {
                let first = r.get(&keys[0]).map(String::as_str).unwrap_or("");
                let first_plain = plain(first);
                if first_plain.is_empty() {
                    continue;
                }
                let table_summary = pick(&r, SUMMARY_COLS)
                    .map(plain)
                    .filter(|s| !s.is_empty() && !EMPTY_CELLS.contains(&s.to_lowercase().as_str()));
                let subtitle = if let Some(s) = table_summary {
                    Some(SubtitleSource::Table(s))
                } else {
                    body_subtitles
                        .get(&first_plain)
                        .cloned()
                        .map(SubtitleSource::Heading)
                };
                entries.push(Entry {
                    name: first_plain,
                    code: first.trim().starts_with('`'),
                    subtitle,
                    tags: cell_codes(pick(&r, TAG_COLS)),
                    takes: cell_value(pick(&r, TAKES_COLS)),
                    returns: cell_value(pick(&r, RETURNS_COLS)),
                    calls: Vec::new(),
                    call_labels: Vec::new(),
                    errors: cell_codes(pick(&r, ERROR_COLS)),
                    exits: cell_codes(pick(&r, EXIT_COLS)),
                });
                calls_raw_list.push(pick(&r, CALLS_COLS).unwrap_or("").to_string());
            }
            break;
        }
        if entry_word.is_some() {
            break;
        }
    }

    if entries.is_empty() {
        return Ok(LoadOutcome::Skip(
            "no table with a Takes or Returns column".to_string(),
        ));
    }
    let entry_word = entry_word.unwrap();

    let mut seen_rows = HashSet::new();
    for e in &entries {
        if !seen_rows.insert(e.name.clone()) {
            notes.push(format!("two rows have the name {:?}", e.name));
        }
    }
    let errors = sort_codes(entries.iter().flat_map(|e| e.errors.iter().cloned()));
    let exits = sort_codes(entries.iter().flat_map(|e| e.exits.iter().cloned()));

    // b. explicit links (strictly inside the authoritative `<details>` block)
    let body_text = strip_fences(&details_lines).join("\n");
    let mut seen_contracts: HashSet<ContractKey> = HashSet::new();
    let mut contracts: Vec<PillItem> = Vec::new();
    let mut prompts_raw: Vec<String> = Vec::new();
    for (label, target) in find_links(&body_text) {
        if let Some(pid) = prompt_id(path, &target) {
            if pid != id {
                prompts_raw.push(pid);
            }
        } else if is_contract(&target) {
            let ck = contract_key(&target);
            if seen_contracts.insert(ck.clone()) {
                contracts.push(PillItem {
                    name: plain(&label),
                    tag: String::new(),
                    tone: "C".to_string(),
                    contract: String::new(),
                    keys: vec![ck],
                });
            }
        }
    }
    let prompts_all = uniq(prompts_raw);

    // c. ports: `## External ports` and `## Port bindings`
    let mut port_groups: Vec<(String, Vec<PillItem>)> = Vec::new();
    for (want, label, tag) in [
        ("external ports", "EXTERNAL PORTS", ""),
        ("port bindings", "PORT BINDINGS", "provides"),
    ] {
        if want == table_sec {
            continue;
        }
        let mut names = Vec::new();
        for (h, body) in &secs {
            if plain(h).to_lowercase() == want {
                for b in bullets(body) {
                    if let Some(code) = find_code_spans(&b).into_iter().next() {
                        names.push(code);
                    }
                }
                for (head, rows) in tables(body) {
                    if let Some(first_h) = head.first() {
                        let k = first_h.to_lowercase();
                        for r in rows {
                            names.push(plain(r.get(&k).map(String::as_str).unwrap_or("")));
                        }
                    }
                }
            }
        }
        let items: Vec<PillItem> = uniq(names)
            .into_iter()
            .filter(|nm| !nm.is_empty())
            .map(|nm| PillItem {
                name: nm,
                tag: tag.to_string(),
                tone: "E".to_string(),
                contract: String::new(),
                keys: Vec::new(),
            })
            .collect();
        if !items.is_empty() {
            port_groups.push((label.to_string(), items));
        }
    }
    let ports: Vec<PillItem> = port_groups
        .iter()
        .flat_map(|(_, items)| items.iter().cloned())
        .collect();

    // c2. `Calls`: prompts each row calls
    let port_names: HashSet<&str> = ports.iter().map(|it| it.name.as_str()).collect();
    for (e, raw_calls) in entries.iter_mut().zip(calls_raw_list) {
        let mut hits: Vec<String> = Vec::new();
        for (_, target) in find_links(&raw_calls) {
            if let Some(pid) = prompt_id(path, &target) {
                hits.push(pid);
            }
        }
        for code in find_code_spans(&raw_calls) {
            if port_names.contains(code.as_str()) || !code.contains('.') {
                continue;
            }
            let stem = if code.contains('/') {
                code.rsplit_once('.').map(|(a, _)| a).unwrap_or("")
            } else {
                code.split_once('.').map(|(a, _)| a).unwrap_or("")
            };
            let matched: Vec<&String> = if stem.contains('/') {
                prompts_all
                    .iter()
                    .filter(|pid| norm(pid) == norm(stem))
                    .collect()
            } else {
                prompts_all
                    .iter()
                    .filter(|pid| {
                        let p_name = pid.split('/').nth(1).unwrap_or(pid);
                        norm(p_name) == norm(stem)
                    })
                    .collect()
            };
            if matched.len() > 1 {
                let joined: Vec<&str> = matched.iter().map(|s| s.as_str()).collect();
                notes.push(format!(
                    "`{code}` in Calls can mean {}: write `part/name.op`",
                    joined.join(" or ")
                ));
            } else if let Some(&pid) = matched.first() {
                hits.push(pid.clone());
            }
        }
        e.calls = uniq(hits.into_iter().filter(|h| prompts_all.contains(h)));
        e.call_labels = e
            .calls
            .iter()
            .map(|pid| {
                let mut split = pid.splitn(2, '/');
                let p_part = split.next().unwrap_or("");
                let p_name = split.next().unwrap_or(pid);
                if p_part == part {
                    p_name.to_string()
                } else {
                    pid.clone()
                }
            })
            .collect();
    }
    let inline = uniq(entries.iter().flat_map(|e| e.calls.iter().cloned()));
    let all_prompts = prompts_all.len();
    let prompts: Vec<PillItem> = prompts_all
        .into_iter()
        .filter(|pid| !inline.contains(pid))
        .map(|pid| PillItem {
            name: pid,
            tag: String::new(),
            tone: "P".to_string(),
            contract: String::new(),
            keys: Vec::new(),
        })
        .collect();

    // d. shared state, checked against world.md
    static FIRST_RE: OnceLock<Regex> = OnceLock::new();
    static WORD_RE: OnceLock<Regex> = OnceLock::new();
    let first_re =
        FIRST_RE.get_or_init(|| Regex::new(r"^`([^`]+)`|^\[([^\]]+)\]\([^)]*\)").expect("re"));
    let word_re = WORD_RE.get_or_init(|| {
        Regex::new(r"r/w|read/write|\bwrites?\b|\breads?\b|\bstores?\b").expect("re")
    });
    let mut state_order: Vec<String> = Vec::new();
    let mut said: HashMap<String, String> = HashMap::new();
    let mut record: HashMap<String, Vec<(String, ContractKey)>> = HashMap::new();
    for (h, body) in &secs {
        if plain(h).to_lowercase() != "shared state" {
            continue;
        }
        for b in bullets(body) {
            if let Some(cap) = first_re.captures(&b) {
                let m0 = cap.get(0).unwrap();
                let key = cap
                    .get(1)
                    .or_else(|| cap.get(2))
                    .map(|m| m.as_str().to_string())
                    .unwrap_or_default();
                let after = &b[m0.end()..];
                let rest = plain(after).to_lowercase();
                let word = word_re
                    .find(&rest)
                    .map(|m| m.as_str().to_string())
                    .unwrap_or_default();
                let links = uniq(
                    find_links(after)
                        .into_iter()
                        .filter(|(_, tg)| is_contract(tg))
                        .map(|(lab, tg)| (plain(&lab), contract_key(&tg))),
                );
                if !said.contains_key(&key) {
                    state_order.push(key.clone());
                    said.insert(key.clone(), word);
                }
                record.entry(key).or_insert(links);
            }
        }
    }
    let mut state = Vec::new();
    for key in state_order {
        let word = said.get(&key).map(String::as_str).unwrap_or("");
        let (tag, known) = state_tag(&key, word, world, &part, &id);
        let recs = record.get(&key).cloned().unwrap_or_default();
        let contract = recs
            .iter()
            .map(|(lab, _)| lab.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let keys = recs.into_iter().map(|(_, k)| k).collect();
        state.push(PillItem {
            name: key,
            tag,
            tone: if known { "S" } else { "X" }.to_string(),
            contract,
            keys,
        });
    }

    // e. CLI entry signature
    let signature = find_main_signature(&body_text);

    // f. inputs and outputs as nodes
    let in_groups = merge_adjacent(&entries, true);
    let out_groups = merge_adjacent(&entries, false);
    let mut drawn_keys: HashSet<ContractKey> = HashSet::new();
    for g in in_groups.iter().chain(out_groups.iter()) {
        for k in &g.keys {
            drawn_keys.insert(k.clone());
        }
    }
    let loose_contracts = contracts
        .iter()
        .filter(|c| c.keys.first().is_none_or(|k| !drawn_keys.contains(k)))
        .count();
    for s in &state {
        for k in &s.keys {
            drawn_keys.insert(k.clone());
        }
    }
    let all_contracts = contracts.len();
    let contracts: Vec<PillItem> = contracts
        .into_iter()
        .filter(|c| c.keys.first().is_none_or(|k| !drawn_keys.contains(k)))
        .collect();

    let mut groups = Vec::new();
    if !prompts.is_empty() {
        groups.push(("P".to_string(), "PROMPTS".to_string(), prompts.clone()));
    }
    if !contracts.is_empty() {
        groups.push(("C".to_string(), "CONTRACTS".to_string(), contracts.clone()));
    }
    if !state.is_empty() {
        groups.push(("S".to_string(), "SHARED STATE".to_string(), state.clone()));
    }

    Ok(LoadOutcome::Loaded(Box::new(PromptModel {
        path: path.to_path_buf(),
        name,
        part,
        id,
        title,
        front,
        entries,
        entry_word,
        table_sec,
        has_tags,
        notes,
        errors,
        exits,
        contracts,
        all_contracts,
        loose_contracts,
        drawn_keys,
        prompts,
        all_prompts,
        inline,
        state,
        port_groups,
        ports,
        groups,
        signature,
        in_groups,
        out_groups,
    })))
}

/// Only nested `↳` rows end in `?`: top-level optional rows sit under the `OPTIONAL (M)` band,
/// which already says optional. A `?` inside a type pill means nullable and is unaffected.
pub(crate) fn shows_optional_mark(depth: usize, optional: bool) -> bool {
    optional && depth > 0
}

fn push_table_expected(tbl: &StructuredTable, out: &mut Vec<String>) {
    fn walk_fields(fields: &[TableField], depth: usize, out: &mut Vec<String>) {
        for f in fields {
            if shows_optional_mark(depth, f.optional) {
                out.push(format!("{}?", f.name));
            } else {
                out.push(f.name.clone());
            }
            if let Some(pill) = &f.type_pill {
                out.push(pill.label.clone());
            }
            walk_fields(&f.children, depth + 1, out);
        }
    }
    if let Some(src) = &tbl.source {
        out.push(src.clone());
    }
    if let Some(suf) = &tbl.union_suffix {
        out.push(suf.clone());
    }
    walk_fields(&tbl.fields, 0, out);
}

/// Every value from the Markdown that must appear on the card, in full.
pub fn expected_strings(m: &PromptModel) -> Vec<String> {
    let mut out = vec![m.id.clone()];
    for e in &m.entries {
        out.push(e.name.clone());
        if let Some(SubtitleSource::Table(s)) = &e.subtitle {
            out.push(s.clone());
        }
        match &e.takes.kind {
            CellKind::None => {}
            CellKind::Table(tbl) => push_table_expected(tbl, &mut out),
            CellKind::Contract | CellKind::Text => out.push(e.takes.text.clone()),
        }
        match &e.returns.kind {
            CellKind::None => {}
            CellKind::Table(tbl) => push_table_expected(tbl, &mut out),
            CellKind::Contract | CellKind::Text => out.push(e.returns.text.clone()),
        }
        out.extend(e.tags.iter().cloned());
        out.extend(e.call_labels.iter().cloned());
    }
    for (_, _, items) in &m.groups {
        for it in items {
            out.push(it.name.clone());
        }
        for it in items {
            if !it.contract.is_empty() {
                out.push(it.contract.clone());
            }
        }
    }
    for it in &m.ports {
        out.push(it.name.clone());
    }
    out
}

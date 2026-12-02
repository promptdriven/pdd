use pdd_core::discovery::discover_project;
use pdd_core::discovery::project_files::inspect_project_files_with_fixtures;
use pdd_core::prompt_meta::interface_blocks;
use pdd_infra::fs_safe::{read_safe_utf8, write_atomic_private, DEFAULT_MAX_FILE_BYTES};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::OnceLock;

#[derive(Debug, Clone)]
pub struct ContractRecord {
    pub id: String,
    pub file: String,
    pub schema: Value,
    pub canonical_key: String,
}

fn canonicalize_schema(value: &Value, strip_docs: bool) -> Value {
    match value {
        Value::Object(map) => {
            let mut sorted = Map::new();
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            for k in keys {
                if strip_docs && (k == "title" || k == "description") {
                    continue;
                }
                sorted.insert(k.clone(), canonicalize_schema(&map[k], strip_docs));
            }
            Value::Object(sorted)
        }
        Value::Array(arr) => Value::Array(
            arr.iter()
                .map(|v| canonicalize_schema(v, strip_docs))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn canonical_schema_key(value: &Value) -> String {
    serde_json::to_string(&canonicalize_schema(value, true)).unwrap_or_default()
}

fn is_substantive_schema(value: &Value) -> bool {
    let Some(obj) = value.as_object() else {
        return false;
    };
    if obj.contains_key("$contract") {
        return false;
    }
    let structural_keys = obj
        .keys()
        .filter(|k| k.as_str() != "title" && k.as_str() != "description")
        .count();
    structural_keys > 0
}

fn parse_markdown_contracts(rel_path: &str, text: &str, out: &mut Vec<ContractRecord>) {
    static H3_RE: OnceLock<Regex> = OnceLock::new();
    static FENCE_OPEN_RE: OnceLock<Regex> = OnceLock::new();
    static FENCE_CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let h3_re = H3_RE.get_or_init(|| Regex::new(r"^###[ \t]+(.+?)\s*$").expect("valid regex"));
    let open_re =
        FENCE_OPEN_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})\s*(\S*)").expect("valid"));
    let close_re =
        FENCE_CLOSE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})\s*$").expect("valid"));

    let mut current_name: Option<String> = None;
    let mut in_fence: Option<(char, usize, String)> = None;
    let mut fence_buf = String::new();

    for raw_line in text.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some((fc, fl, ref lang)) = in_fence {
            if let Some(caps) = close_re.captures(line) {
                let m = &caps[1];
                if m.starts_with(fc) && m.len() >= fl {
                    if lang.eq_ignore_ascii_case("json") {
                        if let Some(ref name) = current_name {
                            if let Ok(val) = serde_json::from_str::<Value>(&fence_buf) {
                                if val.is_object() {
                                    let id = format!("{rel_path}#{name}");
                                    let key = canonical_schema_key(&val);
                                    out.push(ContractRecord {
                                        id,
                                        file: rel_path.to_string(),
                                        schema: val,
                                        canonical_key: key,
                                    });
                                }
                            }
                        }
                    }
                    in_fence = None;
                    fence_buf.clear();
                    continue;
                }
            }
            fence_buf.push_str(line);
            fence_buf.push('\n');
            continue;
        }
        if let Some(caps) = open_re.captures(line) {
            let m = &caps[1];
            let lang = caps[2].to_string();
            in_fence = Some((m.chars().next().unwrap_or('`'), m.len(), lang));
            fence_buf.clear();
            continue;
        }
        if let Some(caps) = h3_re.captures(line) {
            let raw_name = caps[1].trim().trim_matches('`').trim();
            current_name = (!raw_name.is_empty()).then(|| raw_name.to_string());
        } else if line.starts_with("## ") || line.starts_with("# ") {
            current_name = None;
        }
    }
}

fn parse_json_contracts(rel_path: &str, text: &str, out: &mut Vec<ContractRecord>) {
    let Ok(val) = serde_json::from_str::<Value>(text) else {
        return;
    };
    let Some(obj) = val.as_object() else {
        return;
    };
    let mut found_defs = false;
    for defs_key in ["$defs", "defs", "definitions"] {
        if obj
            .get(defs_key)
            .and_then(Value::as_object)
            .is_some_and(|m| !m.is_empty())
        {
            found_defs = true;
        }
    }
    if !found_defs {
        out.push(ContractRecord {
            id: format!("{rel_path}#"),
            file: rel_path.to_string(),
            schema: val.clone(),
            canonical_key: canonical_schema_key(&val),
        });
    }
    for defs_key in ["$defs", "defs", "definitions"] {
        if let Some(defs) = obj.get(defs_key).and_then(Value::as_object) {
            let mut names: Vec<&String> = defs.keys().collect();
            names.sort();
            for name in names {
                if defs[name].is_object() {
                    let id = format!("{rel_path}#/{defs_key}/{name}");
                    let key = canonical_schema_key(&defs[name]);
                    out.push(ContractRecord {
                        id,
                        file: rel_path.to_string(),
                        schema: defs[name].clone(),
                        canonical_key: key,
                    });
                }
            }
        }
    }
}

fn walk_repo_rel_files(root: &Path, sub: &str, out: &mut Vec<String>) {
    let dir = if sub.is_empty() {
        root.to_path_buf()
    } else {
        root.join(sub)
    };
    let Ok(rd) = fs::read_dir(&dir) else {
        return;
    };
    let mut entries: Vec<_> = rd.flatten().collect();
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let name = entry.file_name().to_string_lossy().into_owned();
        if matches!(
            name.as_str(),
            ".git" | "node_modules" | "target" | ".pdd" | "dist" | "build"
        ) {
            continue;
        }
        let Ok(st) = fs::symlink_metadata(entry.path()) else {
            continue;
        };
        if st.file_type().is_symlink() {
            continue;
        }
        let rel = if sub.is_empty() {
            name
        } else {
            format!("{sub}/{name}")
        };
        if st.file_type().is_dir() {
            walk_repo_rel_files(root, &rel, out);
        } else if st.file_type().is_file() {
            out.push(rel);
        }
    }
}

pub fn discover_contracts(root: &Path) -> Vec<ContractRecord> {
    let mut files = Vec::new();
    walk_repo_rel_files(root, "contracts", &mut files);
    files.sort();
    let mut records = Vec::new();
    for rel in files {
        let Some(text) = read_safe_utf8(root, &rel, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        if rel.ends_with(".md") {
            parse_markdown_contracts(&rel, &text, &mut records);
        } else if rel.ends_with(".json") {
            parse_json_contracts(&rel, &text, &mut records);
        }
    }
    records.sort_by(|a, b| a.id.cmp(&b.id));
    records
}

fn collect_contract_refs_in_value(value: &Value, out: &mut BTreeSet<String>) {
    match value {
        Value::Object(map) => {
            if let Some(c) = map.get("$contract").and_then(Value::as_str) {
                out.insert(c.to_string());
            }
            for v in map.values() {
                collect_contract_refs_in_value(v, out);
            }
        }
        Value::Array(arr) => {
            for v in arr {
                collect_contract_refs_in_value(v, out);
            }
        }
        _ => {}
    }
}

fn collect_seed_refs_in_value(value: &Value, out: &mut BTreeSet<String>) {
    match value {
        Value::Object(map) => {
            if let Some(seed) = map.get("$seed").and_then(Value::as_str) {
                out.insert(seed.to_string());
            }
            for v in map.values() {
                collect_seed_refs_in_value(v, out);
            }
        }
        Value::Array(arr) => {
            for v in arr {
                collect_seed_refs_in_value(v, out);
            }
        }
        _ => {}
    }
}

fn map_prompt_to_stories(root: &Path, all_files: &[String]) -> HashMap<String, BTreeSet<String>> {
    let mut by_prompt: HashMap<String, BTreeSet<String>> = HashMap::new();
    for rel in all_files {
        if !(rel.starts_with("tests/") || rel.starts_with("test/")) || !rel.ends_with(".json") {
            continue;
        }
        let Some(text) = read_safe_utf8(root, rel, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        let Ok(val) = serde_json::from_str::<Value>(&text) else {
            continue;
        };
        let story = val
            .get("story_path")
            .and_then(Value::as_str)
            .map(str::to_string)
            .unwrap_or_else(|| {
                let stem = Path::new(rel)
                    .file_stem()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_default();
                let base_stem = stem.split('.').next().unwrap_or(&stem);
                format!("user_stories/{base_stem}.md")
            });
        let mut prompts = HashSet::new();
        if let Some(ep) = val.get("entry_path").and_then(Value::as_str) {
            prompts.insert(ep.to_string());
        }
        if let Some(steps) = val.get("steps").and_then(Value::as_array) {
            for s in steps {
                if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                    prompts.insert(ep.to_string());
                }
            }
        }
        for p in prompts {
            by_prompt.entry(p).or_default().insert(story.clone());
        }
    }
    by_prompt
}

pub fn run_contracts_list<WOut: Write>(root: &Path, stdout: &mut WOut) -> i32 {
    let mut sink = Vec::new();
    run_contracts_list_with_err(root, stdout, &mut sink)
}

fn run_contracts_list_with_err<WOut: Write, WErr: Write>(
    root: &Path,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32 {
    let mut records = discover_contracts(root);
    records.sort_by(|a, b| a.id.cmp(&b.id));

    let mut all_files = Vec::new();
    walk_repo_rel_files(root, "", &mut all_files);
    let prompt_files: Vec<&String> = all_files
        .iter()
        .filter(|f| f.ends_with(".prompt.md"))
        .collect();
    let prompt_stories = map_prompt_to_stories(root, &all_files);

    let mut users_by_contract: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for rec in &records {
        users_by_contract.entry(rec.id.clone()).or_default();
    }

    for prompt in &prompt_files {
        let Some(text) = read_safe_utf8(root, prompt, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        let mut refs = BTreeSet::new();
        for blk in interface_blocks(&text) {
            if let Ok(val) = serde_json::from_str::<Value>(&text[blk.json_start()..blk.json_end()])
            {
                collect_contract_refs_in_value(&val, &mut refs);
            }
        }
        for r in refs {
            users_by_contract
                .entry(r)
                .or_default()
                .insert((*prompt).clone());
        }
    }

    let mut story_lines: Vec<String> = Vec::new();
    let mut unknown_stories = false;
    let mut referenced_seeds: BTreeSet<String> = BTreeSet::new();
    if let Ok(found) = discover_project(root, false) {
        for w in found.warnings() {
            let trimmed = w.strip_prefix("Warning: ").unwrap_or(w);
            let _ = writeln!(stderr, "Warning: {trimmed}");
        }
        if let Ok(view) = inspect_project_files_with_fixtures(root, false) {
            let mut seen_stories: HashSet<String> = HashSet::new();
            for tr in view.tests() {
                let test_doc: Option<Value> =
                    read_safe_utf8(root, tr.path(), DEFAULT_MAX_FILE_BYTES)
                        .and_then(|t| serde_json::from_str::<Value>(&t).ok());
                let doc_story_path = test_doc
                    .as_ref()
                    .and_then(|v| v.get("story_path"))
                    .and_then(Value::as_str)
                    .map(str::to_string);
                let story_path = doc_story_path
                    .or_else(|| tr.stories().first().cloned())
                    .unwrap_or_default();
                if story_path.is_empty() || !seen_stories.insert(story_path.clone()) {
                    continue;
                }
                let footprint_refusals: Vec<_> = tr
                    .refusals()
                    .iter()
                    .filter(|r| r.code() != "interface-stale")
                    .collect();
                if !footprint_refusals.is_empty() {
                    unknown_stories = true;
                    let causes: Vec<String> = footprint_refusals
                        .iter()
                        .map(|r| {
                            let msg = if let Some(prefix) =
                                r.message().strip_suffix(" is not a Git-visible *.prompt.md file.")
                            {
                                format!("{prefix} is not a Git-visible file on disk. Restore it or correct the declared dependency. List required files explicitly, or move navigation-only links outside ## Dependencies.")
                            } else {
                                r.message().to_string()
                            };
                            format!("{}: {msg}", tr.path())
                        })
                        .collect();
                    let cause_joined = causes.join("; ");
                    let _ = writeln!(
                        stderr,
                        "Warning: {}: footprint unavailable: {cause_joined}",
                        tr.path()
                    );
                    story_lines.push(format!(
                        "{story_path}: footprint unavailable ({cause_joined})"
                    ));
                } else {
                    if let Some(doc) = &test_doc {
                        collect_seed_refs_in_value(doc, &mut referenced_seeds);
                    }
                    story_lines.push(format!("{story_path}: not checked"));
                }
            }
            for seed in &referenced_seeds {
                if !seed.starts_with("contracts/") || !found.visible_set().contains(seed) {
                    let _ = writeln!(stderr, "Warning: {seed}: {seed}#: missing file {seed}");
                }
            }
        }
    }

    for rec in &records {
        let users = users_by_contract.get(&rec.id);
        let user_list: Vec<&str> = users
            .map(|set| set.iter().map(String::as_str).collect())
            .unwrap_or_default();
        let mut story_set: BTreeSet<&str> = BTreeSet::new();
        for u in &user_list {
            if let Some(st) = prompt_stories.get(*u) {
                for s in st {
                    story_set.insert(s.as_str());
                }
            }
        }
        let user_str = if user_list.is_empty() {
            if unknown_stories {
                "unavailable".to_string()
            } else {
                "none".to_string()
            }
        } else if unknown_stories {
            format!("{} (incomplete)", user_list.join(", "))
        } else {
            user_list.join(", ")
        };
        let stories_str = if story_set.is_empty() {
            if unknown_stories {
                "unavailable".to_string()
            } else {
                "none".to_string()
            }
        } else {
            story_set.into_iter().collect::<Vec<_>>().join(", ")
        };
        let _ = writeln!(
            stdout,
            "{}  owner: {}  users: {}  Stories: {}",
            rec.id, rec.file, user_str, stories_str
        );
    }

    for line in &story_lines {
        let _ = writeln!(stdout, "{line}");
    }

    if records.is_empty() {
        let _ = writeln!(stdout, "No shared contract records found.");
    }
    0
}
fn escape_pointer_segment(seg: &str) -> String {
    seg.replace('~', "~0").replace('/', "~1")
}

struct SyncReplacement {
    pointer: String,
    contract_id: String,
}

fn rewrite_inline_schemas(
    value: &mut Value,
    pointer: &str,
    unique_by_key: &HashMap<String, String>,
    replacements: &mut Vec<SyncReplacement>,
) {
    if is_substantive_schema(value) {
        let key = canonical_schema_key(value);
        if let Some(cid) = unique_by_key.get(&key) {
            let mut replacement = Map::new();
            if let Some(obj) = value.as_object() {
                if let Some(t) = obj.get("title") {
                    replacement.insert("title".to_string(), t.clone());
                }
                if let Some(d) = obj.get("description") {
                    replacement.insert("description".to_string(), d.clone());
                }
            }
            replacement.insert("$contract".to_string(), Value::String(cid.clone()));
            *value = Value::Object(replacement);
            replacements.push(SyncReplacement {
                pointer: pointer.to_string(),
                contract_id: cid.clone(),
            });
            return;
        }
    }

    match value {
        Value::Object(map) => {
            let keys: Vec<String> = map.keys().cloned().collect();
            for k in keys {
                let child_ptr = format!("{pointer}/{}", escape_pointer_segment(&k));
                if let Some(child) = map.get_mut(&k) {
                    rewrite_inline_schemas(child, &child_ptr, unique_by_key, replacements);
                }
            }
        }
        Value::Array(arr) => {
            for (idx, child) in arr.iter_mut().enumerate() {
                let child_ptr = format!("{pointer}/{idx}");
                rewrite_inline_schemas(child, &child_ptr, unique_by_key, replacements);
            }
        }
        _ => {}
    }
}

pub fn run_contracts_sync<WOut: Write, WErr: Write>(
    root: &Path,
    write: bool,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32 {
    let records = discover_contracts(root);
    let mut by_key: HashMap<String, Vec<String>> = HashMap::new();
    for rec in &records {
        if is_substantive_schema(&rec.schema) {
            by_key
                .entry(rec.canonical_key.clone())
                .or_default()
                .push(rec.id.clone());
        }
    }
    let unique_by_key: HashMap<String, String> = by_key
        .into_iter()
        .filter_map(|(k, mut ids)| (ids.len() == 1).then(|| (k, ids.remove(0))))
        .collect();

    let mut all_files = Vec::new();
    walk_repo_rel_files(root, "", &mut all_files);
    all_files.sort();

    let mut touched_files = 0usize;
    for rel in all_files.iter().filter(|f| f.ends_with(".prompt.md")) {
        let Some(text) = read_safe_utf8(root, rel, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        let blocks = interface_blocks(&text);
        if blocks.is_empty() {
            continue;
        }

        let mut file_replacements: Vec<SyncReplacement> = Vec::new();
        let mut updated_text = String::with_capacity(text.len());
        let mut cursor = 0usize;
        let mut file_changed = false;

        for blk in &blocks {
            let raw_json = &text[blk.json_start()..blk.json_end()];
            let Ok(mut val) = serde_json::from_str::<Value>(raw_json) else {
                continue;
            };
            let before_len = file_replacements.len();
            rewrite_inline_schemas(&mut val, "", &unique_by_key, &mut file_replacements);
            if file_replacements.len() > before_len {
                file_changed = true;
                let formatted =
                    serde_json::to_string_pretty(&val).unwrap_or_else(|_| raw_json.to_string());
                updated_text.push_str(&text[cursor..blk.json_start()]);
                updated_text.push_str(&formatted);
                cursor = blk.json_end();
            }
        }
        if !file_changed {
            continue;
        }
        updated_text.push_str(&text[cursor..]);
        touched_files += 1;

        for rep in &file_replacements {
            let _ = writeln!(stdout, "{rel} {} -> {}", rep.pointer, rep.contract_id);
        }

        if write {
            let abs = root.join(rel);
            if let Err(err) = write_atomic_private(&abs, updated_text.as_bytes(), 0o755, 0o644) {
                let _ = writeln!(stderr, "pdd contracts sync: could not write {rel}: {err}");
                return 1;
            }
        }
    }

    if write {
        let _ = writeln!(
            stdout,
            "Updated {touched_files} file{}.",
            if touched_files == 1 { "" } else { "s" }
        );
    } else if touched_files > 0 {
        let _ = writeln!(
            stdout,
            "Preview: {touched_files} files. Use --write to apply."
        );
    } else {
        let _ = writeln!(stdout, "Preview: 0 files. Use --write to apply.");
    }
    0
}

pub fn run_contracts<WOut: Write, WErr: Write>(
    root: &Path,
    sync: bool,
    write: bool,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> i32 {
    if sync {
        run_contracts_sync(root, write, stdout, stderr)
    } else {
        run_contracts_list_with_err(root, stdout, stderr)
    }
}

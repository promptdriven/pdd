// Prompt: prompts/cli/scenario-hygiene.prompt.md

pub use crate::rules::negative_probes::{
    check_negative_probe_retention, DROPPED_NEGATIVE_PROBES_CODE,
};
use crate::rules::scenario_parity::collect_scenario_parity_findings_with_lines;
use crate::rules::scope::is_fixture_dir;
use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::markdown_context_paths;
use pdd_core::discovery::preflight::{extract_prose_operations, parse_plain_markdown_calls};
use pdd_core::discovery::story_plan::PlannedFile;
use pdd_core::prompt_meta::{
    scan_markdown_lines_and_fences, strip_prompt_metadata_preserving_lines,
};
use pdd_core::scenario::simulation::{
    is_valid_rfc6901_pointer, validate_scenario_simulation_with_context,
};
use pdd_core::scenario::{
    validate_html_selector, validate_scenario_integer_relations, V1_SCENARIO_SCHEMA,
};
use pdd_infra::path::{
    is_canonical_repo_path, is_secret_path, join_posix, normalize_posix_path, posix_dirname,
};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum JsonPathSeg {
    Key(String),
    Index(usize),
}

/// Lightweight 1-based JSON line locator for authored scenario files.
/// Indexes decoded JSON path segments (`Key` / `Index`) and per-node `(start, end)` line spans
/// so literal keys containing dots (e.g. `payments.charge`, `a.b`) never collide with nested
/// paths (`a` -> `b`), and needle searches stay strictly scoped to the resolved section span.
#[derive(Debug, Default)]
pub(crate) struct JsonLineMap {
    spans: HashMap<Vec<JsonPathSeg>, (usize, usize)>,
    object_keys: HashMap<Vec<JsonPathSeg>, Vec<String>>,
    step_id_to_idx: HashMap<String, usize>,
    raw_lines: Vec<String>,
}

impl JsonLineMap {
    pub(crate) fn from_source(src: &str) -> Self {
        let mut map = Self {
            spans: HashMap::new(),
            object_keys: HashMap::new(),
            step_id_to_idx: HashMap::new(),
            raw_lines: src.lines().map(str::to_string).collect(),
        };
        let mut parser = JsonLineScanner::new(src, &mut map);
        let mut path = Vec::new();
        parser.parse_value(&mut path);
        map
    }

    pub(crate) fn has_path(&self, segs: &[JsonPathSeg]) -> bool {
        self.spans.contains_key(segs)
    }

    pub(crate) fn line_for_path(&self, segs: &[JsonPathSeg]) -> Option<usize> {
        self.spans.get(segs).map(|(start, _)| *start)
    }

    pub(crate) fn step_index_for_section(&self, section: &str) -> Option<usize> {
        let normalized = self.normalize_section(section);
        let rest = normalized.strip_prefix("steps[")?;
        let end = rest.find(']')?;
        rest[..end].parse::<usize>().ok()
    }

    pub(crate) fn line_for_section(&self, section: &str, needle: Option<&str>) -> usize {
        let normalized = self.normalize_section(section);
        let resolved = self.resolve_section_path(&normalized);

        // Find the deepest existing ancestor span along the resolved typed path.
        let mut matched_span: Option<(usize, usize)> = None;
        for len in (1..=resolved.len()).rev() {
            if let Some(&span) = self.spans.get(&resolved[..len]) {
                matched_span = Some(span);
                break;
            }
        }

        if let Some(target) = needle.filter(|s| !s.is_empty()) {
            let quoted = serde_json::to_string(target).unwrap_or_else(|_| format!("\"{target}\""));
            if let Some((start, end)) = matched_span {
                if let Some(line) = self.find_in_range(&quoted, start, end) {
                    return line;
                }
            }
        }

        if let Some((start, _)) = matched_span {
            return start;
        }

        if let Some(target) = needle.filter(|s| !s.is_empty()) {
            let quoted = serde_json::to_string(target).unwrap_or_else(|_| format!("\"{target}\""));
            if let Some(line) = self.find_in_range(&quoted, 1, self.raw_lines.len().max(1)) {
                return line;
            }
        }

        1
    }

    fn normalize_section(&self, section: &str) -> String {
        if let Some(rest) = section.strip_prefix("steps.") {
            let (id, tail) = match rest.find('.') {
                Some(pos) => (&rest[..pos], &rest[pos..]),
                None => (rest, ""),
            };
            if let Some(&idx) = self.step_id_to_idx.get(id) {
                return format!("steps[{idx}]{tail}");
            }
        }
        section.to_string()
    }

    /// Resolve a dotted/bracketed section string into typed `JsonPathSeg` components using
    /// the indexed object key tree so literal keys containing `.` (like `payments.charge` or
    /// `a.b`) match unambiguously before falling back to dot-splitting.
    fn resolve_section_path(&self, section: &str) -> Vec<JsonPathSeg> {
        let mut out = Vec::new();
        let mut rest = section.trim();
        while !rest.is_empty() {
            if let Some(after_dot) = rest.strip_prefix('.') {
                rest = after_dot;
                continue;
            }
            if let Some(after_bracket) = rest.strip_prefix('[') {
                if after_bracket.starts_with('"') {
                    // Parse a JSON-quoted key inside brackets (e.g. `checks["1"][0]`).
                    let bytes = after_bracket.as_bytes();
                    let mut i = 1;
                    let mut end_quote = None;
                    while i < bytes.len() {
                        match bytes[i] {
                            b'\\' => i += 2,
                            b'"' => {
                                end_quote = Some(i);
                                break;
                            }
                            _ => i += 1,
                        }
                    }
                    if let Some(eq) = end_quote {
                        if after_bracket.as_bytes().get(eq + 1) == Some(&b']') {
                            if let Ok(key) = serde_json::from_str::<String>(&after_bracket[..=eq]) {
                                out.push(JsonPathSeg::Key(key));
                                rest = &after_bracket[eq + 2..];
                                continue;
                            }
                        }
                    }
                } else if let Some(close) = after_bracket.find(']') {
                    if let Ok(idx) = after_bracket[..close].parse::<usize>() {
                        out.push(JsonPathSeg::Index(idx));
                        rest = &after_bracket[close + 1..];
                        continue;
                    }
                }
            }
            // Prefer the longest known object key at the current path node that matches a
            // segment boundary (`.` or `[` or end-of-string).
            if let Some(keys) = self.object_keys.get(&out) {
                let mut best: Option<&str> = None;
                for key in keys {
                    if let Some(rem) = rest.strip_prefix(key.as_str()) {
                        let boundary =
                            rem.is_empty() || rem.starts_with('.') || rem.starts_with('[');
                        if boundary && best.is_none_or(|b| key.len() > b.len()) {
                            best = Some(key.as_str());
                        }
                    }
                }
                if let Some(k) = best {
                    out.push(JsonPathSeg::Key(k.to_string()));
                    rest = &rest[k.len()..];
                    continue;
                }
            }
            // Fallback: consume up to next `.` or `[`.
            let next_sep = rest.find(['.', '[']).unwrap_or(rest.len());
            if next_sep == 0 {
                break;
            }
            out.push(JsonPathSeg::Key(rest[..next_sep].to_string()));
            rest = &rest[next_sep..];
        }
        out
    }

    fn find_in_range(&self, needle: &str, start_line: usize, end_line: usize) -> Option<usize> {
        let start = start_line.saturating_sub(1);
        let end = end_line.min(self.raw_lines.len());
        for (idx, line) in self.raw_lines.iter().enumerate().take(end).skip(start) {
            if line.contains(needle) {
                return Some(idx + 1);
            }
        }
        None
    }
}

struct JsonLineScanner<'a> {
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    map: &'a mut JsonLineMap,
}

impl<'a> JsonLineScanner<'a> {
    fn new(src: &'a str, map: &'a mut JsonLineMap) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            map,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'\n' => {
                    self.line += 1;
                    self.pos += 1;
                }
                b' ' | b'\t' | b'\r' => {
                    self.pos += 1;
                }
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_string(&mut self) -> Option<String> {
        self.skip_ws();
        if self.peek() != Some(b'"') {
            return None;
        }
        let start = self.pos;
        self.pos += 1;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'\\' => {
                    self.pos += 1;
                    if self.pos < self.bytes.len() {
                        if self.bytes[self.pos] == b'\n' {
                            self.line += 1;
                        }
                        self.pos += 1;
                    }
                }
                b'"' => {
                    self.pos += 1;
                    let raw = std::str::from_utf8(&self.bytes[start..self.pos]).ok()?;
                    return serde_json::from_str::<String>(raw).ok();
                }
                b'\n' => {
                    self.line += 1;
                    self.pos += 1;
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
        None
    }

    fn parse_value(&mut self, path: &mut Vec<JsonPathSeg>) -> (usize, usize) {
        self.skip_ws();
        let start_line = self.line;
        match self.peek() {
            Some(b'{') => {
                self.pos += 1;
                loop {
                    self.skip_ws();
                    if self.peek() == Some(b'}') {
                        self.pos += 1;
                        break;
                    }
                    let key_line = self.line;
                    let Some(key) = self.parse_string() else {
                        break;
                    };
                    self.skip_ws();
                    if self.peek() != Some(b':') {
                        break;
                    }
                    self.pos += 1;
                    self.map
                        .object_keys
                        .entry(path.clone())
                        .or_default()
                        .push(key.clone());
                    let step_idx = match path.as_slice() {
                        [JsonPathSeg::Key(k), JsonPathSeg::Index(idx)] if k == "steps" => {
                            Some(*idx)
                        }
                        _ => None,
                    };
                    if let Some(sidx) = step_idx {
                        if key == "id" || key == "step_id" {
                            let saved_pos = self.pos;
                            let saved_line = self.line;
                            if let Some(step_id) = self.parse_string() {
                                self.map.step_id_to_idx.entry(step_id).or_insert(sidx);
                            }
                            self.pos = saved_pos;
                            self.line = saved_line;
                        }
                    }
                    path.push(JsonPathSeg::Key(key));
                    let (_, val_end) = self.parse_value(path);
                    self.map
                        .spans
                        .entry(path.clone())
                        .and_modify(|(s, e)| {
                            *s = key_line;
                            *e = (*e).max(val_end);
                        })
                        .or_insert((key_line, val_end));
                    path.pop();
                    self.skip_ws();
                    if self.peek() == Some(b',') {
                        self.pos += 1;
                    } else if self.peek() == Some(b'}') {
                        self.pos += 1;
                        break;
                    } else {
                        break;
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                let mut elem_idx = 0usize;
                loop {
                    self.skip_ws();
                    if self.peek() == Some(b']') {
                        self.pos += 1;
                        break;
                    }
                    path.push(JsonPathSeg::Index(elem_idx));
                    let (elem_start, elem_end) = self.parse_value(path);
                    self.map
                        .spans
                        .entry(path.clone())
                        .or_insert((elem_start, elem_end));
                    path.pop();
                    elem_idx += 1;
                    self.skip_ws();
                    if self.peek() == Some(b',') {
                        self.pos += 1;
                    } else if self.peek() == Some(b']') {
                        self.pos += 1;
                        break;
                    } else {
                        break;
                    }
                }
            }
            Some(b'"') => {
                let _ = self.parse_string();
            }
            Some(_) => {
                while self.pos < self.bytes.len() {
                    let b = self.bytes[self.pos];
                    if matches!(b, b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n') {
                        break;
                    }
                    self.pos += 1;
                }
            }
            None => {}
        }
        let end_line = self.line;
        if !path.is_empty() {
            self.map
                .spans
                .entry(path.clone())
                .or_insert((start_line, end_line));
        }
        (start_line, end_line)
    }
}

fn push_entry_seed(seeds: &mut Vec<String>, raw: &str) {
    let trimmed = raw.trim();
    let norm = trimmed.strip_prefix("./").unwrap_or(trimmed);
    if norm.ends_with(".prompt.md") {
        seeds.push(norm.to_string());
    }
}

fn push_adapter_target_seed(seeds: &mut Vec<String>, raw: &str) {
    if raw.ends_with(".prompt.md") && !raw.starts_with("./") {
        seeds.push(raw.to_string());
    }
}

fn collect_scenario_seed_prompts(doc: &Value) -> Vec<String> {
    let mut seeds = Vec::new();
    if let Some(ep) = doc.get("entry_path").and_then(Value::as_str) {
        push_entry_seed(&mut seeds, ep);
    }
    if let Some(eps) = doc.get("entry_paths") {
        if let Some(s) = eps.as_str() {
            push_entry_seed(&mut seeds, s);
        } else if let Some(arr) = eps.as_array() {
            for item in arr {
                if let Some(s) = item.as_str() {
                    push_entry_seed(&mut seeds, s);
                }
            }
        }
    }
    if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
        for step in steps {
            if let Some(ep) = step.get("entry_path").and_then(Value::as_str) {
                push_entry_seed(&mut seeds, ep);
            }
            if let Some(ovs) = step.get("simulation_overrides").and_then(Value::as_array) {
                for ov in ovs {
                    if let Some(target) = ov
                        .get("binding")
                        .and_then(|b| b.get("target"))
                        .and_then(Value::as_str)
                    {
                        push_adapter_target_seed(&mut seeds, target);
                    }
                }
            }
        }
    }
    if let Some(sim) = doc.get("simulation").and_then(Value::as_object) {
        for binding in sim.values() {
            if let Some(target) = binding.get("target").and_then(Value::as_str) {
                push_adapter_target_seed(&mut seeds, target);
            }
        }
    }
    seeds
}

fn collect_declared_dependencies<F>(
    doc: &Value,
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> BTreeSet<String>
where
    F: FnMut(&str) -> Option<String>,
{
    let mut declared = BTreeSet::new();
    let mut visited_prompts = HashSet::new();
    let mut queue = VecDeque::new();
    for seed in collect_scenario_seed_prompts(doc) {
        if visible_set.contains(&seed) && visited_prompts.insert(seed.clone()) {
            queue.push_back(seed);
        }
    }
    while let Some(prompt_path) = queue.pop_front() {
        let Some(text) = read_file(&prompt_path) else {
            continue;
        };
        for dep in markdown_context_paths(&text, &prompt_path, visible_set) {
            declared.insert(dep.clone());
            if dep.ends_with(".prompt.md") && visited_prompts.insert(dep.clone()) {
                queue.push_back(dep);
            }
        }
    }
    declared
}

fn push_simulation_findings<F>(
    doc: &Value,
    authored_doc: Option<&Value>,
    line_map: Option<&JsonLineMap>,
    rel_path: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let lookup_line = |section: &str, needle: Option<&str>| -> usize {
        line_map.map_or(1, |m| m.line_for_section(section, needle))
    };
    let resolved_doc;
    let doc = if let Some(world) = doc
        .get("initial_world")
        .filter(|world| world.get("$seed").is_some())
    {
        match resolve_initial_world(world.clone(), |raw| {
            if is_secret_path(raw)
                || (!visible_set.is_empty() && !is_fixture_dir(raw) && !visible_set.contains(raw))
            {
                return None;
            }
            read_file(raw)
        }) {
            Ok(world) => {
                let mut resolved = doc.clone();
                resolved["initial_world"] = world;
                resolved_doc = resolved;
                &resolved_doc
            }
            Err(seed_err) => {
                let line = lookup_line(&seed_err.section, seed_err.needle.as_deref());
                findings.push(
                    RawFinding::new(
                        rel_path,
                        line,
                        10,
                        seed_err.code,
                        "scenario",
                        "error",
                        format!("({}) {}", seed_err.section, seed_err.detail),
                        Some(seed_err.hint),
                    )
                    .with_rerun("pdd lint"),
                );
                doc
            }
        }
    } else {
        doc
    };
    let declared_deps = if visible_set.is_empty() {
        None
    } else {
        Some(collect_declared_dependencies(doc, visible_set, read_file))
    };
    for r in validate_scenario_simulation_with_context(
        doc,
        |p| {
            if visible_set.is_empty() || visible_set.contains(p) {
                read_file(p)
            } else {
                None
            }
        },
        extract_prose_operations,
        declared_deps.as_ref(),
    ) {
        let loc = if r.section().is_empty() {
            String::new()
        } else {
            format!("({}) ", r.section())
        };
        let fix = (!r.hint().is_empty()).then(|| r.hint().to_string());
        let line = lookup_line(r.section(), None);
        findings.push(
            RawFinding::new(
                rel_path,
                line,
                10,
                r.code(),
                "scenario",
                "error",
                format!("{loc}{}", r.message()),
                fix,
            )
            .with_rerun("pdd lint"),
        );
    }
    let parity_doc;
    let doc_for_parity = if let Some(auth) = authored_doc {
        let mut merged = doc.clone();
        if let (Some(mo), Some(ao)) = (merged.as_object_mut(), auth.as_object()) {
            for k in ["lint_suppress", "pdd_lint_suppress"] {
                if let Some(v) = ao.get(k) {
                    mo.insert(k.to_string(), v.clone());
                }
            }
            if !mo.contains_key("entry_path") {
                if let Some(ep) = ao.get("entry_path") {
                    mo.insert("entry_path".to_string(), ep.clone());
                }
            }
        }
        parity_doc = merged;
        &parity_doc
    } else {
        doc
    };
    collect_scenario_parity_findings_with_lines(
        doc_for_parity,
        rel_path,
        line_map,
        read_file,
        findings,
    );
}

fn read_seed_repo_file<F>(
    scenario_path: &str,
    raw_seed: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
) -> Option<(String, String)>
where
    F: FnMut(&str) -> Option<String>,
{
    let trimmed = raw_seed.trim();
    if trimmed.is_empty() || trimmed.starts_with('/') || trimmed.contains('\\') {
        return None;
    }
    let mut candidates: Vec<String> = Vec::new();
    let repo_norm = normalize_posix_path(trimmed);
    if is_canonical_repo_path(&repo_norm) {
        candidates.push(repo_norm);
    }
    let rel_norm = join_posix(posix_dirname(scenario_path), trimmed);
    if is_canonical_repo_path(&rel_norm) && !candidates.contains(&rel_norm) {
        candidates.push(rel_norm);
    }
    for path in candidates {
        if is_secret_path(&path)
            || (!visible_set.is_empty() && !is_fixture_dir(&path) && !visible_set.contains(&path))
        {
            continue;
        }
        if let Some(text) = read_file(&path) {
            return Some((path, text));
        }
    }
    None
}

fn collect_file_seed_refs(val: &Value, section: &str, out: &mut Vec<(String, Option<String>)>) {
    match val {
        Value::Object(map) => {
            if let Some(seed_val) = map.get("$seed") {
                let seed_section = if section.is_empty() {
                    "$seed".to_string()
                } else {
                    format!("{section}.$seed")
                };
                out.push((seed_section, seed_val.as_str().map(String::from)));
            }
            for (k, v) in map {
                if k == "$seed" {
                    continue;
                }
                let child_sec = if section.is_empty() {
                    k.clone()
                } else {
                    format!("{section}.{k}")
                };
                collect_file_seed_refs(v, &child_sec, out);
            }
        }
        Value::Array(arr) => {
            for (idx, item) in arr.iter().enumerate() {
                let child_sec = format!("{section}[{idx}]");
                collect_file_seed_refs(item, &child_sec, out);
            }
        }
        _ => {}
    }
}

fn push_file_seed_findings<F>(
    doc: &Value,
    line_map: Option<&JsonLineMap>,
    rel_path: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    let mut refs = Vec::new();
    if let Some(obj) = doc.as_object() {
        if let Some(top_seed) = obj.get("$seed") {
            refs.push(("$seed".to_string(), top_seed.as_str().map(String::from)));
        }
        if let Some(iw) = obj.get("initial_world") {
            collect_file_seed_refs(iw, "initial_world", &mut refs);
        }
        if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
            for (idx, step) in steps.iter().enumerate() {
                if let Some(inp) = step.get("input") {
                    collect_file_seed_refs(inp, &format!("steps[{idx}].input"), &mut refs);
                }
            }
        }
    }
    let mut seen: HashSet<(String, String)> = HashSet::new();
    for (section, raw_opt) in refs {
        if section == "initial_world.$seed" {
            continue;
        }
        let Some(raw_seed) = raw_opt else {
            let line = line_map.map_or(1, |m| m.line_for_section(&section, None));
            findings.push(
                RawFinding::new(
                    rel_path,
                    line,
                    10,
                    "seed-file-missing",
                    "scenario",
                    "error",
                    format!("({section}) $seed must be a repository file path string."),
                    Some(format!(
                        "Set {section} in {rel_path} to a repository-relative seed JSON file path (for example \"contracts/seed-world.json\")."
                    )),
                )
                .with_rerun("pdd lint"),
            );
            continue;
        };
        if read_seed_repo_file(rel_path, &raw_seed, visible_set, read_file).is_some() {
            continue;
        }
        if !seen.insert((section.clone(), raw_seed.clone())) {
            continue;
        }
        let line = line_map.map_or(1, |m| m.line_for_section(&section, Some(&raw_seed)));
        findings.push(
            RawFinding::new(
                rel_path,
                line,
                10,
                "seed-file-missing",
                "scenario",
                "error",
                format!(
                    "({section}) Referenced $seed file \"{raw_seed}\" does not exist in this repository."
                ),
                Some(format!(
                    "Create \"{raw_seed}\" in the repository or update {section} in {rel_path} to point to an existing seed JSON file."
                )),
            )
            .with_rerun("pdd lint"),
        );
    }
}

pub(crate) struct SeedResolveError {
    code: &'static str,
    section: String,
    detail: String,
    hint: String,
    needle: Option<String>,
}

pub(crate) fn resolve_initial_world(
    mut world: Value,
    mut read_seed: impl FnMut(&str) -> Option<String>,
) -> Result<Value, SeedResolveError> {
    let mut visited = HashSet::new();
    let mut overrides = Vec::new();
    while let Some(raw) = world.get("$seed") {
        // Hosted seed wrappers accept a file reference and pointer replacements.
        if world
            .as_object()
            .is_some_and(|fields| fields.keys().any(|key| key != "$seed" && key != "set"))
        {
            return Err(SeedResolveError {
                code: "invalid-document",
                section: "initial_world".into(),
                detail: "An external seed wrapper accepts only $seed and set.".into(),
                hint: "Keep only \"$seed\" and optional \"set\" keys in the initial_world seed wrapper, moving field overrides under \"set\" with leading-\"/\" JSON Pointers.".into(),
                needle: None,
            });
        }
        let Some(raw) = raw.as_str() else {
            return Err(SeedResolveError {
                code: "seed-file-missing",
                section: "initial_world.$seed".into(),
                detail: "$seed must name a repository JSON file.".into(),
                hint: "Set initial_world.$seed to a repository-relative JSON file path string (for example \"fixtures/seed.json\").".into(),
                needle: None,
            });
        };
        if !is_canonical_repo_path(raw)
            || !raw.ends_with(".json")
            || raw.starts_with('~')
            || raw.contains('#')
            || raw
                .split('/')
                .next()
                .is_some_and(|segment| segment.contains(':'))
        {
            return Err(SeedResolveError {
                code: "seed-file-missing",
                section: "initial_world.$seed".into(),
                detail: format!("Use a repository-root JSON path without a fragment for $seed, found \"{raw}\"."),
                hint: format!("Replace initial_world.$seed (\"{raw}\") with a canonical repository-relative `.json` path without leading `/` or `#` fragment."),
                needle: Some(raw.to_string()),
            });
        }
        let path = raw.to_owned();
        let Some(text) = read_seed(&path) else {
            return Err(SeedResolveError {
                code: "seed-file-missing",
                section: "initial_world.$seed".into(),
                detail: format!("Referenced $seed file \"{path}\" does not exist in this repository."),
                hint: format!("Create \"{path}\" in the repository or update initial_world.$seed to an existing seed JSON file."),
                needle: Some(path.clone()),
            });
        };
        if !visited.insert(path.clone()) {
            return Err(SeedResolveError {
                code: "invalid-document",
                section: "initial_world.$seed".into(),
                detail: format!("Seed \"{path}\" contains a reference cycle."),
                hint: format!("Remove the circular `$seed` reference in \"{path}\" so seed files form an acyclic chain."),
                needle: Some(path.clone()),
            });
        }
        if let Some(set) = world.get("set") {
            let Some(set) = set.as_object() else {
                return Err(SeedResolveError {
                    code: "invalid-document",
                    section: "initial_world.set".into(),
                    detail: format!("Seed set overrides for \"{path}\" must be a JSON object."),
                    hint: "Set initial_world.set to a JSON object mapping RFC 6901 JSON Pointers (starting with \"/\") to replacement values.".into(),
                    needle: None,
                });
            };
            overrides.push(set.clone());
        }
        world = serde_json::from_str(&text).map_err(|err| SeedResolveError {
            code: "invalid-document",
            section: "initial_world.$seed".into(),
            detail: format!("Seed file \"{path}\" contains invalid JSON: {err}."),
            hint: format!("Repair the JSON syntax error in \"{path}\"."),
            needle: Some(path.clone()),
        })?;
        if !world.is_object() {
            return Err(SeedResolveError {
                code: "invalid-document",
                section: "initial_world.$seed".into(),
                detail: format!("Seed file \"{path}\" must contain a JSON object."),
                hint: format!("Wrap the root of \"{path}\" in a JSON object (`{{...}}`)."),
                needle: Some(path.clone()),
            });
        }
    }
    for set in overrides.into_iter().rev() {
        for (pointer, value) in set {
            if set_seed_pointer(&mut world, &pointer, value).is_none() {
                let hint = if !pointer.is_empty() && !pointer.starts_with('/') {
                    let suggested = format!("/{pointer}");
                    format!(
                        "Use \"{suggested}\" instead of \"{pointer}\" in initial_world.set (RFC 6901 JSON Pointers must start with \"/\")."
                    )
                } else if !is_valid_rfc6901_pointer(&pointer) {
                    format!(
                        "Escape literal \"~\" as \"~0\" and \"/\" as \"~1\" in RFC 6901 pointer \"{pointer}\" under initial_world.set."
                    )
                } else if pointer.is_empty() {
                    "Replacing the root pointer \"\" in initial_world.set requires a JSON object value."
                        .to_string()
                } else {
                    format!(
                        "Ensure the parent container for \"{pointer}\" exists in the loaded seed JSON file, or set an existing parent pointer in initial_world.set."
                    )
                };
                return Err(SeedResolveError {
                    code: "invalid-pointer",
                    section: format!("initial_world.set.{pointer}"),
                    detail: format!("Invalid seed override pointer \"{pointer}\"."),
                    hint,
                    needle: Some(pointer),
                });
            }
        }
    }
    Ok(world)
}

fn set_seed_pointer(world: &mut Value, pointer: &str, replacement: Value) -> Option<()> {
    if !is_valid_rfc6901_pointer(pointer) {
        return None;
    }
    if pointer.is_empty() {
        if !replacement.is_object() {
            return None;
        }
        *world = replacement;
        return Some(());
    }
    let (parent, token) = pointer.rsplit_once('/')?;
    let target = world.pointer_mut(parent)?;
    if let Some(object) = target.as_object_mut() {
        object.insert(token.replace("~1", "/").replace("~0", "~"), replacement);
    } else {
        *target.pointer_mut(&pointer[parent.len()..])? = replacement;
    }
    Some(())
}

fn push_compiled_html_selector_findings(
    doc: &Value,
    line_map: Option<&JsonLineMap>,
    rel_path: &str,
    findings: &mut Vec<RawFinding>,
) {
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return;
    };
    for (step, value) in steps.iter().enumerate() {
        let Some(checks) = value.get("checks").and_then(Value::as_array) else {
            continue;
        };
        for (index, check) in checks.iter().enumerate() {
            let Some(selector) = check.get("html").and_then(|html| html.get("selector")) else {
                continue;
            };
            if let Err(detail) = validate_html_selector(selector) {
                let sec = format!("steps[{step}].checks[{index}].html.selector");
                let line = line_map.map_or(1, |m| m.line_for_section(&sec, selector.as_str()));
                findings.push(
                    RawFinding::new(
                        rel_path,
                        line,
                        10,
                        "invalid-check",
                        "scenario",
                        "error",
                        format!("({sec}) {detail}"),
                        Some("Use a tag-prefixed HTML selector such as button#ready.".into()),
                    )
                    .with_rerun("pdd lint"),
                );
            }
        }
    }
}

/// Extract a simple single-element `(lowercase_tag, id)` from a compiled or authored HTML selector.
/// Returns `None` for selectors without `#id` or CSS selectors containing combinators/spaces/commas.
pub(crate) fn extract_simple_html_tag_and_id(selector: &Value) -> Option<(String, String)> {
    if let Some(obj) = selector.as_object() {
        let tag = obj.get("tag")?.as_str()?.trim();
        let id = obj
            .get("attributes")?
            .as_object()?
            .get("id")?
            .as_str()?
            .trim();
        if tag.is_empty() || id.is_empty() {
            return None;
        }
        return Some((tag.to_ascii_lowercase(), id.to_string()));
    }
    let raw = selector.as_str()?.trim();
    if raw.is_empty() || raw.contains(char::is_whitespace) || raw.contains([',', '>', '+', '~']) {
        return None;
    }
    static SIMPLE_TAG_ID_RE: OnceLock<Regex> = OnceLock::new();
    let re = SIMPLE_TAG_ID_RE.get_or_init(|| {
        Regex::new(r"^([A-Za-z][A-Za-z0-9-]*)#([A-Za-z0-9_:-]+)(?:$|[.\[])").expect("valid")
    });
    let caps = re.captures(raw)?;
    Some((caps[1].to_ascii_lowercase(), caps[2].to_string()))
}

fn expand_tag_id_ranges_in_line(
    line: &str,
    line_no: usize,
    out: &mut BTreeMap<String, (BTreeSet<String>, usize)>,
) {
    static RANGE_RE: OnceLock<Regex> = OnceLock::new();
    let range_re = RANGE_RE.get_or_init(|| {
        Regex::new(
            r"(?:^|[^A-Za-z0-9_./:-])`?([a-z][a-z0-9-]*)#([A-Za-z0-9_:-]*?)([0-9]+)`?\s*(?:\.\.\.?|[–—]|\bto\b)\s*`?([a-z][a-z0-9-]*)#([A-Za-z0-9_:-]*?)([0-9]+)`?",
        )
        .expect("valid")
    });
    for caps in range_re.captures_iter(line) {
        let tag1 = caps[1].to_ascii_lowercase();
        let prefix1 = &caps[2];
        let start_str = &caps[3];
        let tag2 = caps[4].to_ascii_lowercase();
        let prefix2 = &caps[5];
        let end_str = &caps[6];
        if tag1 != tag2 || prefix1 != prefix2 {
            continue;
        }
        let (Ok(start), Ok(end)) = (start_str.parse::<u32>(), end_str.parse::<u32>()) else {
            continue;
        };
        if start > end || end - start > 256 {
            continue;
        }
        let width = if start_str.starts_with('0') && start_str.len() > 1 {
            start_str.len()
        } else {
            0
        };
        for n in start..=end {
            let num = if width > 0 {
                format!("{n:0width$}")
            } else {
                n.to_string()
            };
            let id = format!("{prefix1}{num}");
            let entry = out.entry(id).or_insert_with(|| (BTreeSet::new(), line_no));
            entry.0.insert(tag1.clone());
            entry.1 = entry.1.min(line_no);
        }
    }
}

fn collect_tag_id_tokens_in_line(
    line: &str,
    line_no: usize,
    out: &mut BTreeMap<String, (BTreeSet<String>, usize)>,
) {
    // Strip Markdown links `[label](target)` so contract/file anchors like `(orders.md#order)`
    // are never mistaken for HTML `tag#id` declarations.
    static MD_LINK_RE: OnceLock<Regex> = OnceLock::new();
    let md_link_re = MD_LINK_RE.get_or_init(|| Regex::new(r"\[[^\]]*\]\([^)]*\)").expect("valid"));
    let stripped = md_link_re.replace_all(line, " ");

    expand_tag_id_ranges_in_line(&stripped, line_no, out);

    static TOKEN_RE: OnceLock<Regex> = OnceLock::new();
    let token_re = TOKEN_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^A-Za-z0-9_./:-])([a-z][a-z0-9-]*)#([A-Za-z0-9_:-]+)").expect("valid")
    });
    for caps in token_re.captures_iter(&stripped) {
        let tag = caps[1].to_ascii_lowercase();
        let id = caps[2].to_string();
        let entry = out.entry(id).or_insert_with(|| (BTreeSet::new(), line_no));
        entry.0.insert(tag);
        entry.1 = entry.1.min(line_no);
    }
}

/// Extract explicitly declared `Tag#id` tokens from a screen prompt's `## Controls` / `### Controls`
/// section and any `Display-only:` lines (outside fenced code blocks).
/// Maps `id -> (declared_lowercase_tags, first_line_no)`.
pub(crate) type DeclaredHtmlIdTags = BTreeMap<String, (BTreeSet<String>, usize)>;

pub(crate) fn extract_declared_html_id_tags(prompt_text: &str) -> DeclaredHtmlIdTags {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static DISPLAY_ONLY_RE: OnceLock<Regex> = OnceLock::new();
    static DETAILS_END_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re = HEADING_RE
        .get_or_init(|| Regex::new(r"^ {0,3}(#{1,3})[ \t]+(.+?)[ \t]*#*$").expect("valid"));
    let display_only_re = DISPLAY_ONLY_RE.get_or_init(|| {
        Regex::new(r"(?i)^[ \t]*(?:[-*][ \t]+)?(?:\*\*)?display-only(?:\*\*)?[ \t]*:")
            .expect("valid")
    });
    let details_end_re =
        DETAILS_END_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\b").expect("valid"));

    let cleaned = strip_prompt_metadata_preserving_lines(prompt_text);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let mut out: BTreeMap<String, (BTreeSet<String>, usize)> = BTreeMap::new();
    let mut in_controls_level: Option<usize> = None;

    for numbered in scan.prose_lines() {
        let line_no = numbered.line_no();
        let line = numbered.text().trim_end_matches('\r');
        if details_end_re.is_match(line) {
            in_controls_level = None;
            continue;
        }
        if let Some(caps) = heading_re.captures(line) {
            let level = caps[1].len();
            let title = caps[2].trim();
            if (level == 2 || level == 3) && title.eq_ignore_ascii_case("controls") {
                in_controls_level = Some(level);
            } else if in_controls_level.is_some_and(|lvl| level <= lvl) {
                in_controls_level = None;
            }
            continue;
        }
        let is_display_only = display_only_re.is_match(line);
        if in_controls_level.is_none() && !is_display_only {
            continue;
        }
        let trimmed = line.trim();
        if trimmed.starts_with('|') {
            let cells: Vec<&str> = trimmed
                .trim_matches('|')
                .split('|')
                .map(str::trim)
                .collect();
            // Skip Markdown table separator rows (`|---|---|`) and header rows (`| Control | Tag#id | ... |`).
            let is_sep = !cells.is_empty()
                && cells.iter().all(|c| {
                    !c.is_empty() && c.chars().all(|ch| matches!(ch, '-' | ':' | ' ' | '\t'))
                });
            let is_header = cells.iter().any(|c| c.eq_ignore_ascii_case("tag#id"));
            if is_sep || is_header {
                continue;
            }
        }
        collect_tag_id_tokens_in_line(line, line_no, &mut out);
    }

    out
}

fn push_selector_tag_conflict_findings<F>(
    doc: &Value,
    line_map: Option<&JsonLineMap>,
    rel_path: &str,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) -> HashSet<(usize, usize)>
where
    F: FnMut(&str) -> Option<String>,
{
    let mut conflicted = HashSet::new();
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return conflicted;
    };
    let top_entry = doc.get("entry_path").and_then(Value::as_str);
    let mut prompt_cache: HashMap<String, Option<DeclaredHtmlIdTags>> = HashMap::new();

    for (step_idx, step) in steps.iter().enumerate() {
        let Some(checks) = step.get("checks").and_then(Value::as_array) else {
            continue;
        };
        let Some(entry_path) = step
            .get("entry_path")
            .and_then(Value::as_str)
            .or(top_entry)
            .filter(|p| !p.trim().is_empty())
        else {
            continue;
        };
        for (check_idx, check) in checks.iter().enumerate() {
            let Some(selector) = check.get("html").and_then(|html| html.get("selector")) else {
                continue;
            };
            if validate_html_selector(selector).is_err() {
                continue;
            }
            let Some((checked_tag, checked_id)) = extract_simple_html_tag_and_id(selector) else {
                continue;
            };
            let declared_opt = prompt_cache
                .entry(entry_path.to_string())
                .or_insert_with(|| {
                    if !visible_set.is_empty() && !visible_set.contains(entry_path) {
                        return None;
                    }
                    let text = read_file(entry_path)?;
                    Some(extract_declared_html_id_tags(&text))
                });
            let Some(declared) = declared_opt.as_ref() else {
                continue;
            };
            // Fact-only (#4401): undeclared #ids emit ZERO findings.
            let Some((declared_tags, decl_line)) = declared.get(&checked_id) else {
                continue;
            };
            if declared_tags.contains(&checked_tag) {
                continue;
            }
            let sec = format!("steps[{step_idx}].checks[{check_idx}].html.selector");
            let needle = format!("{checked_tag}#{checked_id}");
            let line = line_map.map_or(1, |m| {
                m.line_for_section(&sec, selector.as_str().or(Some(needle.as_str())))
            });
            let (detail, fix) = if declared_tags.len() == 1 {
                let decl_tag = declared_tags.iter().next().expect("single tag");
                (
                    format!(
                        "({sec}) Check targets \"{checked_tag}#{checked_id}\", but {entry_path}:{decl_line} declares \"{decl_tag}#{checked_id}\"."
                    ),
                    format!(
                        "Use \"{decl_tag}#{checked_id}\" (or run \"pdd lint --fix\") to match {entry_path}:{decl_line}."
                    ),
                )
            } else {
                let list = declared_tags
                    .iter()
                    .map(|t| format!("\"{t}#{checked_id}\""))
                    .collect::<Vec<_>>()
                    .join(", ");
                (
                    format!(
                        "({sec}) Check targets \"{checked_tag}#{checked_id}\", but {entry_path}:{decl_line} declares {list}."
                    ),
                    format!(
                        "Use one of the declared tags ({list}) from {entry_path}:{decl_line}."
                    ),
                )
            };
            conflicted.insert((step_idx, check_idx));
            findings.push(
                RawFinding::new(
                    rel_path,
                    line,
                    10,
                    "selector-tag-conflict",
                    "scenario",
                    "error",
                    detail,
                    Some(fix),
                )
                .with_rerun("pdd lint"),
            );
        }
    }
    conflicted
}

pub(crate) const CODE_SVG_TAG_IN_HTML_SELECTOR: &str = "svg-tag-in-html-selector";
pub(crate) const CODE_LARGE_STORY_CLOSURE: &str = "large-story-closure";
pub(crate) const ADVISORY_STORY_CLOSURE_LIMIT: usize = 6;

fn scenario_suppresses_code(authored_doc: Option<&Value>, code: &str) -> bool {
    let Some(doc) = authored_doc else {
        return false;
    };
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

fn prompt_suppresses_code(prompt_text: &str, code: &str) -> bool {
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

fn extract_html_selector_tag_and_id(selector: &Value) -> Option<(String, Option<String>)> {
    if let Some(obj) = selector.as_object() {
        let tag = obj.get("tag")?.as_str()?.trim();
        if tag.is_empty() {
            return None;
        }
        let id = obj
            .get("attributes")
            .and_then(Value::as_object)
            .and_then(|attrs| attrs.get("id"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        return Some((tag.to_ascii_lowercase(), id));
    }
    let raw = selector.as_str()?.trim();
    if raw.is_empty() || raw.contains(char::is_whitespace) || raw.contains([',', '>', '+', '~']) {
        return None;
    }
    static TAG_ONLY_RE: OnceLock<Regex> = OnceLock::new();
    let re = TAG_ONLY_RE.get_or_init(|| {
        Regex::new(r"^([A-Za-z][A-Za-z0-9-]*)(?:#([A-Za-z0-9_:-]+))?(?:$|[.\[])").expect("valid")
    });
    let caps = re.captures(raw)?;
    let tag = caps[1].to_ascii_lowercase();
    let id = caps.get(2).map(|m| m.as_str().to_string());
    Some((tag, id))
}

fn push_svg_tag_in_html_selector_findings(
    doc: &Value,
    authored_doc: Option<&Value>,
    line_map: Option<&JsonLineMap>,
    rel_path: &str,
    conflicted_checks: &HashSet<(usize, usize)>,
    findings: &mut Vec<RawFinding>,
) {
    if scenario_suppresses_code(authored_doc, CODE_SVG_TAG_IN_HTML_SELECTOR) {
        return;
    }
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return;
    };
    for (step_idx, step) in steps.iter().enumerate() {
        let Some(checks) = step.get("checks").and_then(Value::as_array) else {
            continue;
        };
        for (check_idx, check) in checks.iter().enumerate() {
            if conflicted_checks.contains(&(step_idx, check_idx)) {
                continue;
            }
            let Some(selector) = check.get("html").and_then(|html| html.get("selector")) else {
                continue;
            };
            if validate_html_selector(selector).is_err() {
                continue;
            }
            let Some((tag, opt_id)) = extract_html_selector_tag_and_id(selector) else {
                continue;
            };
            if !matches!(tag.as_str(), "text" | "tspan") {
                continue;
            }
            let sec = format!("steps[{step_idx}].checks[{check_idx}].html.selector");
            let display_sel = selector
                .as_str()
                .map(str::to_string)
                .unwrap_or_else(|| match opt_id.as_deref() {
                    Some(id) => format!("{tag}#{id}"),
                    None => tag.clone(),
                });
            let line = line_map.map_or(1, |m| {
                m.line_for_section(&sec, selector.as_str().or(Some(display_sel.as_str())))
            });
            let example = match opt_id.as_deref() {
                Some(id) => format!("p#{id} or span#{id}"),
                None => "p or span".to_string(),
            };
            findings.push(
                RawFinding::new(
                    rel_path,
                    line,
                    10,
                    CODE_SVG_TAG_IN_HTML_SELECTOR,
                    "scenario",
                    "error",
                    format!(
                        "({sec}) HTML selector \"{display_sel}\" uses SVG-only tag <{tag}>, which is not a rendered HTML element."
                    ),
                    Some(format!(
                        "Declare and assert a rendered HTML element (such as {example}) in the screen prompt and scenario instead of copying <{tag}> from a .ui.svg drawing."
                    )),
                )
                .with_rerun("pdd lint"),
            );
        }
    }
}

fn extract_story_pdd_boundary_prompts(story_text: &str) -> Option<BTreeSet<String>> {
    let mut in_boundary = false;
    let mut fence_char = '`';
    let mut fence_len = 0usize;
    let mut found_block = false;
    let mut prompts = BTreeSet::new();

    for raw_line in story_text.lines() {
        let trimmed = raw_line.trim();
        if !in_boundary {
            let fc = trimmed.chars().next();
            if matches!(fc, Some('`') | Some('~')) {
                let ch = fc.unwrap();
                let count = trimmed.chars().take_while(|&c| c == ch).count();
                if count >= 3 {
                    let info = trimmed[count..].trim();
                    if info.eq_ignore_ascii_case("pdd-boundary") {
                        in_boundary = true;
                        found_block = true;
                        fence_char = ch;
                        fence_len = count;
                        continue;
                    }
                }
            }
        } else {
            let count = trimmed.chars().take_while(|&c| c == fence_char).count();
            if count >= fence_len && trimmed[count..].trim().is_empty() {
                in_boundary = false;
                continue;
            }
            let entry = trimmed.strip_prefix("./").unwrap_or(trimmed);
            if !entry.is_empty() && entry.ends_with(".prompt.md") {
                prompts.insert(normalize_posix_path(entry));
            }
        }
    }

    found_block.then_some(prompts)
}

fn extract_step_sim_info(
    sim: &Value,
    prompt_targets: &mut Vec<(String, String)>,
    mocked_keys: &mut HashSet<String>,
) {
    let Some(map) = sim.as_object() else {
        return;
    };
    for (port_key, val) in map {
        if val.is_null() {
            continue;
        }
        let raw_target = if let Some(s) = val.as_str() {
            let trimmed = s.trim();
            if let Some((head, rest)) = trimmed.split_once('(') {
                if matches!(head.trim(), "port.prompt" | "fake.prompt" | "http.prompt") {
                    rest.trim_end_matches(')')
                        .split(',')
                        .next()
                        .map(|t| t.trim().trim_matches('"').trim_matches('\'').trim())
                } else {
                    None
                }
            } else {
                None
            }
        } else if let Some(obj) = val.as_object() {
            let action = obj
                .get("action")
                .or_else(|| obj.get("kind"))
                .and_then(Value::as_str)
                .map(str::trim);
            if matches!(action, Some("port.prompt" | "fake.prompt" | "http.prompt")) {
                obj.get("target")
                    .or_else(|| obj.get("prompt"))
                    .and_then(Value::as_str)
                    .map(str::trim)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(target) = raw_target {
            let (prompt_part, op_part) = target
                .split_once('#')
                .map_or((target, ""), |(p, o)| (p.trim(), o.trim()));
            let norm = normalize_posix_path(prompt_part.strip_prefix("./").unwrap_or(prompt_part));
            if norm.ends_with(".prompt.md") {
                prompt_targets.push((norm, op_part.to_string()));
            }
        } else {
            mocked_keys.insert(port_key.trim().to_ascii_lowercase());
            if let Some((m, _)) = port_key.trim().split_once('.') {
                mocked_keys.insert(m.to_ascii_lowercase());
            }
        }
    }
}

fn norm_module_key(raw: &str) -> String {
    raw.trim().to_ascii_lowercase().replace('_', "-")
}

fn resolve_call_module_to_prompt(
    module_name: &str,
    caller_path: &str,
    linked_prompts: &[String],
    visible_set: &HashSet<String>,
) -> Option<String> {
    let cleaned = module_name.trim().replace('\\', "/");
    if cleaned.is_empty() || cleaned.starts_with('/') || cleaned.split('/').any(|p| p == "..") {
        return None;
    }
    let caller_dir = posix_dirname(caller_path);
    let mut variants = vec![cleaned.clone()];
    let dashed = cleaned.replace('_', "-");
    if dashed != cleaned {
        variants.push(dashed);
    }
    let underscored = cleaned.replace('-', "_");
    if underscored != cleaned && !variants.contains(&underscored) {
        variants.push(underscored);
    }
    for variant in &variants {
        let mut candidates = vec![variant.clone()];
        if !variant.ends_with(".prompt.md") {
            candidates.push(format!("{variant}.prompt.md"));
        }
        if !caller_dir.is_empty() && caller_dir != "." {
            candidates.push(format!("{caller_dir}/{variant}"));
            if !variant.ends_with(".prompt.md") {
                candidates.push(format!("{caller_dir}/{variant}.prompt.md"));
            }
        }
        candidates.push(format!("prompts/{variant}"));
        if !variant.ends_with(".prompt.md") {
            candidates.push(format!("prompts/{variant}.prompt.md"));
        }
        for cand in candidates {
            let norm = normalize_posix_path(&cand);
            if visible_set.contains(&norm) && norm.ends_with(".prompt.md") {
                return Some(norm);
            }
        }
    }
    let cleaned_key = norm_module_key(cleaned.strip_suffix(".prompt.md").unwrap_or(&cleaned));
    for target in linked_prompts {
        let base = target
            .rsplit('/')
            .next()
            .unwrap_or(target.as_str())
            .strip_suffix(".prompt.md")
            .unwrap_or(target.as_str());
        if norm_module_key(base) == cleaned_key {
            return Some(target.clone());
        }
    }
    None
}

fn push_large_story_closure_finding<F>(
    doc: &Value,
    authored_doc: Option<&Value>,
    rel_path: &str,
    story_path: Option<&str>,
    visible_set: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    if scenario_suppresses_code(authored_doc, CODE_LARGE_STORY_CLOSURE) {
        return;
    }
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return;
    };
    if steps.is_empty() {
        return;
    }

    let boundary: Option<BTreeSet<String>> = story_path
        .and_then(&mut *read_file)
        .and_then(|txt| extract_story_pdd_boundary_prompts(&txt))
        .filter(|b| !b.is_empty());

    let top_entry = doc
        .get("entry_path")
        .or_else(|| authored_doc.and_then(|d| d.get("entry_path")))
        .and_then(Value::as_str);

    let mut prompt_text_cache: HashMap<String, Option<String>> = HashMap::new();
    let mut story_prompts: BTreeSet<String> = BTreeSet::new();

    for (step_idx, step) in steps.iter().enumerate() {
        let raw_entry = step
            .get("entry_path")
            .and_then(Value::as_str)
            .or(top_entry)
            .map(str::trim)
            .filter(|s| !s.is_empty());
        let Some(entry_str) = raw_entry else {
            continue;
        };
        let step_entry = normalize_posix_path(entry_str.strip_prefix("./").unwrap_or(entry_str));
        if !step_entry.ends_with(".prompt.md") {
            continue;
        }
        let step_op = step
            .get("operation")
            .or_else(|| step.get("op"))
            .and_then(Value::as_str)
            .map(str::trim)
            .unwrap_or("")
            .to_string();

        let mut sim_targets: Vec<(String, String)> = Vec::new();
        let mut mocked_keys: HashSet<String> = HashSet::new();
        for src_doc in [Some(doc), authored_doc].into_iter().flatten() {
            if let Some(sim) = src_doc.get("simulation") {
                extract_step_sim_info(sim, &mut sim_targets, &mut mocked_keys);
            }
        }
        for key in ["simulation", "simulation_overrides"] {
            if let Some(sim) = step.get(key) {
                extract_step_sim_info(sim, &mut sim_targets, &mut mocked_keys);
            }
        }
        if let Some(auth_step) = authored_doc
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
            .and_then(|arr| arr.get(step_idx))
        {
            for key in ["simulation", "simulation_overrides"] {
                if let Some(sim) = auth_step.get(key) {
                    extract_step_sim_info(sim, &mut sim_targets, &mut mocked_keys);
                }
            }
        }

        let mut step_seen: HashSet<(String, String)> = HashSet::new();
        let mut queue: VecDeque<(String, String)> = VecDeque::new();
        if step_seen.insert((step_entry.clone(), step_op.clone())) {
            queue.push_back((step_entry.clone(), step_op));
        }
        for (tp, to) in sim_targets {
            if step_seen.insert((tp.clone(), to.clone())) {
                queue.push_back((tp, to));
            }
        }

        while let Some((cur_prompt, cur_op)) = queue.pop_front() {
            if let Some(ref b) = boundary {
                if !b.contains(&cur_prompt) && cur_prompt != step_entry {
                    continue;
                }
            }
            story_prompts.insert(cur_prompt.clone());
            if !visible_set.is_empty() && !visible_set.contains(&cur_prompt) {
                continue;
            }
            let text_opt = prompt_text_cache
                .entry(cur_prompt.clone())
                .or_insert_with(|| read_file(&cur_prompt));
            let Some(text) = text_opt.as_deref() else {
                continue;
            };
            if cur_prompt == step_entry && prompt_suppresses_code(text, CODE_LARGE_STORY_CLOSURE) {
                return;
            }
            let linked_prompts: Vec<String> =
                markdown_context_paths(text, &cur_prompt, visible_set)
                    .into_iter()
                    .filter(|p| p.ends_with(".prompt.md"))
                    .collect();
            let calls = parse_plain_markdown_calls(text);
            let op_lower = cur_op.to_ascii_lowercase();
            let has_scoped_calls = !op_lower.is_empty()
                && calls.iter().any(|c| {
                    c.source_operation()
                        .is_some_and(|so| so.eq_ignore_ascii_case(&op_lower))
                });
            for call in &calls {
                if !call.valid {
                    continue;
                }
                if !op_lower.is_empty() {
                    if let Some(src_op) = call.source_operation() {
                        if !src_op.eq_ignore_ascii_case(&op_lower) {
                            continue;
                        }
                    } else if has_scoped_calls {
                        continue;
                    }
                }
                let full_lower = call.full.to_ascii_lowercase();
                let mod_lower = call.module.to_ascii_lowercase();
                if mocked_keys.contains(&full_lower) || mocked_keys.contains(&mod_lower) {
                    continue;
                }
                if let Some(target_prompt) = resolve_call_module_to_prompt(
                    &call.module,
                    &cur_prompt,
                    &linked_prompts,
                    visible_set,
                ) {
                    if let Some(ref b) = boundary {
                        if !b.contains(&target_prompt) {
                            continue;
                        }
                    }
                    let next_key = (target_prompt, call.operation.clone());
                    if step_seen.insert(next_key.clone()) {
                        queue.push_back(next_key);
                    }
                }
            }
        }
    }

    if story_prompts.len() > ADVISORY_STORY_CLOSURE_LIMIT {
        findings.push(
            RawFinding::with_fix(
                rel_path,
                1,
                12,
                CODE_LARGE_STORY_CLOSURE,
                "scenario",
                "warn",
                format!(
                    "Scenario {rel_path} reaches {} prompts in closure (advisory limit: {ADVISORY_STORY_CLOSURE_LIMIT}).",
                    story_prompts.len()
                ),
                "Split monolithic coordinator/hub prompts along cohesive responsibilities, or add a ```pdd-boundary``` block in the owning Story to narrow the runtime closure to <= 6 prompts.",
            )
            .with_rerun("pdd lint"),
        );
    }
}

pub(crate) const ADVISORY_STORY_STEP_LIMIT: usize = 15;
pub(crate) const ADVISORY_STORY_LINE_LIMIT: usize = 1000;

pub(crate) fn check_scenario_size(
    path: &str,
    step_count: usize,
    authored_lines: usize,
) -> Option<RawFinding> {
    let mut reasons = Vec::new();
    if step_count > ADVISORY_STORY_STEP_LIMIT {
        reasons.push(format!(
            "{step_count} steps (advisory limit: {ADVISORY_STORY_STEP_LIMIT})"
        ));
    }
    if authored_lines > ADVISORY_STORY_LINE_LIMIT {
        reasons.push(format!(
            "{authored_lines} lines (advisory limit: {ADVISORY_STORY_LINE_LIMIT})"
        ));
    }
    if reasons.is_empty() {
        return None;
    }
    Some(
        RawFinding::with_fix(
            path,
            1,
            12,
            "scenario-oversized",
            "scenario",
            "warn",
            format!("Scenario {path} has {}.", reasons.join(" and ")),
            "Split genuinely large multi-flow scenarios into <slug>.<variant>.json sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (never create .delta.json Prompt-PR forks).",
        )
        .with_rerun("pdd lint"),
    )
}

pub(crate) fn collect_planned_scenario_findings(
    file: &PlannedFile<'_>,
    visible: &HashSet<String>,
    mut read_file: impl FnMut(&str) -> Option<String>,
) -> Vec<RawFinding> {
    let path = file.test.path();
    let line_map = file
        .authored
        .as_deref()
        .or(file.compiled.as_deref())
        .map(JsonLineMap::from_source);
    let mut findings = Vec::new();
    for warning in file.inspection.patch_warnings() {
        let detail = warning.message().trim_start_matches("Warning: ");
        let line = line_map.as_ref().map_or(1, |m| {
            m.line_for_section(warning.field_path(), Some(warning.pointer()))
        });
        findings.push(RawFinding::new(
            path,
            line,
            11,
            warning.code(),
            "scenario",
            "warn",
            detail,
            None,
        ));
    }
    let authored_doc = file
        .authored
        .as_deref()
        .and_then(|text| serde_json::from_str::<Value>(text).ok());
    if let Some(ref doc) = authored_doc {
        if doc["schema_version"] == V1_SCENARIO_SCHEMA && doc.get("entry_path").is_some() {
            let line = line_map
                .as_ref()
                .map_or(1, |m| m.line_for_section("entry_path", None));
            findings.push(RawFinding::with_fix(
                path, line, 10, "invalid-document", "scenario", "error",
                format!("Top-level \"entry_path\" is a compact Short JSON field and is not valid in \"{V1_SCENARIO_SCHEMA}\" scenarios."),
                "Move the entry path into each step or use entry_paths.",
            ).with_rerun("pdd lint"));
        }
    }
    if let Some(doc) = file
        .compiled
        .as_deref()
        .and_then(|text| serde_json::from_str::<Value>(text).ok())
    {
        if let Some(refusal) = validate_scenario_integer_relations(&doc) {
            let line = line_map
                .as_ref()
                .map_or(1, |m| m.line_for_section(refusal.section(), None));
            findings.push(
                RawFinding::with_fix(
                    path,
                    line,
                    10,
                    refusal.code(),
                    "scenario",
                    "error",
                    format!("({}) {}", refusal.section(), refusal.message()),
                    refusal.hint(),
                )
                .with_rerun("pdd lint"),
            );
        }
        push_file_seed_findings(
            &doc,
            line_map.as_ref(),
            path,
            visible,
            &mut read_file,
            &mut findings,
        );
        push_simulation_findings(
            &doc,
            authored_doc.as_ref(),
            line_map.as_ref(),
            path,
            visible,
            &mut read_file,
            &mut findings,
        );
        push_compiled_html_selector_findings(&doc, line_map.as_ref(), path, &mut findings);
        let conflicted_checks = push_selector_tag_conflict_findings(
            &doc,
            line_map.as_ref(),
            path,
            visible,
            &mut read_file,
            &mut findings,
        );
        push_svg_tag_in_html_selector_findings(
            &doc,
            authored_doc.as_ref(),
            line_map.as_ref(),
            path,
            &conflicted_checks,
            &mut findings,
        );
        push_large_story_closure_finding(
            &doc,
            authored_doc.as_ref(),
            path,
            file.test.story_path(),
            visible,
            &mut read_file,
            &mut findings,
        );
        let step_count = doc
            .get("steps")
            .and_then(Value::as_array)
            .map_or(0, Vec::len);
        let authored_lines = file
            .authored
            .as_deref()
            .map(pdd_core::discovery::count_text_lines)
            .unwrap_or_else(|| file.test.raw_line_count());
        if let Some(finding) = check_scenario_size(path, step_count, authored_lines) {
            findings.push(finding);
        }
    }
    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    fn collect_scenario_compile_findings(
        scenarios: &[String],
        files: &[String],
        mut read_file: impl FnMut(&str) -> Option<String>,
    ) -> Vec<RawFinding> {
        use pdd_core::discovery::{
            discover_project_with_files,
            story_plan::{plan_for_lint, PlanOptions},
        };
        let dir = tempfile::tempdir().unwrap();
        for path in files {
            if let Some(text) = read_file(path) {
                let absolute = dir.path().join(path);
                std::fs::create_dir_all(absolute.parent().unwrap()).unwrap();
                std::fs::write(absolute, text).unwrap();
            }
        }
        let found = discover_project_with_files(dir.path(), Some(files), true).unwrap();
        let selected: Vec<_> = found
            .tests()
            .iter()
            .filter(|test| scenarios.iter().any(|path| path == test.path()))
            .collect();
        let plan = plan_for_lint(
            &found,
            &selected,
            PlanOptions {
                include_documents: true,
                ..PlanOptions::default()
            },
        );
        assert_eq!(plan.files.len(), scenarios.len());
        plan.files
            .values()
            .flat_map(|file| {
                let mut findings =
                    collect_planned_scenario_findings(file, found.visible_set(), &mut read_file);
                for problem in file
                    .inspection
                    .refusals()
                    .iter()
                    .filter(|p| p.code() == "invalid-check")
                {
                    findings.push(RawFinding::new(
                        file.test.path(),
                        1,
                        10,
                        problem.code(),
                        "scenario",
                        "error",
                        problem.message(),
                        None,
                    ));
                }
                findings
            })
            .collect()
    }

    #[test]
    fn nested_short_json_compiles_with_inferred_story_path() {
        let short_json = r#"{
            "entry_path": "prompts/app.prompt.md",
            "steps": [
                { "id": "s1", "op": "run", "input": {}, "checks": [["AC1", "result", "/ok", "=", true]] }
            ]
        }"#;
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let findings = collect_scenario_compile_findings(
            &["pkg/tests/flow.json".to_string()],
            &[
                "pkg/tests/flow.json".to_string(),
                "pkg/user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "pkg/tests/flow.json" => Some(short_json.to_string()),
                "pkg/user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            findings.is_empty(),
            "nested Short JSON can infer its Story path: {findings:?}"
        );
    }

    #[test]
    fn nested_short_json_with_explicit_story_path_passes() {
        let short_json = r#"{
            "story_path": "pkg/user_stories/flow.md",
            "entry_path": "prompts/app.prompt.md",
            "steps": [
                { "id": "s1", "op": "run", "input": {}, "checks": [["AC1", "result", "/ok", "=", true]] }
            ]
        }"#;
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let findings = collect_scenario_compile_findings(
            &["pkg/tests/flow.json".to_string()],
            &[
                "pkg/tests/flow.json".to_string(),
                "pkg/user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "pkg/tests/flow.json" => Some(short_json.to_string()),
                "pkg/user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            !findings.iter().any(|f| f.code == "pdd-no-story"),
            "unexpected pdd-no-story when story_path is set: {findings:?}"
        );
    }

    #[test]
    fn html_count_validates_single_element_tag_prefix_selectors() {
        let story_md = "# Board\n\n## Acceptance criteria\n\n1. Shows cards.\n";
        let ok_json = r#"{
            "entry_path": "prompts/board.prompt.md",
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {"state": {}},
                "checks": {
                    "1": [
                        ["html_count", "button", "=", 2],
                        ["html_count", "div.card", ">=", 1],
                        ["html_count", "span#score", "=", 1],
                        ["html_count", "div[data-cell=a1]", "=", 1]
                    ]
                }
            }]
        }"#;
        let ok_findings = collect_scenario_compile_findings(
            &["tests/board.json".to_string()],
            &[
                "tests/board.json".to_string(),
                "user_stories/board.md".to_string(),
            ],
            |p| match p {
                "tests/board.json" => Some(ok_json.to_string()),
                "user_stories/board.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(ok_findings.is_empty(), "{ok_findings:?}");

        for bad_sel in [".card", "#score", "ul > li", "div#board .cell"] {
            let bad_json = format!(
                r#"{{
                    "entry_path": "prompts/board.prompt.md",
                    "steps": [{{
                        "id": "open",
                        "op": "render",
                        "input": {{"state": {{}}}},
                        "checks": {{ "1": [["html_count", "{bad_sel}", "=", 2]] }}
                    }}]
                }}"#
            );
            let bad_findings = collect_scenario_compile_findings(
                &["tests/board.json".to_string()],
                &[
                    "tests/board.json".to_string(),
                    "user_stories/board.md".to_string(),
                ],
                |p| match p {
                    "tests/board.json" => Some(bad_json.clone()),
                    "user_stories/board.md" => Some(story_md.to_string()),
                    _ => None,
                },
            );
            assert!(
                bad_findings
                    .iter()
                    .any(|f| f.code == "invalid-check" && f.detail.contains("HTML selector")),
                "selector {bad_sel:?} must be rejected: {bad_findings:?}"
            );
        }
    }

    #[test]
    fn seed_path_under_fixtures_is_accepted_when_file_exists_on_disk() {
        let story_md = "# Flow\n\n## Acceptance criteria\n\n1. Runs cleanly.\n";
        let short_json = r#"{
            "entry_path": "prompts/app.prompt.md",
            "initial_world": {"$seed": "fixtures/seed-world.json"},
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {"1": [["result", "/ok", "=", true]]}
            }]
        }"#;
        // Notice `fixtures/seed-world.json` is intentionally NOT in scoped_files (visible_set),
        // mirroring real repo scans where fixture dirs are excluded from lint scope.
        let findings = collect_scenario_compile_findings(
            &["tests/flow.json".to_string()],
            &[
                "tests/flow.json".to_string(),
                "user_stories/flow.md".to_string(),
                "docs/设计.md".to_string(),
            ],
            |p| match p {
                "tests/flow.json" => Some(short_json.to_string()),
                "user_stories/flow.md" => Some(story_md.to_string()),
                "fixtures/seed-world.json" => Some("{\"kv\":{}}".to_string()),
                _ => None,
            },
        );
        assert!(
            findings.is_empty(),
            "existing fixtures/$seed must not trigger seed-file-missing: {findings:?}"
        );

        // Missing fixture seed still triggers seed-file-missing.
        let missing = collect_scenario_compile_findings(
            &["tests/flow.json".to_string()],
            &[
                "tests/flow.json".to_string(),
                "user_stories/flow.md".to_string(),
            ],
            |p| match p {
                "tests/flow.json" => Some(short_json.to_string()),
                "user_stories/flow.md" => Some(story_md.to_string()),
                _ => None,
            },
        );
        assert!(
            missing.iter().any(|f| f.code == "seed-file-missing"),
            "missing fixtures/$seed must report seed-file-missing: {missing:?}"
        );
    }
    #[test]
    fn svg_tag_in_html_selector_errors_for_text_and_tspan_without_double_reporting_conflicts() {
        let story_md = "# Board\n\n## Acceptance criteria\n\n1. Shows status.\n";
        let prompt_undeclared = "# Board\n\nShows status.\n";
        let bad_json = r#"{
            "entry_path": "prompts/board.prompt.md",
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {"state": {}},
                "checks": {
                    "1": [
                        ["html_text", "text#status", "=", "Ready"],
                        ["html_exists", "tspan.label"]
                    ]
                }
            }]
        }"#;
        let findings = collect_scenario_compile_findings(
            &["tests/board.json".to_string()],
            &[
                "tests/board.json".to_string(),
                "user_stories/board.md".to_string(),
                "prompts/board.prompt.md".to_string(),
            ],
            |p| match p {
                "tests/board.json" => Some(bad_json.to_string()),
                "user_stories/board.md" => Some(story_md.to_string()),
                "prompts/board.prompt.md" => Some(prompt_undeclared.to_string()),
                _ => None,
            },
        );
        let svg_hits: Vec<_> = findings
            .iter()
            .filter(|f| f.code == CODE_SVG_TAG_IN_HTML_SELECTOR)
            .collect();
        assert_eq!(svg_hits.len(), 2, "expected 2 svg-tag errors: {findings:?}");
        assert!(svg_hits.iter().all(|f| f.default_severity == "error"));

        // When prompt declares p#status, selector-tag-conflict fires and svg-tag-in-html-selector does not double-report.
        let prompt_declared =
            "# Board\n\n<details>\n\n## Controls\n\nDisplay-only: `p#status`.\n\n</details>\n";
        let conflict_json = r#"{
            "entry_path": "prompts/board.prompt.md",
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {"state": {}},
                "checks": { "1": [["html_text", "text#status", "=", "Ready"]] }
            }]
        }"#;
        let conflict_findings = collect_scenario_compile_findings(
            &["tests/board.json".to_string()],
            &[
                "tests/board.json".to_string(),
                "user_stories/board.md".to_string(),
                "prompts/board.prompt.md".to_string(),
            ],
            |p| match p {
                "tests/board.json" => Some(conflict_json.to_string()),
                "user_stories/board.md" => Some(story_md.to_string()),
                "prompts/board.prompt.md" => Some(prompt_declared.to_string()),
                _ => None,
            },
        );
        assert!(conflict_findings
            .iter()
            .any(|f| f.code == "selector-tag-conflict"));
        assert!(!conflict_findings
            .iter()
            .any(|f| f.code == CODE_SVG_TAG_IN_HTML_SELECTOR));

        // Explicit lint_suppress silences svg-tag-in-html-selector.
        let suppressed_json = r#"{
            "entry_path": "prompts/board.prompt.md",
            "lint_suppress": ["svg-tag-in-html-selector"],
            "steps": [{
                "id": "open",
                "op": "render",
                "input": {"state": {}},
                "checks": { "1": [["html_text", "text#status", "=", "Ready"]] }
            }]
        }"#;
        let suppressed_findings = collect_scenario_compile_findings(
            &["tests/board.json".to_string()],
            &[
                "tests/board.json".to_string(),
                "user_stories/board.md".to_string(),
                "prompts/board.prompt.md".to_string(),
            ],
            |p| match p {
                "tests/board.json" => Some(suppressed_json.to_string()),
                "user_stories/board.md" => Some(story_md.to_string()),
                "prompts/board.prompt.md" => Some(prompt_undeclared.to_string()),
                _ => None,
            },
        );
        assert!(!suppressed_findings
            .iter()
            .any(|f| f.code == CODE_SVG_TAG_IN_HTML_SELECTOR));
    }

    #[test]
    fn large_story_closure_warns_above_six_prompts_and_honors_pdd_boundary() {
        let story_unbounded = "# Flow\n\n## Acceptance criteria\n\n1. Runs flow.\n";
        let story_bounded = "# Flow\n\n```pdd-boundary\nprompts/hub.prompt.md\nprompts/p1.prompt.md\n```\n\n## Acceptance criteria\n\n1. Runs flow.\n";
        let hub_md = "# Hub\n\n<details>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `exec` | `{}` | `{ ok: bool }` | — | `p1.run`, `p2.run`, `p3.run`, `p4.run`, `p5.run`, `p6.run` |\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n## Dependencies\n\n- [P1](p1.prompt.md)\n- [P2](p2.prompt.md)\n- [P3](p3.prompt.md)\n- [P4](p4.prompt.md)\n- [P5](p5.prompt.md)\n- [P6](p6.prompt.md)\n\n</details>\n";
        let sc_json = r#"{
            "entry_path": "prompts/hub.prompt.md",
            "steps": [{
                "id": "run",
                "op": "exec",
                "input": {},
                "checks": { "1": [["result", "/ok", "=", true]] }
            }]
        }"#;
        let files = vec![
            "tests/flow.json".to_string(),
            "user_stories/flow.md".to_string(),
            "prompts/hub.prompt.md".to_string(),
            "prompts/p1.prompt.md".to_string(),
            "prompts/p2.prompt.md".to_string(),
            "prompts/p3.prompt.md".to_string(),
            "prompts/p4.prompt.md".to_string(),
            "prompts/p5.prompt.md".to_string(),
            "prompts/p6.prompt.md".to_string(),
        ];
        let unbounded_findings = collect_scenario_compile_findings(
            &["tests/flow.json".to_string()],
            &files,
            |p| match p {
                "tests/flow.json" => Some(sc_json.to_string()),
                "user_stories/flow.md" => Some(story_unbounded.to_string()),
                "prompts/hub.prompt.md" => Some(hub_md.to_string()),
                _ => Some("# Leaf\n".to_string()),
            },
        );
        let closure_warns: Vec<_> = unbounded_findings
            .iter()
            .filter(|f| f.code == CODE_LARGE_STORY_CLOSURE)
            .collect();
        assert_eq!(
            closure_warns.len(),
            1,
            "expected 1 large-story-closure warn: {unbounded_findings:?}"
        );
        assert_eq!(closure_warns[0].default_severity, "warn");
        assert!(closure_warns[0].detail.contains("7 prompts"));

        let bounded_findings = collect_scenario_compile_findings(
            &["tests/flow.json".to_string()],
            &files,
            |p| match p {
                "tests/flow.json" => Some(sc_json.to_string()),
                "user_stories/flow.md" => Some(story_bounded.to_string()),
                "prompts/hub.prompt.md" => Some(hub_md.to_string()),
                _ => Some("# Leaf\n".to_string()),
            },
        );
        assert!(
            !bounded_findings
                .iter()
                .any(|f| f.code == CODE_LARGE_STORY_CLOSURE),
            "pdd-boundary should narrow closure and suppress warning: {bounded_findings:?}"
        );
    }
}

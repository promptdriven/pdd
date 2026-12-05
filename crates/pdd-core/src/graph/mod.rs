// Prompt: prompts/cli/arch-graph.prompt.md

//! Pure builder for `pdd.arch-graph.v1`. It reads only the facts in
//! [`GraphSources`]; the repository loader lives in `pdd-product`.

use crate::discovery::contract_sections::MarkdownSections;
use crate::discovery::markdown_refs::{
    contract_alias_references, markdown_context_references_with_skips, markdown_section_references,
    plain_prose_section_calls,
};
use crate::discovery::preflight::parse_plain_markdown_calls;
use crate::discovery::{is_story_path, is_test_folder_json, match_tests};
use crate::markdown::strip_markdown_link_targets_linear;
use crate::prompt_meta::{
    extract_runtime_interface_objects, is_native_only_prompt, scan_markdown_lines_and_fences,
    strip_frontmatter_preserving_lines,
};
use pdd_infra::path::{join_posix, posix_basename, posix_dirname};
use pdd_infra::test_paths::is_pdd_scenario_document;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashSet};

pub mod draw;

pub const ARCH_GRAPH_SCHEMA: &str = "pdd.arch-graph.v1";

const SUMMARY_MAX_CHARS: usize = 240;
const WORLD_PATH: &str = "contracts/world.md";
const PLAN_PATH: &str = "product/plan.md";

/// Facts already read from a repository. `derive_arch_graph` does no I/O.
#[derive(Debug, Clone, Default)]
pub struct GraphSources {
    /// Git-visible repo-relative paths.
    pub files: Vec<String>,
    /// Text of the files the builder reads (prompts, Markdown, scenario JSON).
    pub texts: BTreeMap<String, String>,
    /// Owned file -> owning prompt paths, from explicit headers and bindings.
    pub owners: BTreeMap<String, Vec<String>>,
    pub parts: Vec<GraphPart>,
    pub boundaries: Vec<BoundaryRow>,
    pub world_writers: Vec<WorldWriterRow>,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct GraphPart {
    pub name: String,
    pub folder: String,
    pub description: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRow {
    pub from: String,
    pub to: String,
    pub what_crosses: String,
    pub contract: String,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorldWriterRow {
    pub key: String,
    pub writer: String,
    pub holds: String,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct GraphLink {
    pub path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub anchor: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GraphNode {
    pub id: String,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub part: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub display_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub summary: Option<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub native_only: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GraphEdge {
    pub from: String,
    pub to: String,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub anchor: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub operations: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GraphBoundary {
    pub from: String,
    pub to: String,
    pub what_crosses: String,
    pub contract: String,
    pub line: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub contract_links: Vec<GraphLink>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GraphWorldWriter {
    pub key: String,
    pub writer: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub part: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub records: Vec<GraphLink>,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ArchGraph {
    pub schema: &'static str,
    pub nodes: Vec<GraphNode>,
    pub edges: Vec<GraphEdge>,
    pub parts: Vec<GraphPart>,
    pub boundaries: Vec<GraphBoundary>,
    pub world_writers: Vec<GraphWorldWriter>,
    pub architecture_docs: Vec<String>,
    pub warnings: Vec<String>,
}

impl ArchGraph {
    /// Pretty JSON with one final newline.
    pub fn to_json(&self) -> String {
        let mut out = serde_json::to_string_pretty(self).unwrap_or_else(|_| "{}".to_string());
        out.push('\n');
        out
    }
}

type EdgeKey = (String, String, &'static str, Option<String>);

#[derive(Default)]
struct Builder {
    nodes: BTreeMap<String, GraphNode>,
    edges: BTreeMap<EdgeKey, BTreeSet<String>>,
}

impl Builder {
    fn node(&mut self, id: &str, kind: &'static str) {
        self.nodes
            .entry(id.to_string())
            .or_insert_with(|| GraphNode {
                id: id.to_string(),
                kind,
                part: None,
                display_name: None,
                title: None,
                summary: None,
                native_only: false,
            });
    }

    fn kind_of(&self, id: &str) -> Option<&'static str> {
        self.nodes.get(id).map(|n| n.kind)
    }

    fn edge(&mut self, from: &str, to: &str, kind: &'static str, anchor: Option<String>) {
        if !self.nodes.contains_key(from) || !self.nodes.contains_key(to) {
            return;
        }
        self.edges
            .entry((from.to_string(), to.to_string(), kind, anchor))
            .or_default();
    }

    fn add_operation(&mut self, from: &str, to: &str, op: &str) {
        for ((f, t, kind, _), ops) in self.edges.iter_mut() {
            if f == from && t == to && *kind == "depends_prompt" {
                ops.insert(op.to_string());
            }
        }
    }
}

fn has_ext(path: &str, ext: &str) -> bool {
    path.to_ascii_lowercase().ends_with(ext)
}

fn in_folder(path: &str, folder: &str) -> bool {
    let segments: Vec<&str> = path.split('/').collect();
    segments[..segments.len().saturating_sub(1)].contains(&folder)
}

fn is_app_map(path: &str) -> bool {
    posix_basename(path) == "app-map.json"
        || (has_ext(path, ".json")
            && path
                .split('/')
                .collect::<Vec<_>>()
                .windows(2)
                .any(|w| w == ["app", "maps"]))
}

fn display_name(path: &str) -> String {
    let base = posix_basename(path);
    base.strip_suffix(".prompt.md").unwrap_or(base).to_string()
}

fn trim_folder(folder: &str) -> &str {
    folder.trim().trim_matches('/')
}

fn part_for_path(parts: &[GraphPart], path: &str) -> Option<String> {
    parts
        .iter()
        .filter(|p| {
            let folder = trim_folder(&p.folder);
            !folder.is_empty()
                && path.starts_with(folder)
                && path.as_bytes().get(folder.len()) == Some(&b'/')
        })
        .max_by_key(|p| trim_folder(&p.folder).len())
        .map(|p| p.name.clone())
}

/// First `# ` heading and the first sentence of the paragraph after it.
fn title_and_summary(text: &str) -> (Option<String>, Option<String>) {
    let cleaned = strip_frontmatter_preserving_lines(text.strip_prefix('\u{feff}').unwrap_or(text));
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let lines = scan.prose_lines();
    let Some(title_idx) = lines.iter().position(|l| l.text().starts_with("# ")) else {
        return (None, None);
    };
    let title = Some(lines[title_idx].text()[2..].trim().to_string()).filter(|t| !t.is_empty());

    let mut paragraph: Vec<&str> = Vec::new();
    let mut prev_line = 0usize;
    for line in &lines[title_idx + 1..] {
        let text = line.text().trim();
        if paragraph.is_empty() {
            if text.is_empty() || starts_block(text) {
                continue;
            }
            if text.starts_with('#') {
                break;
            }
        } else if text.is_empty()
            || text.starts_with('#')
            || starts_block(text)
            || line.line_no() != prev_line + 1
        {
            break;
        }
        paragraph.push(text);
        prev_line = line.line_no();
    }
    if paragraph.is_empty() {
        return (title, None);
    }
    let joined = strip_markdown_link_targets_linear(&paragraph.join(" "));
    let joined = joined.split_whitespace().collect::<Vec<_>>().join(" ");
    let sentence = first_sentence(&joined);
    (title, Some(sentence).filter(|s| !s.is_empty()))
}

fn starts_block(text: &str) -> bool {
    text.starts_with(['|', '-', '*', '+', '>', '<', '!'])
        || text
            .split_once(['.', ')'])
            .is_some_and(|(n, _)| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

fn first_sentence(text: &str) -> String {
    let mut end = text.len();
    let bytes = text.as_bytes();
    for (i, b) in bytes.iter().enumerate() {
        if matches!(b, b'.' | b'!' | b'?') && bytes.get(i + 1).is_none_or(|n| *n == b' ') {
            end = i + 1;
            break;
        }
    }
    let sentence = &text[..end];
    if sentence.chars().count() <= SUMMARY_MAX_CHARS {
        return sentence.to_string();
    }
    sentence.chars().take(SUMMARY_MAX_CHARS).collect()
}

fn project_prefix(path: &str) -> String {
    let segments: Vec<&str> = path.split('/').collect();
    match segments.iter().rposition(|s| *s == "tests" || *s == "test") {
        Some(idx) if idx > 0 => format!("{}/", segments[..idx].join("/")),
        _ => String::new(),
    }
}

fn cell_links(cell: &str, from: &str, visible: &HashSet<String>) -> Vec<GraphLink> {
    let mut links: BTreeSet<GraphLink> = BTreeSet::new();
    for (path, anchor) in markdown_section_references(cell, from, visible)
        .into_iter()
        .chain(contract_alias_references(cell, from, visible))
    {
        if path != from {
            links.insert(GraphLink { path, anchor });
        }
    }
    for token in cell.split(|c: char| c.is_whitespace() || c == ',') {
        let token = token.trim_matches(|c: char| matches!(c, '`' | '(' | ')' | '.' | ';' | ':'));
        let (path, anchor) = match token.split_once('#') {
            Some((p, a)) => (p, Some(a.to_string()).filter(|a| !a.is_empty())),
            None => (token, None),
        };
        if !path.is_empty() && visible.contains(path) && !links.iter().any(|l| l.path == path) {
            links.insert(GraphLink {
                path: path.to_string(),
                anchor,
            });
        }
    }
    links.into_iter().collect()
}

/// Match a call target (stem, repo path, or path relative to the caller) to a linked prompt.
fn call_target_matches(target: &str, prompt_path: &str, linked: &str) -> bool {
    let target = target.trim();
    if target.is_empty() {
        return false;
    }
    let relative = join_posix(posix_dirname(prompt_path), target);
    [target.trim_start_matches("./").to_string(), relative]
        .iter()
        .any(|t| t == linked || format!("{t}.prompt.md") == linked)
        || target == display_name(linked)
}

/// Build `pdd.arch-graph.v1` from facts already read. Pure and deterministic.
pub fn derive_arch_graph(src: &GraphSources) -> ArchGraph {
    let files: BTreeSet<&str> = src.files.iter().map(String::as_str).collect();
    let visible: HashSet<String> = src.files.iter().cloned().collect();
    let mut parts = src.parts.clone();
    parts.sort();
    let mut b = Builder::default();
    let text = |p: &str| src.texts.get(p).map(String::as_str);

    // Architecture docs: listed by path only.
    let mut arch_docs: BTreeMap<String, Option<String>> = BTreeMap::new();
    if files.contains("product/architecture.md") {
        arch_docs.insert("product/architecture.md".to_string(), None);
    }
    for part in &parts {
        for dir in [trim_folder(&part.folder), part.name.as_str()] {
            let candidate = format!("{dir}/architecture.md");
            if !dir.is_empty() && files.contains(candidate.as_str()) {
                arch_docs
                    .entry(candidate)
                    .or_insert_with(|| Some(part.name.clone()));
            }
        }
    }

    // File nodes, in precedence order.
    for &path in &files {
        let kind = if path.ends_with(".prompt.md") {
            "prompt"
        } else if is_story_path(path) {
            "story"
        } else if arch_docs.contains_key(path) {
            "architecture_doc"
        } else if is_test_folder_json(path) {
            let is_scenario = text(path)
                .and_then(|t| serde_json::from_str::<Value>(t).ok())
                .is_some_and(|v| is_pdd_scenario_document(&v));
            if !is_scenario {
                continue;
            }
            "scenario"
        } else if is_app_map(path) {
            "app_map"
        } else if in_folder(path, "contracts") && (has_ext(path, ".md") || has_ext(path, ".json")) {
            "contract"
        } else if has_ext(path, ".ui.svg") {
            "drawing"
        } else {
            continue;
        };
        b.node(path, kind);
    }
    for (path, part) in &arch_docs {
        if let Some(node) = b.nodes.get_mut(path) {
            node.part = part.clone();
        }
    }
    let prompt_ids: BTreeSet<String> = b
        .nodes
        .values()
        .filter(|n| n.kind == "prompt")
        .map(|n| n.id.clone())
        .collect();
    // Prompt edges.
    for prompt in &prompt_ids {
        let Some(body) = text(prompt) else {
            continue;
        };
        if is_native_only_prompt(body) {
            if let Some(node) = b.nodes.get_mut(prompt) {
                node.native_only = true;
            }
        }
        let mut refs = markdown_context_references_with_skips(body, prompt, &visible, |_| {});
        refs.extend(contract_alias_references(body, prompt, &visible));
        for (target, anchor) in refs {
            if &target == prompt {
                continue;
            }
            if target.ends_with(".prompt.md") {
                b.edge(prompt, &target, "depends_prompt", anchor);
            } else if has_ext(&target, ".svg") {
                b.node(&target, "drawing");
                b.edge(prompt, &target, "uses_drawing", anchor);
            } else if has_ext(&target, ".md") || has_ext(&target, ".json") {
                match b.kind_of(&target) {
                    None => b.node(&target, "contract"),
                    Some("contract") => {}
                    Some(_) => continue,
                }
                b.edge(prompt, &target, "uses_contract", anchor);
            }
        }
        let mut ops: Vec<(String, String)> = Vec::new();
        for call in plain_prose_section_calls(body, prompt, &visible) {
            if !call.from_dependencies {
                b.edge(prompt, &call.target, "depends_prompt", None);
            }
            if let Some(op) = call.target_operation {
                ops.push((call.target, op));
            }
        }
        let linked: Vec<String> = b
            .edges
            .keys()
            .filter(|(f, _, k, _)| f == prompt && *k == "depends_prompt")
            .map(|(_, t, _, _)| t.clone())
            .collect();
        for call in parse_plain_markdown_calls(body) {
            if !call.valid {
                continue;
            }
            for target in linked
                .iter()
                .filter(|t| call_target_matches(&call.module, prompt, t))
            {
                ops.push((target.clone(), call.operation.clone()));
            }
        }
        for iface in extract_runtime_interface_objects(body) {
            let Some(calls) = iface.get("calls").and_then(Value::as_array) else {
                continue;
            };
            for call in calls {
                let (Some(target), Some(op)) = (
                    call.get("target").and_then(Value::as_str),
                    call.get("target_operation").and_then(Value::as_str),
                ) else {
                    continue;
                };
                for linked_target in linked
                    .iter()
                    .filter(|t| call_target_matches(target, prompt, t))
                {
                    ops.push((linked_target.clone(), op.to_string()));
                }
            }
        }
        for (target, op) in ops {
            b.add_operation(prompt, &target, &op);
        }
    }

    // Owned files that are not already another kind become code nodes.
    for (path, owners) in &src.owners {
        if files.contains(path.as_str())
            && !path.ends_with(".prompt.md")
            && owners.iter().any(|o| prompt_ids.contains(o))
        {
            b.node(path, "code");
        }
    }

    // Ownership.
    for (path, owners) in &src.owners {
        if !b.nodes.contains_key(path) || path.ends_with(".prompt.md") {
            continue;
        }
        for owner in owners {
            b.edge(owner, path, "owns_code", None);
        }
    }

    // Scenarios and Stories.
    let story_paths: Vec<String> = b
        .nodes
        .values()
        .filter(|n| n.kind == "story")
        .map(|n| n.id.clone())
        .collect();
    let scenario_paths: Vec<String> = b
        .nodes
        .values()
        .filter(|n| n.kind == "scenario")
        .map(|n| n.id.clone())
        .collect();
    for scenario in &scenario_paths {
        let Some(doc) = text(scenario).and_then(|t| serde_json::from_str::<Value>(t).ok()) else {
            continue;
        };
        let prefix = project_prefix(scenario);
        let resolve = |value: Option<&Value>, kind: &str, b: &Builder| -> Option<String> {
            let raw = value?.as_str()?.trim().trim_start_matches("./");
            [raw.to_string(), format!("{prefix}{raw}")]
                .into_iter()
                .find(|p| b.kind_of(p) == Some(kind))
        };
        let steps = doc.get("steps").and_then(Value::as_array);
        let listed = doc.get("entry_paths").and_then(Value::as_array);
        let entries: Vec<Option<&Value>> = std::iter::once(doc.get("entry_path"))
            .chain(listed.into_iter().flatten().map(Some))
            .chain(steps.into_iter().flatten().map(|s| s.get("entry_path")))
            .collect();
        for entry in entries {
            if let Some(entry) = resolve(entry, "prompt", &b) {
                b.edge(&entry, scenario, "tests_scenario", None);
            }
        }
        if let Some(story) = resolve(doc.get("story_path"), "story", &b) {
            b.edge(scenario, &story, "verifies_story", None);
        }
    }
    let matched = match_tests(&story_paths, &src.files);
    for test in matched.tests() {
        for story in test
            .story_path()
            .into_iter()
            .chain(test.story_paths().iter().map(String::as_str))
        {
            if b.kind_of(test.path()) == Some("scenario") {
                b.edge(test.path(), story, "verifies_story", None);
            }
        }
    }

    // Product tables.
    let part_names: BTreeSet<&str> = parts.iter().map(|p| p.name.as_str()).collect();
    let mut boundaries: Vec<GraphBoundary> = src
        .boundaries
        .iter()
        .map(|row| GraphBoundary {
            from: row.from.clone(),
            to: row.to.clone(),
            what_crosses: row.what_crosses.clone(),
            contract: row.contract.clone(),
            line: row.line,
            contract_links: cell_links(&row.contract, PLAN_PATH, &visible),
        })
        .collect();
    boundaries.sort_by(|a, c| (a.line, &a.from, &a.to).cmp(&(c.line, &c.from, &c.to)));

    let mut world_writers: Vec<GraphWorldWriter> = src
        .world_writers
        .iter()
        .map(|row| {
            let first_word = row
                .writer
                .split(|c: char| c.is_whitespace() || c == '(' || c == ',')
                .next()
                .unwrap_or("");
            GraphWorldWriter {
                key: row.key.clone(),
                writer: row.writer.clone(),
                part: part_names
                    .contains(first_word)
                    .then(|| first_word.to_string()),
                records: cell_links(&row.holds, WORLD_PATH, &visible),
                line: row.line,
            }
        })
        .collect();
    world_writers.sort_by(|a, c| (&a.key, a.line).cmp(&(&c.key, c.line)));
    for writer in &world_writers {
        for record in &writer.records {
            if b.kind_of(&record.path) == Some("contract") {
                b.edge(
                    WORLD_PATH,
                    &record.path,
                    "world_writer",
                    record.anchor.clone(),
                );
            }
        }
    }

    // Contract sections named by uses_contract edges.
    let sections: BTreeSet<(String, String)> = b
        .edges
        .keys()
        .filter(|(_, _, kind, _)| *kind == "uses_contract")
        .filter_map(|(_, to, _, anchor)| anchor.clone().map(|a| (to.clone(), a)))
        .collect();
    for (contract, anchor) in sections {
        let id = format!("{contract}#{anchor}");
        b.node(&id, "contract_section");
        let heading = text(&contract).and_then(|t| {
            MarkdownSections::new(t)
                .extract(std::slice::from_ref(&anchor), false)
                .titles
                .into_iter()
                .next()
        });
        if let Some(node) = b.nodes.get_mut(&id) {
            node.title = heading.clone();
            node.display_name = heading;
        }
    }

    // Node details.
    let prompt_parts: BTreeMap<String, Option<String>> = prompt_ids
        .iter()
        .map(|p| (p.clone(), part_for_path(&parts, p)))
        .collect();
    let owners = &src.owners;
    for node in b.nodes.values_mut() {
        match node.kind {
            "prompt" | "contract" | "story" => {
                node.display_name = Some(display_name(&node.id));
                if node.kind == "prompt" {
                    node.part = prompt_parts.get(&node.id).cloned().flatten();
                }
                if has_ext(&node.id, ".md") {
                    if let Some(body) = src.texts.get(&node.id) {
                        let (title, summary) = title_and_summary(body);
                        node.title = title;
                        node.summary = summary;
                    }
                }
            }
            "contract_section" | "architecture_doc" => {}
            _ => {
                node.display_name = Some(display_name(&node.id));
            }
        }
        if node.kind == "code" {
            let owner_parts: BTreeSet<Option<String>> = owners
                .get(&node.id)
                .into_iter()
                .flatten()
                .filter(|o| prompt_parts.contains_key(*o))
                .map(|o| prompt_parts.get(o).cloned().flatten())
                .collect();
            if owner_parts.len() == 1 {
                node.part = owner_parts.into_iter().next().flatten();
            }
        }
    }

    let edges = b
        .edges
        .into_iter()
        .map(|((from, to, kind, anchor), ops)| GraphEdge {
            from,
            to,
            kind,
            anchor,
            operations: ops.into_iter().collect(),
        })
        .collect();
    let mut warnings = src.warnings.clone();
    warnings.sort();
    warnings.dedup();

    ArchGraph {
        schema: ARCH_GRAPH_SCHEMA,
        nodes: b.nodes.into_values().collect(),
        edges,
        parts,
        boundaries,
        world_writers,
        architecture_docs: arch_docs.into_keys().collect(),
        warnings,
    }
}

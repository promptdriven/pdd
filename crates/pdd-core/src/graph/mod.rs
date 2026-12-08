// Prompt: prompts/cli/arch-graph.prompt.md

//! One repo-wide graph (`pdd.arch-graph.v1`) of prompts, contracts, drawings, Stories, scenarios,
//! app maps and owned code (#3895). `derive_arch_graph` is pure: the caller lists the files and
//! reads them. The checked-in fixtures in `test/fixtures/arch-graph/` pin the exact JSON.

pub mod facts;
pub mod product;
mod run;

pub use run::run_arch_graph;

use crate::ownership::header_entries;
use crate::prompt_meta::{
    extract_relative_markdown_links, is_native_only_prompt, scan_markdown_lines_and_fences,
    strip_frontmatter_preserving_lines,
};
use facts::{
    extract_bound_modules, is_contract_doc_path, is_fixture_dir, is_lintable_story_path,
    scenario_prompt_refs,
};
use pdd_infra::path::{
    is_canonical_repo_path, join_posix, normalize_posix_path, posix_basename, posix_dirname,
};
use pdd_infra::test_paths::is_test_scenario_json_path;
use product::{
    parse_boundaries, parse_parts, parse_world_writers, ArchBoundary, ArchPart, ArchWorldWriter,
    ARCHITECTURE_PATH, MAP_PATH, PLAN_PATH, WORLD_PATH,
};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

pub const ARCH_GRAPH_SCHEMA: &str = "pdd.arch-graph.v1";
const BINDINGS_PATH: &str = "pdd-bindings.json";
const MAX_JSON_DEPTH: usize = 12;

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ArchNode {
    pub id: String,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native_only: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub part: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub build_module: Option<String>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ArchEdge {
    pub from: String,
    pub to: String,
    pub kind: &'static str,
    #[serde(rename = "source_line", skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub anchor: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via: Option<Vec<String>>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ArchGraph {
    pub schema_version: &'static str,
    pub parts: Vec<ArchPart>,
    pub architecture_docs: Vec<String>,
    pub nodes: Vec<ArchNode>,
    pub edges: Vec<ArchEdge>,
    pub boundaries: Vec<ArchBoundary>,
    pub world_writers: Vec<ArchWorldWriter>,
}

/// Compare by UTF-16 code units, the same order as JavaScript's default string sort.
fn utf16_cmp(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

fn drawing_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)\.ui\.svg$").expect("re"))
}

fn app_map_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:app-map|[^/]+\.app-map)\.json$|(?:^|/)app/maps/[^/]+\.json$")
            .expect("re")
    })
}

fn is_skipped(path: &str) -> bool {
    path.starts_with(".pdd/") || is_fixture_dir(path)
}

fn classify(path: &str) -> Option<&'static str> {
    if path.ends_with(".prompt.md") {
        Some("prompt")
    } else if is_contract_doc_path(path) {
        Some("contract")
    } else if drawing_re().is_match(path) {
        Some("drawing")
    } else if is_lintable_story_path(path) {
        Some("story")
    } else if is_test_scenario_json_path(path) {
        Some("scenario")
    } else if app_map_re().is_match(path) {
        Some("app_map")
    } else {
        None
    }
}

/// A file that may carry a `// Prompt:` header: not Markdown, JSON or a drawing.
fn is_code_candidate(path: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let doc = RE.get_or_init(|| Regex::new(r"(?i)\.(?:md|json)$").expect("re"));
    !doc.is_match(path) && !drawing_re().is_match(path)
}

fn first_title(raw: &str) -> Option<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^ {0,3}#[ \t]+(.+?)(?:[ \t]+#+)?[ \t]*$").expect("re"));
    let scan = scan_markdown_lines_and_fences(&strip_frontmatter_preserving_lines(raw));
    for line in scan.prose_lines() {
        if let Some(cap) = re.captures(line.text()) {
            let title = cap[1].trim();
            return if title.is_empty() {
                None
            } else {
                Some(title.to_string())
            };
        }
    }
    None
}

/// A build manifest marks the root of a physical build module (`build_module` on code nodes).
fn is_build_manifest(name: &str) -> bool {
    matches!(
        name,
        "build.gradle"
            | "build.gradle.kts"
            | "Cargo.toml"
            | "package.json"
            | "pyproject.toml"
            | "go.mod"
    )
}

fn strip_dot_slash(value: &str) -> &str {
    value.strip_prefix("./").unwrap_or(value)
}

/// Every string in an app map that resolves to a known file, tried as written and then
/// relative to the app map.
fn app_map_refs(doc: &Value, app_map_path: &str, files: &HashSet<String>) -> BTreeSet<String> {
    static URL_RE: OnceLock<Regex> = OnceLock::new();
    let url_re = URL_RE.get_or_init(|| Regex::new(r"(?i)^(?:[a-z][a-z\d+.-]*:|//)").expect("re"));
    let base_dir = posix_dirname(app_map_path);
    let mut found = BTreeSet::new();
    let resolve = |value: &str| -> Option<String> {
        let no_hash = value.split('#').next().unwrap_or("");
        let no_query = no_hash.split('?').next().unwrap_or("");
        let cleaned = strip_dot_slash(no_query.trim());
        if cleaned.is_empty() || url_re.is_match(cleaned) {
            return None;
        }
        let mut candidates = vec![normalize_posix_path(cleaned)];
        if base_dir != "." {
            candidates.push(join_posix(base_dir, cleaned));
        }
        candidates
            .into_iter()
            .find(|c| is_canonical_repo_path(c) && files.contains(c))
    };
    fn visit(
        value: &Value,
        depth: usize,
        resolve: &dyn Fn(&str) -> Option<String>,
        found: &mut BTreeSet<String>,
    ) {
        if depth > MAX_JSON_DEPTH {
            return;
        }
        match value {
            Value::String(s) => {
                if let Some(hit) = resolve(s) {
                    found.insert(hit);
                }
            }
            Value::Array(items) => {
                for item in items {
                    visit(item, depth + 1, resolve, found);
                }
            }
            Value::Object(map) => {
                for item in map.values() {
                    visit(item, depth + 1, resolve, found);
                }
            }
            _ => {}
        }
    }
    visit(doc, 0, &resolve, &mut found);
    found
}

/// The Story a scenario belongs to: its `story_path`, or the one Story whose file name matches
/// the scenario's name.
fn scenario_story(
    doc: &Value,
    scenario_path: &str,
    stories_by_stem: &HashMap<String, Vec<String>>,
) -> Option<String> {
    if let Some(story) = doc.get("story_path").and_then(Value::as_str) {
        let trimmed = story.trim();
        if !trimmed.is_empty() {
            return Some(strip_dot_slash(trimmed).to_string());
        }
    }
    let name = posix_basename(scenario_path);
    let base = name.strip_suffix(".json").unwrap_or(name);
    let mut owners: Vec<&str> = Vec::new();
    if stories_by_stem.contains_key(base) {
        owners.push(base);
    }
    let mut end = base.len();
    while let Some(at) = base[..end].rfind('.') {
        if at == 0 {
            break;
        }
        if stories_by_stem.contains_key(&base[..at]) {
            owners.push(&base[..at]);
        }
        end = at;
    }
    if owners.len() != 1 {
        return None;
    }
    match stories_by_stem.get(owners[0]) {
        Some(paths) if paths.len() == 1 => Some(paths[0].clone()),
        _ => None,
    }
}

type EdgeKey = (String, String, &'static str, Option<String>);

/// Build the graph from the file list and two read functions. Pure: it reads nothing else.
pub fn derive_arch_graph(
    files: &[String],
    read: &dyn Fn(&str) -> Option<String>,
    read_head: &dyn Fn(&str) -> Option<String>,
) -> ArchGraph {
    let mut paths: Vec<String> = files
        .iter()
        .filter(|p| is_canonical_repo_path(p) && !is_skipped(p))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    paths.sort_by(|a, b| utf16_cmp(a, b));
    let file_set: HashSet<String> = paths.iter().cloned().collect();
    let mut kinds: HashMap<String, &'static str> = HashMap::new();
    for path in &paths {
        if let Some(kind) = classify(path) {
            kinds.insert(path.clone(), kind);
        }
    }

    let mut texts: HashMap<String, Option<String>> = HashMap::new();
    let mut text = |path: &str| -> Option<String> {
        texts
            .entry(path.to_string())
            .or_insert_with(|| read(path))
            .clone()
    };

    let mut edges: HashMap<EdgeKey, ArchEdge> = HashMap::new();
    let add_edge = |edges: &mut HashMap<EdgeKey, ArchEdge>, edge: ArchEdge| {
        let key = (
            edge.from.clone(),
            edge.to.clone(),
            edge.kind,
            edge.anchor.clone(),
        );
        match edges.get_mut(&key) {
            None => {
                edges.insert(key, edge);
            }
            Some(old) => {
                if let Some(line) = edge.line {
                    if old.line.is_none_or(|l| line < l) {
                        old.line = Some(line);
                    }
                }
            }
        }
    };

    // Code ownership first: owned code files become nodes.
    let mut owners: Vec<(String, String, BTreeSet<&'static str>)> = Vec::new();
    let mut owner_index: HashMap<(String, String), usize> = HashMap::new();
    let mut own = |prompt: &str, code: &str, via: &'static str| {
        if kinds.get(prompt) != Some(&"prompt")
            || !file_set.contains(code)
            || kinds.contains_key(code)
            || is_skipped(code)
        {
            return;
        }
        let key = (prompt.to_string(), code.to_string());
        let idx = *owner_index.entry(key).or_insert_with(|| {
            owners.push((prompt.to_string(), code.to_string(), BTreeSet::new()));
            owners.len() - 1
        });
        owners[idx].2.insert(via);
    };
    if file_set.contains(BINDINGS_PATH) {
        let raw = text(BINDINGS_PATH).unwrap_or_default();
        for entry in extract_bound_modules(Some(&raw)) {
            if !entry.prompt().is_empty() {
                own(entry.prompt(), entry.module(), "bindings");
            }
        }
    }
    for path in &paths {
        if kinds.contains_key(path) || !is_code_candidate(path) {
            continue;
        }
        let Some(head) = read_head(path).filter(|h| !h.is_empty()) else {
            continue;
        };
        for entry in header_entries(&head) {
            own(entry.prompt(), path, "header");
        }
    }
    let mut code_owners: HashMap<String, Vec<String>> = HashMap::new();
    for (prompt, code, via) in owners {
        kinds.insert(code.clone(), "code");
        code_owners
            .entry(code.clone())
            .or_default()
            .push(prompt.clone());
        let mut via: Vec<String> = via.into_iter().map(str::to_string).collect();
        via.sort_by(|a, b| utf16_cmp(a, b));
        edges.insert(
            (prompt.clone(), code.clone(), "owns_code", None),
            ArchEdge {
                from: prompt,
                to: code,
                kind: "owns_code",
                line: None,
                anchor: None,
                via: Some(via),
            },
        );
    }

    let mut stories_by_stem: HashMap<String, Vec<String>> = HashMap::new();
    let mut story_paths: Vec<&String> = kinds
        .iter()
        .filter(|(_, k)| **k == "story")
        .map(|(p, _)| p)
        .collect();
    story_paths.sort_by(|a, b| utf16_cmp(a, b));
    for path in story_paths {
        let base = posix_basename(path);
        let cut = base.len().saturating_sub(3);
        let stem = if base.len() >= 3
            && base.is_char_boundary(cut)
            && base[cut..].eq_ignore_ascii_case(".md")
        {
            &base[..cut]
        } else {
            base
        };
        stories_by_stem
            .entry(stem.to_string())
            .or_default()
            .push(path.clone());
    }

    // Multi-part facts. A single-app repo has none of these files, so all three stay empty.
    let parts = if file_set.contains(MAP_PATH) {
        text(MAP_PATH).map(|t| parse_parts(&t)).unwrap_or_default()
    } else {
        Vec::new()
    };
    let boundaries = if file_set.contains(PLAN_PATH) {
        text(PLAN_PATH)
            .map(|t| parse_boundaries(&t))
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    let architecture_docs = if file_set.contains(ARCHITECTURE_PATH) {
        vec![ARCHITECTURE_PATH.to_string()]
    } else {
        Vec::new()
    };
    let folder_part = |path: &str| -> Option<String> {
        parts
            .iter()
            .filter_map(|p| p.folder.as_deref().map(|f| (f, &p.id)))
            .filter(|(folder, _)| {
                path.strip_prefix(folder)
                    .is_some_and(|rest| rest.starts_with('/'))
            })
            .max_by_key(|(folder, _)| folder.len())
            .map(|(_, id)| id.clone())
    };
    let manifest_dirs: HashSet<&str> = paths
        .iter()
        .filter(|p| is_build_manifest(posix_basename(p)))
        .map(|p| posix_dirname(p))
        .collect();
    let build_module = |path: &str| -> Option<String> {
        let mut dir = posix_dirname(path);
        loop {
            if manifest_dirs.contains(dir) {
                return Some(dir.to_string());
            }
            if dir == "." {
                return None;
            }
            dir = posix_dirname(dir);
        }
    };

    let mut node_ids: Vec<String> = kinds.keys().cloned().collect();
    node_ids.sort_by(|a, b| utf16_cmp(a, b));
    let mut nodes = Vec::with_capacity(node_ids.len());
    let edge =
        |from: &str, to: &str, kind: &'static str, line: Option<usize>, anchor: Option<String>| {
            ArchEdge {
                from: from.to_string(),
                to: to.to_string(),
                kind,
                line,
                anchor,
                via: None,
            }
        };
    for path in &node_ids {
        let kind = kinds[path];
        let mut node = ArchNode {
            id: path.clone(),
            kind,
            title: None,
            native_only: None,
            part: None,
            build_module: None,
        };
        if kind == "code" {
            // A code file takes the part of the prompts that own it, never one guessed from its
            // folder. Owners in different parts leave it without one.
            let owner_parts: BTreeSet<Option<String>> = code_owners
                .get(path)
                .into_iter()
                .flatten()
                .map(|owner| folder_part(owner))
                .collect();
            if owner_parts.len() == 1 {
                node.part = owner_parts.into_iter().next().flatten();
            }
            node.build_module = build_module(path);
        } else {
            node.part = folder_part(path);
        }
        if matches!(kind, "prompt" | "contract" | "story") {
            let raw = text(path);
            node.title = raw.as_deref().and_then(first_title);
            if kind == "prompt" {
                node.native_only = Some(raw.as_deref().is_some_and(is_native_only_prompt));
            }
        }
        nodes.push(node);

        match kind {
            "prompt" => {
                let Some(raw) = text(path) else { continue };
                for link in extract_relative_markdown_links(&raw, path) {
                    if !link.is_canonical() || !file_set.contains(link.target()) {
                        continue;
                    }
                    let target_kind = kinds.get(link.target()).copied();
                    if link.in_dependencies() && target_kind == Some("prompt") {
                        add_edge(
                            &mut edges,
                            edge(
                                path,
                                link.target(),
                                "depends_prompt",
                                Some(link.line()),
                                None,
                            ),
                        );
                    } else if link.in_dependencies() && target_kind == Some("contract") {
                        let anchor = link.anchor().map(str::to_string);
                        add_edge(
                            &mut edges,
                            edge(
                                path,
                                link.target(),
                                "uses_contract",
                                Some(link.line()),
                                anchor,
                            ),
                        );
                    } else if target_kind == Some("drawing") {
                        add_edge(
                            &mut edges,
                            edge(path, link.target(), "uses_drawing", Some(link.line()), None),
                        );
                    }
                }
            }
            "scenario" => {
                let Some(doc) = text(path).and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
                else {
                    continue;
                };
                if !doc.is_object() {
                    continue;
                }
                for prompt in scenario_prompt_refs(&doc) {
                    if kinds.get(&prompt) == Some(&"prompt") {
                        add_edge(
                            &mut edges,
                            edge(path, &prompt, "tests_scenario", None, None),
                        );
                    }
                }
                if let Some(story) = scenario_story(&doc, path, &stories_by_stem) {
                    if kinds.get(&story) == Some(&"story") {
                        add_edge(&mut edges, edge(path, &story, "verifies_story", None, None));
                    }
                }
            }
            "app_map" => {
                let Some(doc) = text(path).and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
                else {
                    continue;
                };
                for target in app_map_refs(&doc, path, &file_set) {
                    if matches!(
                        kinds.get(&target).copied(),
                        Some("prompt" | "drawing" | "story")
                    ) {
                        add_edge(&mut edges, edge(path, &target, "maps", None, None));
                    }
                }
            }
            _ => {}
        }
    }

    // contracts/world.md: one world_writer edge from each prompt of the writing part (or from the
    // prompt the Writer cell names) to the world contract, with the key as the anchor.
    let mut world_writers = Vec::new();
    if kinds.get(WORLD_PATH) == Some(&"contract") {
        let rows = text(WORLD_PATH)
            .map(|t| parse_world_writers(&t))
            .unwrap_or_default();
        for row in rows {
            world_writers.push(ArchWorldWriter {
                key: row.key.clone(),
                writer: row.writer.clone(),
                source: WORLD_PATH,
                line: row.line,
            });
            let writer_path = normalize_posix_path(strip_dot_slash(&row.writer));
            let writers: Vec<&ArchNode> = nodes
                .iter()
                .filter(|n| n.kind == "prompt")
                .filter(|n| n.part.as_deref() == Some(row.writer.as_str()) || n.id == writer_path)
                .collect();
            for writer in writers {
                add_edge(
                    &mut edges,
                    edge(
                        &writer.id,
                        WORLD_PATH,
                        "world_writer",
                        Some(row.line),
                        Some(row.key.clone()),
                    ),
                );
            }
        }
    }

    let mut edges: Vec<ArchEdge> = edges.into_values().collect();
    edges.sort_by(|a, b| {
        utf16_cmp(&a.from, &b.from)
            .then_with(|| utf16_cmp(&a.to, &b.to))
            .then_with(|| utf16_cmp(a.kind, b.kind))
            .then_with(|| {
                utf16_cmp(
                    a.anchor.as_deref().unwrap_or(""),
                    b.anchor.as_deref().unwrap_or(""),
                )
            })
    });
    ArchGraph {
        schema_version: ARCH_GRAPH_SCHEMA,
        parts,
        architecture_docs,
        nodes,
        edges,
        boundaries,
        world_writers,
    }
}

/// The graph as pretty JSON with a trailing newline: the exact text the shared fixtures check.
pub fn format_arch_graph(graph: &ArchGraph) -> String {
    format!(
        "{}\n",
        serde_json::to_string_pretty(graph).expect("graph serializes")
    )
}

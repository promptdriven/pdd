// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Offline product boundary facts (#3897): `product-boundary-violation`,
//! `boundary-contract-one-sided` and `world-key-undeclared`. They read the same graph as
//! `pdd lint --graph`, built only from prompts, contracts and product files, and the existing
//! 4-column `product/plan.md ## Boundaries` table. They never parse prose or Mermaid.

use crate::rules::scope::is_contract_doc_path;
use crate::rules::RawFinding;
use pdd_core::graph::derive_arch_graph;
use pdd_core::graph::product::{parse_world_writers, MAP_PATH, PLAN_PATH, WORLD_PATH};
use pdd_core::markdown::{find_section_lines, is_separator_row, table_cells, SHARED_SURFACE_COLS};
use pdd_core::scenario::{compile_scenario, needs_scenario_compile};
use pdd_infra::path::{join_posix, posix_dirname};
use pdd_infra::redact::format_teaching_detail;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

/// Scenario binding actions that save data at their `world_pointer`. `port.write` is left out:
/// it records calls to a faked part or outside service, not saved world data.
const WORLD_WRITE_ACTIONS: &[&str] = &[
    "key-value.put",
    "collection.merge",
    "blob.write",
    "world.write",
    "sql.execute",
];

/// A boundary finding and the prompts it is about, for `--diff` and target filtering.
pub struct BoundaryFinding {
    pub raw: RawFinding,
    pub related_prompts: Vec<String>,
}

/// The files the boundary graph needs: no code file is ever read.
pub fn is_boundary_graph_input(path: &str) -> bool {
    path.ends_with(".prompt.md")
        || is_contract_doc_path(path)
        || path == MAP_PATH
        || path == PLAN_PATH
}

fn contract_paths(cell: &str) -> Vec<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"[A-Za-z0-9_][A-Za-z0-9_./-]*\.md").expect("re"));
    re.find_iter(cell)
        .map(|m| m.as_str().trim_start_matches("./").to_string())
        .filter(|p| p != WORLD_PATH && is_contract_doc_path(p))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// `## Runs` rows of `product/plan.md` that list other parts under `Shared surfaces`.
fn shared_surface_pairs(plan_text: &str) -> Vec<(String, Vec<String>)> {
    let Some(block) = find_section_lines(plan_text, "Runs", true) else {
        return Vec::new();
    };
    let rows: Vec<Vec<String>> = block
        .lines()
        .iter()
        .map(|l| l.text())
        .skip_while(|t| !t.trim_start().starts_with('|'))
        .take_while(|t| t.trim_start().starts_with('|'))
        .map(table_cells)
        .filter(|cells| !is_separator_row(cells))
        .collect();
    let Some(header) = rows.first() else {
        return Vec::new();
    };
    let find = |names: &[&str]| {
        header
            .iter()
            .position(|c| names.iter().any(|n| c.eq_ignore_ascii_case(n)))
    };
    let (Some(part_col), Some(shared_col)) = (find(&["Part"]), find(SHARED_SURFACE_COLS)) else {
        return Vec::new();
    };
    rows.iter()
        .skip(1)
        .filter_map(|row| {
            let part = row.get(part_col)?.trim().to_string();
            let shared = pdd_core::markdown::csv(row.get(shared_col)?);
            Some((part, shared))
        })
        .collect()
}

struct Parts {
    known: BTreeSet<String>,
}

impl Parts {
    /// Known parts named in a cell list: `all` and `*` mean every part; outside actors drop.
    fn expand(&self, names: &[String]) -> (BTreeSet<String>, bool) {
        let mut out = BTreeSet::new();
        let mut wildcard = false;
        for name in names {
            let name = name.trim();
            if name == "*" || name.eq_ignore_ascii_case("all") {
                wildcard = true;
                out.extend(self.known.iter().cloned());
            } else if self.known.contains(name) {
                out.insert(name.to_string());
            }
        }
        (out, wildcard)
    }
}

fn pair(a: &str, b: &str) -> (String, String) {
    if a <= b {
        (a.to_string(), b.to_string())
    } else {
        (b.to_string(), a.to_string())
    }
}

/// `product-boundary-violation` and `boundary-contract-one-sided`. `files` is the full lookup
/// list; `read` returns a file's text.
pub fn collect_product_boundary_findings(
    files: &[String],
    read: &dyn Fn(&str) -> Option<String>,
) -> Vec<BoundaryFinding> {
    let inputs: Vec<String> = files
        .iter()
        .filter(|p| is_boundary_graph_input(p))
        .cloned()
        .collect();
    let graph = derive_arch_graph(&inputs, read, &|_| None);
    let parts = Parts {
        known: graph.parts.iter().map(|p| p.id.clone()).collect(),
    };
    if parts.known.len() < 2 || graph.boundaries.is_empty() {
        return Vec::new();
    }
    let part_of: HashMap<&str, &str> = graph
        .nodes
        .iter()
        .filter(|n| n.kind == "prompt")
        .filter_map(|n| Some((n.id.as_str(), n.part.as_deref()?)))
        .filter(|(_, part)| parts.known.contains(*part))
        .collect();

    let mut allowed: HashSet<(String, String)> = HashSet::new();
    let mut contract_parts: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for row in &graph.boundaries {
        let (from, _) = parts.expand(&row.from);
        let (to, _) = parts.expand(&row.to);
        for f in &from {
            for t in to.iter().filter(|t| *t != f) {
                allowed.insert(pair(f, t));
            }
        }
        let sides: BTreeSet<String> = from.union(&to).cloned().collect();
        if sides.is_empty() {
            continue;
        }
        for contract in contract_paths(row.contract.as_deref().unwrap_or("")) {
            contract_parts
                .entry(contract)
                .or_default()
                .extend(sides.iter().cloned());
        }
    }
    let plan_text = read(PLAN_PATH).unwrap_or_default();
    for (part, shared) in shared_surface_pairs(&plan_text) {
        if !parts.known.contains(&part) {
            continue;
        }
        for other in parts.expand(&shared).0.iter().filter(|o| **o != part) {
            allowed.insert(pair(&part, other));
        }
    }

    // One finding per (prompt, target), at its first link line.
    let mut violations: BTreeMap<(String, String), (usize, String)> = BTreeMap::new();
    let mut contract_links: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    let mut prompt_deps: HashMap<&str, Vec<&str>> = HashMap::new();
    for edge in &graph.edges {
        let Some(&from_part) = part_of.get(edge.from.as_str()) else {
            continue;
        };
        let line = edge.line.unwrap_or(1);
        let detail = match edge.kind {
            "depends_prompt" => {
                prompt_deps
                    .entry(edge.from.as_str())
                    .or_default()
                    .push(edge.to.as_str());
                let Some(&to_part) = part_of.get(edge.to.as_str()) else {
                    continue;
                };
                if to_part == from_part || allowed.contains(&pair(from_part, to_part)) {
                    continue;
                }
                format_teaching_detail(
                    &format!(
                        "{} (part {from_part}) depends on {} (part {to_part}), but product/plan.md ## Boundaries has no row between {from_part} and {to_part}",
                        edge.from, edge.to
                    ),
                    &format!(
                        "Add a `| {from_part} | {to_part} | ... | ... |` row to product/plan.md ## Boundaries, or remove the link from {}:{line}",
                        edge.from
                    ),
                    "pdd lint",
                )
            }
            "uses_contract" => {
                contract_links
                    .entry(edge.to.as_str())
                    .or_default()
                    .insert(edge.from.as_str());
                let Some(sides) = contract_parts.get(&edge.to) else {
                    continue;
                };
                if sides.contains(from_part) {
                    continue;
                }
                format_teaching_detail(
                    &format!(
                        "{} (part {from_part}) links {}, but every product/plan.md ## Boundaries row that names this contract connects only {}",
                        edge.from,
                        edge.to,
                        sides.iter().cloned().collect::<Vec<_>>().join(", ")
                    ),
                    &format!(
                        "Add {from_part} to a ## Boundaries row for {} in product/plan.md, or remove the link from {}:{line}",
                        edge.to, edge.from
                    ),
                    "pdd lint",
                )
            }
            _ => continue,
        };
        let entry = violations
            .entry((edge.from.clone(), edge.to.clone()))
            .or_insert((line, detail.clone()));
        if line < entry.0 {
            *entry = (line, detail);
        }
    }
    let mut out: Vec<BoundaryFinding> = violations
        .into_iter()
        .map(|((from, _), (line, detail))| BoundaryFinding {
            raw: RawFinding::new(
                &from,
                line,
                4,
                "product-boundary-violation",
                "product boundary",
                "warn",
                detail,
                None,
            ),
            related_prompts: vec![from],
        })
        .collect();

    for row in &graph.boundaries {
        let (from, from_wild) = parts.expand(&row.from);
        let (to, to_wild) = parts.expand(&row.to);
        if from.is_empty() || to.is_empty() || from_wild || to_wild {
            continue;
        }
        for contract in contract_paths(row.contract.as_deref().unwrap_or("")) {
            let linked = contract_links.get(contract.as_str());
            let reaches = |prompt: &str| {
                linked.is_some_and(|l| {
                    l.contains(prompt)
                        || prompt_deps
                            .get(prompt)
                            .is_some_and(|deps| deps.iter().any(|d| l.contains(d)))
                })
            };
            // A side reaches the contract when one of its prompts links it, or links a prompt
            // that links it (a consumer may reach the contract through the provider's prompt).
            let side_links = |side: &BTreeSet<String>| {
                part_of
                    .iter()
                    .any(|(prompt, part)| side.contains(*part) && reaches(prompt))
            };
            let (from_links, to_links) = (side_links(&from), side_links(&to));
            if from_links == to_links {
                continue;
            }
            let (linking, missing) = if from_links {
                (&from, &to)
            } else {
                (&to, &from)
            };
            let names =
                |side: &BTreeSet<String>| side.iter().cloned().collect::<Vec<_>>().join(", ");
            let related: Vec<String> = part_of
                .iter()
                .filter(|(_, part)| from.contains(**part) || to.contains(**part))
                .map(|(prompt, _)| prompt.to_string())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            out.push(BoundaryFinding {
                raw: RawFinding::new(
                    PLAN_PATH,
                    row.line,
                    4,
                    "boundary-contract-one-sided",
                    "product boundary",
                    "warn",
                    format_teaching_detail(
                        &format!(
                            "## Boundaries row {} -> {} names {contract}, but only prompts in {} link it under ## Dependencies; no prompt in {} links it or a prompt that links it",
                            names(&from),
                            names(&to),
                            names(linking),
                            names(missing)
                        ),
                        &format!(
                            "Link {contract} from the {} prompt that sends or receives this data, or fix the Contract cell at {PLAN_PATH}:{}",
                            names(missing),
                            row.line
                        ),
                        "pdd lint",
                    ),
                    None,
                ),
                related_prompts: related,
            });
        }
    }
    out
}

/// The root key a JSON Pointer writes: its first segment, unescaped.
fn pointer_root(pointer: &str) -> Option<String> {
    let first = pointer.strip_prefix('/')?.split('/').next()?;
    let root = first.replace("~1", "/").replace("~0", "~");
    (!root.trim().is_empty()).then_some(root)
}

fn line_of(raw: &str, needle: &str) -> usize {
    raw.find(needle)
        .map_or(1, |at| raw[..at].matches('\n').count() + 1)
}

/// The world root keys a scenario starts with: `initial_world` keys, `set` pointer roots and
/// the keys of its `$seed` file.
fn seeded_roots(
    doc: &Value,
    scenario_path: &str,
    read: &mut dyn FnMut(&str) -> Option<String>,
) -> HashSet<String> {
    let mut roots = HashSet::new();
    let Some(world) = doc.get("initial_world").and_then(Value::as_object) else {
        return roots;
    };
    for (key, value) in world {
        match key.as_str() {
            "set" => {
                for pointer in value.as_object().into_iter().flat_map(|m| m.keys()) {
                    roots.extend(pointer_root(pointer).map(|r| r.to_lowercase()));
                }
            }
            "$seed" => {
                let Some(seed) = value.as_str().map(|s| s.trim().trim_start_matches("./")) else {
                    continue;
                };
                let text =
                    read(seed).or_else(|| read(&join_posix(posix_dirname(scenario_path), seed)));
                if let Some(Value::Object(map)) = text.and_then(|t| serde_json::from_str(&t).ok()) {
                    roots.extend(map.keys().map(|k| k.to_lowercase()));
                }
            }
            _ => {
                roots.insert(key.to_lowercase());
            }
        }
    }
    roots
}

fn compile_simulation_doc(
    doc: &Value,
    path: &str,
    read: &mut dyn FnMut(&str) -> Option<String>,
) -> Value {
    if !needs_scenario_compile(doc) {
        return doc.clone();
    }
    let story_path = doc
        .get("story_path")
        .and_then(Value::as_str)
        .map(str::trim)
        .map(|s| s.strip_prefix("./").unwrap_or(s))
        .filter(|s| !s.is_empty());
    let story_source = story_path.and_then(&mut *read);
    let compiled = compile_scenario(doc, path, story_path, story_source.as_deref());
    if compiled.refusal().is_none() {
        return compiled.doc().clone();
    }
    if let Some(sim) = doc.get("simulation") {
        let mut stub = serde_json::Map::new();
        stub.insert(
            "entry_path".to_string(),
            Value::String("prompts/_stub.prompt.md".to_string()),
        );
        if let Some(iw) = doc.get("initial_world") {
            stub.insert("initial_world".to_string(), iw.clone());
        }
        if let Some(seeds) = doc.get("seeds") {
            stub.insert("seeds".to_string(), seeds.clone());
        }
        stub.insert("simulation".to_string(), sim.clone());
        stub.insert(
            "steps".to_string(),
            serde_json::json!([{"id": "s1", "op": "main", "input": {}}]),
        );
        let stub_compiled = compile_scenario(&Value::Object(stub), path, None, None);
        if stub_compiled.refusal().is_none() {
            return stub_compiled.doc().clone();
        }
    }
    doc.clone()
}

/// `world-key-undeclared`: a scenario `simulation` binding saves data under a world root key that
/// neither the `contracts/world.md` writer table nor the scenario's starting world declares.
/// `scenarios` holds `(path, text)` pairs; `read` returns a repo file's text (for `$seed`).
pub fn collect_world_key_findings(
    world_text: &str,
    scenarios: &[(String, String)],
    read: &mut dyn FnMut(&str) -> Option<String>,
) -> Vec<RawFinding> {
    let declared: HashSet<String> = parse_world_writers(world_text)
        .iter()
        .flat_map(|row| pdd_core::markdown::csv(&row.key))
        .filter_map(|key| {
            let key = key.trim().trim_start_matches('/');
            key.split('/').next().map(str::to_lowercase)
        })
        .filter(|key| !key.is_empty())
        .collect();
    if declared.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (path, raw) in scenarios {
        let Some(raw_doc) = serde_json::from_str::<Value>(raw).ok() else {
            continue;
        };
        let doc = compile_simulation_doc(&raw_doc, path, read);
        let Some(sim) = doc.get("simulation").and_then(Value::as_object) else {
            continue;
        };
        let seeded = seeded_roots(&doc, path, read);
        let mut reported: HashSet<String> = HashSet::new();
        for (op, binding) in sim {
            let action = binding.get("action").and_then(Value::as_str).unwrap_or("");
            if !WORLD_WRITE_ACTIONS.contains(&action) {
                continue;
            }
            let Some(pointer) = binding.get("world_pointer").and_then(Value::as_str) else {
                continue;
            };
            let Some(root) = pointer_root(pointer) else {
                continue;
            };
            let lower = root.to_lowercase();
            if declared.contains(&lower)
                || seeded.contains(&lower)
                || !reported.insert(root.clone())
            {
                continue;
            }
            let line = line_of(raw, &format!("\"{op}\""));
            out.push(RawFinding::new(
                path,
                line,
                4,
                "world-key-undeclared",
                "world key",
                "warn",
                format_teaching_detail(
                    &format!(
                        "Simulation binding \"{op}\" ({action}) writes world key \"{root}\" (world_pointer \"{pointer}\"), but the {WORLD_PATH} Key/Writer table has no \"{root}\" row and the scenario's initial_world does not start it"
                    ),
                    &format!(
                        "Add a \"{root}\" row with its one writer to {WORLD_PATH}, or point \"{op}\" at a declared key in {path}:{line}"
                    ),
                    "pdd lint",
                ),
                None,
            ));
        }
    }
    out
}

/// Mechanical declared-but-missing link check for `product/plan.md ## Prompts`:
/// warns when a `.prompt.md` path explicitly listed under `## Prompts` does not exist
/// in the repository. Never nags about extra prompts on disk or scrapes prose for calls.
pub fn collect_plan_missing_prompt_findings(
    plan_text: &str,
    existing_files: &HashSet<String>,
) -> Vec<BoundaryFinding> {
    let Some(block) = find_section_lines(plan_text, "Prompts", true) else {
        return Vec::new();
    };
    static PROMPT_PATH_RE: OnceLock<Regex> = OnceLock::new();
    let path_re = PROMPT_PATH_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^A-Za-z0-9_./-])((?:\.\.?/)*[A-Za-z0-9_][A-Za-z0-9_./-]*\.prompt\.md)")
            .expect("re")
    });
    let mut seen: HashSet<String> = HashSet::new();
    let mut out = Vec::new();
    for line in block.lines() {
        for cap in path_re.captures_iter(line.text()) {
            let raw = &cap[1];
            let candidate = if raw.starts_with("../") || raw.starts_with("./") {
                join_posix(posix_dirname(PLAN_PATH), raw)
            } else {
                raw.to_string()
            };
            if candidate.starts_with("../") || !seen.insert(candidate.clone()) {
                continue;
            }
            if !existing_files.contains(&candidate) {
                out.push(BoundaryFinding {
                    raw: RawFinding::new(
                        PLAN_PATH,
                        line.line_no(),
                        4,
                        "product-prompt-inventory-drift",
                        "product plan",
                        "warn",
                        format_teaching_detail(
                            &format!(
                                "Prompt inventory drift: {PLAN_PATH} lists \"{candidate}\", which does not exist in this repository"
                            ),
                            &format!(
                                "Create \"{candidate}\" or remove the missing prompt reference at {PLAN_PATH}:{}",
                                line.line_no()
                            ),
                            "pdd lint",
                        ),
                        None,
                    ),
                    related_prompts: vec![candidate],
                });
            }
        }
    }
    out
}

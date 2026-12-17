// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Offline product boundary facts (#3897): `product-boundary-violation`,
//! and the prompt inventory. They read the same graph as
//! `pdd lint --graph`, built only from prompts, contracts and product files, and the existing
//! 4-column `product/plan.md ## Boundaries` table. They never parse prose or Mermaid.

use crate::rules::scope::is_contract_doc_path;
use crate::rules::RawFinding;
use pdd_core::graph::derive_arch_graph;
use pdd_core::graph::product::{MAP_PATH, PLAN_PATH, WORLD_PATH};
use pdd_core::markdown::{find_section_lines, is_separator_row, table_cells, SHARED_SURFACE_COLS};
use pdd_infra::path::{join_posix, posix_dirname};
use pdd_infra::redact::format_teaching_detail;
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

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

/// `product-boundary-violation`. `files` is the full lookup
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
        let contracts = if row.contracts.is_empty() {
            row.contract.as_slice()
        } else {
            &row.contracts
        };
        for contract in contracts {
            let path = contract.split('#').next().unwrap_or(contract);
            if path != WORLD_PATH && is_contract_doc_path(path) {
                contract_parts
                    .entry(path.to_owned())
                    .or_default()
                    .extend(sides.iter().cloned());
            }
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
    for edge in &graph.edges {
        let Some(&from_part) = part_of.get(edge.from.as_str()) else {
            continue;
        };
        let line = edge.line.unwrap_or(1);
        let detail = match edge.kind {
            "depends_prompt" => {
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
    violations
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
        .collect()
}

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

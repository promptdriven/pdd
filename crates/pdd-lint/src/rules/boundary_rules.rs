// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Offline product boundary facts (#3897): `product-boundary-violation`,
//! and the prompt inventory. They read the same graph as
//! `pdd status --graph`, built only from prompts, contracts and product files, and the existing
//! 4-column `product/plan.md ## Boundaries` table. They never parse prose or Mermaid.

use crate::rules::scope::is_contract_doc_path;
use crate::rules::RawFinding;
use pdd_core::discovery::slice_plan::story_token_is_authored;
use pdd_core::graph::product::{parse_map_stories, MAP_PATH, PLAN_PATH, WORLD_PATH};
use pdd_core::graph::{derive_arch_graph, ArchGraph};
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

pub const BOUNDARY_UNLINKED_PROMPTS: &str = "boundary-unlinked-prompts";

fn inferred_prompts_part(path: &str) -> Option<&str> {
    let rest = path.strip_prefix("prompts/")?;
    let (part, tail) = rest.split_once('/')?;
    (!part.is_empty() && !tail.is_empty()).then_some(part)
}

fn collect_boundary_unlinked_prompt_findings(graph: &ArchGraph) -> Vec<BoundaryFinding> {
    if graph.boundaries.is_empty() {
        return Vec::new();
    }

    let mut known_parts: BTreeSet<String> = BTreeSet::new();
    let mut folder_by_part: HashMap<String, String> = HashMap::new();
    let mut part_of_prompt: HashMap<&str, String> = HashMap::new();
    let mut runnable_by_part: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    if !graph.parts.is_empty() {
        for part in &graph.parts {
            known_parts.insert(part.id.clone());
            if let Some(ref folder) = part.folder {
                folder_by_part.insert(part.id.clone(), folder.clone());
            }
        }
        for node in graph.nodes.iter().filter(|n| n.kind == "prompt") {
            let Some(ref part) = node.part else {
                continue;
            };
            if !known_parts.contains(part) {
                continue;
            }
            part_of_prompt.insert(node.id.as_str(), part.clone());
            if node.native_only != Some(true) {
                runnable_by_part
                    .entry(part.clone())
                    .or_default()
                    .insert(node.id.clone());
            }
        }
    } else {
        for node in graph.nodes.iter().filter(|n| n.kind == "prompt") {
            let Some(part) = inferred_prompts_part(&node.id) else {
                continue;
            };
            known_parts.insert(part.to_string());
            folder_by_part
                .entry(part.to_string())
                .or_insert_with(|| format!("prompts/{part}"));
            part_of_prompt.insert(node.id.as_str(), part.to_string());
            if node.native_only != Some(true) {
                runnable_by_part
                    .entry(part.to_string())
                    .or_default()
                    .insert(node.id.clone());
            }
        }
    }

    if runnable_by_part.len() < 2 {
        return Vec::new();
    }

    let boundary_parts = Parts { known: known_parts };
    let mut declared_pairs: BTreeMap<(String, String), usize> = BTreeMap::new();
    for row in &graph.boundaries {
        let (from_set, from_wildcard) = boundary_parts.expand(&row.from);
        let (to_set, to_wildcard) = boundary_parts.expand(&row.to);
        if from_wildcard || to_wildcard {
            continue;
        }
        for from in &from_set {
            for to in to_set.iter().filter(|t| *t != from) {
                declared_pairs
                    .entry((from.clone(), to.clone()))
                    .and_modify(|line| *line = (*line).min(row.line))
                    .or_insert(row.line);
            }
        }
    }

    let mut linked_pairs: HashSet<(String, String)> = HashSet::new();
    for edge in &graph.edges {
        if edge.kind != "depends_prompt" {
            continue;
        }
        let (Some(from_part), Some(to_part)) = (
            part_of_prompt.get(edge.from.as_str()),
            part_of_prompt.get(edge.to.as_str()),
        ) else {
            continue;
        };
        if from_part == to_part {
            continue;
        }
        let from_runnable = runnable_by_part
            .get(from_part)
            .is_some_and(|set| set.contains(&edge.from));
        let to_runnable = runnable_by_part
            .get(to_part)
            .is_some_and(|set| set.contains(&edge.to));
        if from_runnable && to_runnable {
            linked_pairs.insert((from_part.clone(), to_part.clone()));
        }
    }

    let mut out = Vec::new();
    for ((from_part, to_part), line) in declared_pairs {
        let (Some(from_prompts), Some(to_prompts)) = (
            runnable_by_part.get(&from_part),
            runnable_by_part.get(&to_part),
        ) else {
            continue;
        };
        if from_prompts.is_empty() || to_prompts.is_empty() {
            continue;
        }
        if linked_pairs.contains(&(from_part.clone(), to_part.clone())) {
            continue;
        }
        let default_folder = format!("prompts/{to_part}");
        let to_folder = folder_by_part
            .get(&to_part)
            .map(String::as_str)
            .unwrap_or(&default_folder);
        let related_prompts: Vec<String> = from_prompts.union(to_prompts).cloned().collect();
        out.push(BoundaryFinding {
            raw: RawFinding::new(
                PLAN_PATH,
                line,
                5,
                BOUNDARY_UNLINKED_PROMPTS,
                "product boundary",
                "warn",
                format_teaching_detail(
                    &format!(
                        "Boundary \"{from_part}\" -> \"{to_part}\" in {PLAN_PATH} has runnable prompts on both sides, but no prompt in \"{from_part}\" links any prompt in \"{to_part}\" under ## Dependencies"
                    ),
                    &format!(
                        "Link the real {to_folder}/...prompt.md under ## Dependencies in the calling {from_part} prompt(s) instead of mocking it via External ports"
                    ),
                    "pdd lint",
                ),
                None,
            ),
            related_prompts,
        });
    }
    out
}

/// `product-boundary-violation` and `boundary-unlinked-prompts`. `files` is the full lookup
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
    if graph.boundaries.is_empty() {
        return Vec::new();
    }
    let mut findings = collect_boundary_unlinked_prompt_findings(&graph);

    let parts = Parts {
        known: graph.parts.iter().map(|p| p.id.clone()).collect(),
    };
    if parts.known.len() < 2 {
        return findings;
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
    findings.extend(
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
            }),
    );
    findings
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

fn is_abstract_numbered_story_id(id: &str) -> bool {
    let trimmed = id.trim();
    let Some(digit_start) = trimmed.find(|c: char| c.is_ascii_digit()) else {
        return false;
    };
    if digit_start == 0 {
        return false;
    }
    let prefix = &trimmed[..digit_start];
    let digits = &trimmed[digit_start..];
    !digits.is_empty()
        && digits.chars().all(|c| c.is_ascii_digit())
        && prefix
            .chars()
            .all(|c| c.is_ascii_alphabetic() || matches!(c, '-' | '_'))
        && prefix.chars().any(|c| c.is_ascii_alphabetic())
}

pub fn collect_map_missing_core_story_findings(
    map_text: &str,
    existing_stories: &[String],
) -> Vec<RawFinding> {
    let core_rows: Vec<_> = parse_map_stories(map_text)
        .into_iter()
        .filter(|row| row.tag.eq_ignore_ascii_case("CORE"))
        .collect();
    if core_rows.is_empty() {
        return Vec::new();
    }
    let authored_stories: Vec<String> = existing_stories
        .iter()
        .filter(|path| !pdd_core::graph::facts::is_fixture_dir(path))
        .cloned()
        .collect();

    let mut matched_count = 0usize;
    let mut missing_explicit: Vec<(usize, String)> = Vec::new();
    let mut missing_abstract: Vec<(usize, String)> = Vec::new();

    for row in &core_rows {
        let matched = if let Some(ref file_ref) = row.file_ref {
            story_token_is_authored(file_ref, &authored_stories)
        } else {
            story_token_is_authored(&row.id, &authored_stories)
        };
        if matched {
            matched_count += 1;
        } else if row.file_ref.is_some() || !is_abstract_numbered_story_id(&row.id) {
            let label = row.file_ref.clone().unwrap_or_else(|| row.id.clone());
            missing_explicit.push((row.line, label));
        } else {
            missing_abstract.push((row.line, row.id.clone()));
        }
    }

    let mut missing: Vec<(usize, String)> = Vec::new();
    missing.extend(missing_explicit);
    // For abstract numbered IDs (such as S01..S14), emit missing warnings whenever
    // the repository names Story files by those IDs (matched_count > 0) OR fewer Story
    // files exist on disk than mapped CORE Stories (catching partial/collapsed builds).
    if !missing_abstract.is_empty()
        && (matched_count > 0 || authored_stories.len() < core_rows.len())
    {
        missing.extend(missing_abstract);
    }

    if missing.is_empty() {
        return Vec::new();
    }
    missing.sort_by_key(|(line, _)| *line);
    let first_line = missing[0].0;
    let missing_ids: Vec<String> = missing.into_iter().map(|(_, id)| id).collect();
    let detail = format!(
        "Mapped CORE Stories in {MAP_PATH} are missing Story files on disk ({} Story file(s) found for {} CORE Stories; missing: {}).",
        authored_stories.len(),
        core_rows.len(),
        missing_ids.join(", ")
    );
    vec![RawFinding::with_fix(
        MAP_PATH,
        first_line,
        4,
        "product-map-missing-core-stories",
        "product map",
        "warn",
        detail,
        format!(
            "Create the missing CORE Story file(s) under user_stories/ (with paired tests/) or mark deferred rows LATER in {MAP_PATH}"
        ),
    )]
}

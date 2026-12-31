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
use pdd_core::scenario::{criterion_name, extract_story_criteria};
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

#[derive(Debug, Clone, PartialEq, Eq)]
enum RequirementRef {
    StoryCriterion {
        raw: String,
        story: String,
        criterion: String,
    },
    VerifyCheck {
        raw: String,
        id: String,
    },
}

fn is_requirement_evidence_column(header: &str) -> bool {
    let lower = header.trim().to_ascii_lowercase();
    [
        "story",
        "stories",
        "criterion",
        "criteria",
        "verif",
        "proof",
        "evidence",
        "check",
        "test",
    ]
    .iter()
    .any(|kw| lower.contains(kw))
}

fn is_valid_kebab_criterion_token(token: &str) -> bool {
    static CRIT_RE: OnceLock<Regex> = OnceLock::new();
    let re =
        CRIT_RE.get_or_init(|| Regex::new(r"^(?:[a-z][a-z0-9-]*|AC[1-9][0-9]*)$").expect("valid"));
    re.is_match(token)
}

fn is_ignored_colon_prefix(prefix: &str) -> bool {
    matches!(
        prefix.to_ascii_lowercase().as_str(),
        "verify"
            | "http"
            | "https"
            | "mailto"
            | "file"
            | "later"
            | "deferred"
            | "deferred-native"
            | "simulated"
            | "native"
            | "note"
            | "notes"
            | "reason"
            | "todo"
            | "tbd"
            | "na"
            | "n/a"
            | "none"
            | "prompt"
            | "prompts"
            | "contract"
            | "contracts"
            | "docs"
            | "product"
    )
}

fn is_story_ref_stem_or_path(raw: &str) -> bool {
    let s = raw.trim();
    if s.is_empty() {
        return false;
    }
    let lower = s.to_ascii_lowercase();
    if lower.starts_with("http://")
        || lower.starts_with("https://")
        || lower.starts_with("contracts/")
        || lower.starts_with("prompts/")
        || lower.starts_with("product/")
        || lower.ends_with(".prompt.md")
        || lower.ends_with(".ui.svg")
        || lower.ends_with(".json")
    {
        return false;
    }
    s.chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.' | '/'))
        && s.chars().any(|c| c.is_ascii_alphanumeric())
}

fn strip_md_link_wrapper(token: &str) -> &str {
    let t = token.trim().trim_matches('`').trim();
    if let (Some(open), Some(close)) = (t.find("]("), t.rfind(')')) {
        if open + 2 < close {
            return t[open + 2..close].trim();
        }
    }
    t
}

fn parse_requirement_refs_from_cell(cell: &str) -> Vec<RequirementRef> {
    let mut refs = Vec::new();
    let trimmed = cell.trim();
    if trimmed.is_empty()
        || matches!(
            trimmed.to_ascii_lowercase().as_str(),
            "-" | "—" | "–" | "none" | "n/a" | "na" | "later" | "tbd"
        )
    {
        return refs;
    }

    // Split top-level groups by `;` or newline; within each group handle `story: a, b`,
    // `story#criterion`, and `verify:<id>`.
    for group in trimmed.split(';') {
        let g = group.trim();
        if g.is_empty() {
            continue;
        }
        // Check `story: crit1, crit2` pattern when group starts with `<story>:` (excluding `verify:`).
        let unquoted = strip_md_link_wrapper(g);
        if let Some((left_raw, right_raw)) = unquoted.split_once(':') {
            let left = left_raw.trim().trim_matches('`').trim();
            let right = right_raw.trim();
            if left.eq_ignore_ascii_case("verify") {
                for part in right.split(',') {
                    let id = part.trim().trim_matches('`').trim();
                    if !id.is_empty()
                        && id
                            .chars()
                            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
                    {
                        refs.push(RequirementRef::VerifyCheck {
                            raw: format!("verify:{id}"),
                            id: id.to_string(),
                        });
                    }
                }
                continue;
            }
            if !left.contains('#')
                && !left.contains(',')
                && !is_ignored_colon_prefix(left)
                && is_story_ref_stem_or_path(left)
            {
                let mut parsed_any = false;
                let mut all_valid = true;
                let mut crits = Vec::new();
                for part in right.split(',') {
                    let p = part.trim().trim_matches('`').trim();
                    if p.is_empty() {
                        continue;
                    }
                    if p.contains('#') || p.contains(':') {
                        all_valid = false;
                        break;
                    }
                    if is_valid_kebab_criterion_token(p) {
                        crits.push(p.to_string());
                        parsed_any = true;
                    } else {
                        all_valid = false;
                        break;
                    }
                }
                if parsed_any && all_valid {
                    for crit in crits {
                        refs.push(RequirementRef::StoryCriterion {
                            raw: format!("{left}:{crit}"),
                            story: left.to_string(),
                            criterion: crit,
                        });
                    }
                    continue;
                }
            }
        }

        // Otherwise split by `,` and parse individual explicit tokens (`verify:<id>`, `story#criterion`, `story:criterion`).
        for part in g.split(',') {
            let tok = strip_md_link_wrapper(part);
            if tok.is_empty() {
                continue;
            }
            if let Some(id) = tok
                .strip_prefix("verify:")
                .or_else(|| tok.strip_prefix("VERIFY:"))
            {
                let id = id.trim().trim_matches('`').trim();
                if !id.is_empty()
                    && id
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
                {
                    refs.push(RequirementRef::VerifyCheck {
                        raw: format!("verify:{id}"),
                        id: id.to_string(),
                    });
                }
                continue;
            }
            if let Some((story_raw, crit_raw)) = tok.split_once('#') {
                let story = story_raw
                    .trim()
                    .trim_start_matches("../")
                    .trim_start_matches("./");
                let crit = crit_raw.trim().trim_matches('`').trim();
                if is_story_ref_stem_or_path(story) && is_valid_kebab_criterion_token(crit) {
                    refs.push(RequirementRef::StoryCriterion {
                        raw: format!("{story}#{crit}"),
                        story: story.to_string(),
                        criterion: crit.to_string(),
                    });
                }
                continue;
            }
            if let Some((story_raw, crit_raw)) = tok.split_once(':') {
                let story = story_raw.trim().trim_matches('`').trim();
                let crit = crit_raw.trim().trim_matches('`').trim();
                if !is_ignored_colon_prefix(story)
                    && is_story_ref_stem_or_path(story)
                    && is_valid_kebab_criterion_token(crit)
                {
                    refs.push(RequirementRef::StoryCriterion {
                        raw: format!("{story}:{crit}"),
                        story: story.to_string(),
                        criterion: crit.to_string(),
                    });
                }
            }
        }
    }

    refs
}

fn resolve_story_ref<'a>(story_ref: &str, stories: &'a [String]) -> Option<&'a str> {
    let cleaned = story_ref
        .trim()
        .trim_start_matches("./")
        .trim_start_matches("../");
    let no_ext = cleaned.strip_suffix(".md").unwrap_or(cleaned);

    // 1. Exact path match (e.g. `user_stories/play.md` or `user_stories/journeys/J1-flow.md`).
    if let Some(found) = stories.iter().find(|p| p.as_str() == cleaned) {
        return Some(found.as_str());
    }
    // 2. Relative under `user_stories/` with or without `.md`.
    let candidate_with_dir = if no_ext.starts_with("user_stories/") {
        format!("{no_ext}.md")
    } else {
        format!("user_stories/{no_ext}.md")
    };
    if let Some(found) = stories.iter().find(|p| p.as_str() == candidate_with_dir) {
        return Some(found.as_str());
    }
    // 3. Exact file stem match anywhere under `user_stories/**` (including `journeys/`).
    let stem_matches: Vec<&str> = stories
        .iter()
        .filter(|p| {
            let base = p.rsplit('/').next().unwrap_or(p);
            let stem = base.strip_suffix(".md").unwrap_or(base);
            stem == no_ext
        })
        .map(String::as_str)
        .collect();
    if stem_matches.len() == 1 {
        return Some(stem_matches[0]);
    }
    // 4. Case-insensitive stem fallback only if unique.
    let ci_matches: Vec<&str> = stories
        .iter()
        .filter(|p| {
            let base = p.rsplit('/').next().unwrap_or(p);
            let stem = base.strip_suffix(".md").unwrap_or(base);
            stem.eq_ignore_ascii_case(no_ext)
        })
        .map(String::as_str)
        .collect();
    if ci_matches.len() == 1 {
        return Some(ci_matches[0]);
    }
    None
}

/// Fact-only requirement-chain reference resolution for `product/map.md ## Requirements`
/// and `product/plan.md ## Traceability`.
///
/// Validates explicit `story#criterion`, `story:criterion`, and `verify:<id>` references
/// against real Stories under `user_stories/**` (including `journeys/`) and `pdd.json`
/// `verify.checks[].id`. Emits `requirement-link-broken` with exact source location.
pub fn collect_requirement_link_findings<F>(
    doc_path: &str,
    doc_text: &str,
    default_severity: &str,
    existing_stories: &[String],
    mut read_story: F,
    verify_check_ids: &HashSet<String>,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    let section_name = if doc_path == MAP_PATH {
        "Requirements"
    } else if doc_path == PLAN_PATH {
        "Traceability"
    } else {
        return Vec::new();
    };
    let Some(block) = find_section_lines(doc_text, section_name, true) else {
        return Vec::new();
    };
    let authored_stories: Vec<String> = existing_stories
        .iter()
        .filter(|p| !pdd_core::graph::facts::is_fixture_dir(p))
        .cloned()
        .collect();

    let mut story_criteria_cache: HashMap<String, (BTreeSet<String>, usize)> = HashMap::new();
    let mut out = Vec::new();

    // Support one or more Markdown tables inside the section.
    let mut idx = 0usize;
    let lines = block.lines();
    while idx < lines.len() {
        if !lines[idx].text().trim_start().starts_with('|') {
            idx += 1;
            continue;
        }
        let header_cells = table_cells(lines[idx].text());
        let evidence_cols: Vec<usize> = header_cells
            .iter()
            .enumerate()
            .filter_map(|(col, h)| is_requirement_evidence_column(h).then_some(col))
            .collect();
        idx += 1;
        while idx < lines.len() && lines[idx].text().trim_start().starts_with('|') {
            let line = &lines[idx];
            idx += 1;
            let cells = table_cells(line.text());
            if is_separator_row(&cells) || evidence_cols.is_empty() {
                continue;
            }
            for &col in &evidence_cols {
                let Some(cell) = cells.get(col) else {
                    continue;
                };
                for r in parse_requirement_refs_from_cell(cell) {
                    match r {
                        RequirementRef::VerifyCheck { raw, id } => {
                            if !verify_check_ids.contains(&id) {
                                out.push(
                                    RawFinding::with_fix(
                                        doc_path,
                                        line.line_no(),
                                        4,
                                        "requirement-link-broken",
                                        "requirement traceability",
                                        default_severity,
                                        format!(
                                            "Requirement reference \"{raw}\" in {doc_path}:{} names verify check \"{id}\", which is not declared in pdd.json verify.checks[].id.",
                                            line.line_no()
                                        ),
                                        format!(
                                            "Add a verify.checks entry with id \"{id}\" to pdd.json or update \"{raw}\" at {doc_path}:{}.",
                                            line.line_no()
                                        ),
                                    )
                                    .with_rerun("pdd lint"),
                                );
                            }
                        }
                        RequirementRef::StoryCriterion {
                            raw,
                            story,
                            criterion,
                        } => {
                            let Some(matched_story) = resolve_story_ref(&story, &authored_stories)
                            else {
                                out.push(
                                    RawFinding::with_fix(
                                        doc_path,
                                        line.line_no(),
                                        4,
                                        "requirement-link-broken",
                                        "requirement traceability",
                                        default_severity,
                                        format!(
                                            "Requirement reference \"{raw}\" in {doc_path}:{} names Story \"{story}\", which does not match any Story file under user_stories/.",
                                            line.line_no()
                                        ),
                                        format!(
                                            "Create the Story under user_stories/ (or user_stories/journeys/) or fix \"{raw}\" at {doc_path}:{}.",
                                            line.line_no()
                                        ),
                                    )
                                    .with_rerun("pdd lint"),
                                );
                                continue;
                            };
                            let (names, total_criteria) = story_criteria_cache
                                .entry(matched_story.to_string())
                                .or_insert_with(|| {
                                    let text = read_story(matched_story).unwrap_or_default();
                                    let items = extract_story_criteria(Some(&text));
                                    let mut names = BTreeSet::new();
                                    for item in &items {
                                        if let Some(name) = criterion_name(item) {
                                            names.insert(name.to_string());
                                        }
                                    }
                                    (names, items.len())
                                });
                            let matched_ac = criterion
                                .strip_prefix("AC")
                                .and_then(|n| n.parse::<usize>().ok())
                                .is_some_and(|n| n >= 1 && n <= *total_criteria);
                            if !names.contains(&criterion) && !matched_ac {
                                out.push(
                                    RawFinding::with_fix(
                                        doc_path,
                                        line.line_no(),
                                        4,
                                        "requirement-link-broken",
                                        "requirement traceability",
                                        default_severity,
                                        format!(
                                            "Requirement reference \"{raw}\" in {doc_path}:{} names criterion \"{criterion}\", which does not exist in {matched_story} ## Acceptance criteria.",
                                            line.line_no()
                                        ),
                                        format!(
                                            "Add bold kebab criterion \"**{criterion}**\" to {matched_story} or update \"{raw}\" at {doc_path}:{}.",
                                            line.line_no()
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
    }

    out
}

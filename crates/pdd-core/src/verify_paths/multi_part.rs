// Prompt: prompts/cli/prove.prompt.md

use super::{VerifyConfig, VerifyPathRecipe};
use crate::markdown::{clean, csv, parse_section_table_rows, SHARED_SURFACE_COLS};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_exec;
use pdd_infra::glob_regex::compile_glob_matcher;
use pdd_infra::redact::format_teaching_detail;
use regex::Regex;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MultiPartGuardResult {
    applicable: bool,
    parts: Vec<String>,
    covered: bool,
    /// Not-proved findings, most important first. More than one when, for
    /// example, one integration recipe failed and another was withheld.
    reasons: Vec<String>,
}

impl MultiPartGuardResult {
    pub fn applicable(&self) -> bool {
        self.applicable
    }

    pub fn parts(&self) -> &[String] {
        &self.parts
    }

    pub fn covered(&self) -> bool {
        self.covered
    }

    pub fn reason(&self) -> Option<&str> {
        self.reasons.first().map(String::as_str)
    }

    pub fn reasons(&self) -> &[String] {
        &self.reasons
    }
}

#[derive(Debug, Clone, Default)]
pub struct MultiPartGuardOptions<'a> {
    pub executed_proved_ids: Option<&'a HashSet<String>>,
    pub changed_surfaces: Option<&'a [String]>,
    pub touched_files: Option<&'a [String]>,
    pub matched_outcomes: Option<&'a BTreeMap<String, String>>,
    pub focused: bool,
    pub base_ref: Option<&'a str>,
}

pub fn recipe_covers_cross_part_integration(recipe: &VerifyPathRecipe) -> bool {
    if let Some(cp) = recipe.cross_part() {
        return cp;
    }
    recipe.scope().is_some_and(|s| {
        matches!(
            s.trim().to_ascii_lowercase().as_str(),
            "integration" | "cross-part" | "cross_part" | "journey"
        )
    })
}

fn extract_product_parts_from_plan(
    plan_text: &str,
    map_text: &str,
) -> (Vec<String>, HashMap<String, String>) {
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static LEAD_RE: OnceLock<Regex> = OnceLock::new();
    static FOLDER_RE: OnceLock<Regex> = OnceLock::new();
    let bullet_re = BULLET_RE
        .get_or_init(|| Regex::new(r"^[ \t]*(?:[-*+]|\d+[.)])[ \t]+(.+)$").expect("valid"));
    let lead_re = LEAD_RE.get_or_init(|| {
        Regex::new(r"^(?:\*\*`?([a-zA-Z0-9][a-zA-Z0-9_-]*)`?\*\*|`([a-zA-Z0-9][a-zA-Z0-9_-]*)`)")
            .expect("valid")
    });
    let folder_re =
        FOLDER_RE.get_or_init(|| Regex::new(r"^\s*\(\s*`?([^)`\r\n]+?)`?\s*\)").expect("valid"));

    let mut part_set: BTreeSet<String> = BTreeSet::new();
    let mut folder_by_part: HashMap<String, String> = HashMap::new();
    let add_part = |raw: &str,
                    folder: &str,
                    part_set: &mut BTreeSet<String>,
                    folder_by_part: &mut HashMap<String, String>| {
        let name = clean(raw);
        let lower = name.to_ascii_lowercase();
        if name.is_empty() || matches!(lower.as_str(), "-" | "*" | "all") {
            return;
        }
        part_set.insert(name.clone());
        let clean_folder = clean(folder);
        let trimmed = clean_folder
            .strip_prefix("./")
            .unwrap_or(&clean_folder)
            .trim_end_matches('/');
        if !trimmed.is_empty() && !folder_by_part.contains_key(&name) {
            folder_by_part.insert(name, trimmed.to_string());
        }
    };

    let is_part_col = |c: &str| {
        matches!(
            c.to_ascii_lowercase().as_str(),
            "part" | "service" | "app" | "component" | "module"
        )
    };
    let is_folder_col = |c: &str| {
        matches!(
            c.to_ascii_lowercase().as_str(),
            "folder" | "path" | "dir" | "directory" | "root"
        )
    };

    for text in [map_text, plan_text] {
        if text.is_empty() {
            continue;
        }
        let (heading, rows, sec) = parse_section_table_rows(text, "Parts", true);
        if let Some(h) = heading {
            let p_idx = h.iter().position(|c| is_part_col(c));
            let f_idx = h.iter().position(|c| is_folder_col(c));
            if let Some(pi) = p_idx {
                for cells in &rows {
                    let p_val = cells.get(pi).map(String::as_str).unwrap_or("");
                    let f_val = f_idx
                        .and_then(|fi| cells.get(fi))
                        .map(String::as_str)
                        .unwrap_or("");
                    add_part(p_val, f_val, &mut part_set, &mut folder_by_part);
                }
            }
        }
        if let Some(section) = sec {
            for item in section.lines() {
                if let Some(bm) = bullet_re.captures(item.text()) {
                    let body = bm[1].trim();
                    if let Some(lead) = lead_re.captures(body) {
                        let part_name = lead
                            .get(1)
                            .or_else(|| lead.get(2))
                            .map(|m| m.as_str())
                            .unwrap_or("");
                        let rest = &body[lead[0].len()..];
                        let folder = folder_re
                            .captures(rest)
                            .and_then(|c| c.get(1))
                            .map(|m| m.as_str())
                            .unwrap_or("");
                        add_part(part_name, folder, &mut part_set, &mut folder_by_part);
                    }
                }
            }
        }
    }

    let (runs_h, runs_rows, _) = parse_section_table_rows(plan_text, "Runs", true);
    if let Some(h) = runs_h {
        let p_idx = h.iter().position(|c| is_part_col(c));
        let shared_idx = h
            .iter()
            .position(|c| SHARED_SURFACE_COLS.contains(&c.to_ascii_lowercase().as_str()));
        for cells in &runs_rows {
            if let Some(pi) = p_idx {
                if let Some(val) = cells.get(pi) {
                    for tok in csv(val) {
                        add_part(&tok, "", &mut part_set, &mut folder_by_part);
                    }
                }
            }
            if let Some(si) = shared_idx {
                if let Some(val) = cells.get(si) {
                    for tok in csv(val) {
                        add_part(&tok, "", &mut part_set, &mut folder_by_part);
                    }
                }
            }
        }
    }

    let (prompts_h, prompts_rows, _) = parse_section_table_rows(plan_text, "Prompts", true);
    if let Some(h) = prompts_h {
        if let Some(pi) = h.iter().position(|c| is_part_col(c)) {
            for cells in &prompts_rows {
                if let Some(val) = cells.get(pi) {
                    add_part(val, "", &mut part_set, &mut folder_by_part);
                }
            }
        }
    }

    if part_set.is_empty() {
        let (b_h, b_rows, _) = parse_section_table_rows(plan_text, "Boundaries", true);
        if let Some(h) = b_h {
            let from_idx = h
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "from" | "consumer"));
            let to_idx = h
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "to" | "provider"));
            for cells in &b_rows {
                if let Some(fi) = from_idx {
                    if let Some(val) = cells.get(fi) {
                        for tok in csv(val) {
                            add_part(&tok, "", &mut part_set, &mut folder_by_part);
                        }
                    }
                }
                if let Some(ti) = to_idx {
                    if let Some(val) = cells.get(ti) {
                        for tok in csv(val) {
                            add_part(&tok, "", &mut part_set, &mut folder_by_part);
                        }
                    }
                }
            }
        }
    }

    (part_set.into_iter().collect(), folder_by_part)
}

fn has_contract_markdown_files(real_root: &Path) -> bool {
    fn walk(dir: &Path, depth: usize) -> bool {
        if depth > 3 {
            return false;
        }
        let Ok(entries) = fs::read_dir(dir) else {
            return false;
        };
        for ent in entries.flatten() {
            let Ok(ft) = ent.file_type() else { continue };
            if ft.is_symlink() {
                continue;
            }
            let name = ent.file_name();
            let name_str = name.to_string_lossy();
            if name_str.starts_with('.') {
                continue;
            }
            if ft.is_file() && name_str.to_ascii_lowercase().ends_with(".md") {
                return true;
            }
            if ft.is_dir() && walk(&ent.path(), depth + 1) {
                return true;
            }
        }
        false
    }
    let contracts_dir = real_root.join("contracts");
    let Ok(meta) = fs::symlink_metadata(&contracts_dir) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return false;
    }
    walk(&contracts_dir, 0)
}

fn list_multi_part_candidate_subdirs(real_root: &Path) -> Vec<String> {
    for base in ["prompts", "src", "services"] {
        let abs = real_root.join(base);
        let Ok(meta) = fs::symlink_metadata(&abs) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            continue;
        }
        let Ok(entries) = fs::read_dir(&abs) else {
            continue;
        };
        let mut subs = Vec::new();
        for ent in entries.flatten() {
            let Ok(ft) = ent.file_type() else { continue };
            if ft.is_symlink() || !ft.is_dir() {
                continue;
            }
            let name = ent.file_name();
            let name_str = name.to_string_lossy();
            if name_str.starts_with('.') || name_str == "__pycache__" {
                continue;
            }
            subs.push(format!("{base}/{name_str}"));
        }
        if subs.len() >= 2 {
            subs.sort();
            return subs;
        }
    }
    Vec::new()
}

pub fn extract_declared_contract_paths(plan_text: &str, map_text: &str) -> Vec<String> {
    let mut paths = Vec::new();
    let mut seen = HashSet::new();
    for text in [plan_text, map_text] {
        if text.is_empty() {
            continue;
        }
        let (heading_opt, rows, _) = parse_section_table_rows(text, "Boundaries", true);
        if let Some(heading) = heading_opt {
            let contract_idx = heading
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "contract" | "contracts"));
            if let Some(idx) = contract_idx {
                for cells in &rows {
                    if let Some(cell) = cells.get(idx) {
                        for tok in csv(cell) {
                            let cleaned = clean(&tok);
                            let trimmed = cleaned
                                .strip_prefix("./")
                                .unwrap_or(&cleaned)
                                .trim_end_matches('/');
                            if trimmed.is_empty()
                                || matches!(
                                    trimmed.to_ascii_lowercase().as_str(),
                                    "-" | "*" | "all"
                                )
                            {
                                continue;
                            }
                            if seen.insert(trimmed.to_string()) {
                                paths.push(trimmed.to_string());
                            }
                        }
                    }
                }
            }
        }
    }
    paths
}

pub fn is_cross_part_contract_file(file_path: &str, declared_contracts: &[String]) -> bool {
    let clean_f = file_path
        .trim()
        .strip_prefix("./")
        .unwrap_or(file_path.trim());
    if clean_f.is_empty() {
        return false;
    }
    if clean_f.starts_with("product/contracts/") {
        return true;
    }
    for cp in declared_contracts {
        if cp.contains('*') || cp.contains('?') {
            if compile_glob_matcher(cp).is_some_and(|m| m.matches(clean_f)) {
                return true;
            }
        } else if clean_f == *cp || clean_f.starts_with(&format!("{cp}/")) {
            return true;
        }
    }
    false
}

fn focused_diff_requires_cross_part_integration(
    changed_surfaces: &[String],
    touched_contract_files: &[String],
    parts: &[String],
    folder_by_part: &HashMap<String, String>,
) -> bool {
    if !touched_contract_files.is_empty() {
        return true;
    }
    if changed_surfaces.is_empty() {
        return false;
    }
    let mut touched_parts = HashSet::new();
    for surf in changed_surfaces {
        let surf_parts = surface_matching_parts(surf, parts, folder_by_part);
        if surf_parts.is_empty() {
            return true;
        }
        for p in surf_parts {
            touched_parts.insert(p);
        }
    }
    touched_parts.len() >= 2
}

fn extract_wired_boundary_parts(plan_text: &str, map_text: &str) -> HashSet<String> {
    let mut wired = HashSet::new();
    for text in [plan_text, map_text] {
        if text.is_empty() {
            continue;
        }
        let (heading_opt, rows, _) = parse_section_table_rows(text, "Boundaries", true);
        if let Some(heading) = heading_opt {
            let from_idx = heading
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "from" | "consumer"));
            let to_idx = heading
                .iter()
                .position(|c| matches!(c.to_ascii_lowercase().as_str(), "to" | "provider"));
            for cells in &rows {
                if let Some(idx) = from_idx {
                    if let Some(cell) = cells.get(idx) {
                        for tok in csv(cell) {
                            let name = clean(&tok).to_ascii_lowercase();
                            if !name.is_empty() && !matches!(name.as_str(), "-" | "*" | "all") {
                                wired.insert(name);
                            }
                        }
                    }
                }
                if let Some(idx) = to_idx {
                    if let Some(cell) = cells.get(idx) {
                        for tok in csv(cell) {
                            let name = clean(&tok).to_ascii_lowercase();
                            if !name.is_empty() && !matches!(name.as_str(), "-" | "*" | "all") {
                                wired.insert(name);
                            }
                        }
                    }
                }
            }
        }
    }
    wired
}

fn surface_matching_parts(
    surface: &str,
    parts: &[String],
    folder_by_part: &HashMap<String, String>,
) -> Vec<String> {
    let clean_surf = surface.trim().strip_prefix("./").unwrap_or(surface.trim());
    let low_surf = clean_surf.to_ascii_lowercase();
    let mut matched = Vec::new();
    for part in parts {
        let low_part = part.to_ascii_lowercase();
        let is_match = if let Some(folder) = folder_by_part.get(part).filter(|f| !f.is_empty()) {
            let lf = folder.to_ascii_lowercase();
            low_surf == lf || low_surf.starts_with(&format!("{lf}/"))
        } else {
            low_surf.split('/').any(|seg| seg == low_part)
        };
        if is_match {
            matched.push(low_part);
        }
    }
    matched
}

fn surfaces_exempt_from_integration(
    changed_surfaces: &[String],
    parts: &[String],
    folder_by_part: &HashMap<String, String>,
    wired_parts: &HashSet<String>,
    integration_recipes: &[&VerifyPathRecipe],
    exclude_parts: &[String],
) -> bool {
    let exclude_set: HashSet<String> = exclude_parts
        .iter()
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let mut touched_parts = HashSet::new();
    for surf in changed_surfaces {
        if integration_recipes.iter().any(|r| r.matches_file(surf)) {
            return false;
        }
        let surf_parts = surface_matching_parts(surf, parts, folder_by_part);
        if surf_parts.is_empty() {
            return false;
        }
        for p in surf_parts {
            touched_parts.insert(p);
        }
    }
    if touched_parts.is_empty() {
        return false;
    }
    if touched_parts.iter().all(|p| exclude_set.contains(p)) {
        return true;
    }
    if touched_parts.len() == 1 && !wired_parts.is_empty() {
        let only = touched_parts.iter().next().expect("len 1");
        if !wired_parts.contains(only) {
            return true;
        }
    }
    false
}

/// `matched_outcomes` maps each matched `verify.paths` recipe that did not prove to
/// its outcome: `withheld` (the caller chose not to run it, for example because of
/// untrusted script edits), `missing-capabilities`, `failed`, `interrupted` or
/// `not-proved`. A matched integration recipe is never reported as a `when`-glob
/// gap (`[multi-part-integration-not-executed]`), because its globs did match (#3971).
pub fn inspect_multi_part_integration_guard(
    root: &Path,
    verify_config: &VerifyConfig,
    executed_proved_ids: Option<&HashSet<String>>,
    changed_surfaces: Option<&[String]>,
    matched_outcomes: Option<&BTreeMap<String, String>>,
) -> MultiPartGuardResult {
    inspect_multi_part_integration_guard_with_options(
        root,
        verify_config,
        &MultiPartGuardOptions {
            executed_proved_ids,
            changed_surfaces,
            touched_files: None,
            matched_outcomes,
            focused: false,
            base_ref: None,
        },
    )
}

pub fn inspect_multi_part_integration_guard_with_options(
    root: &Path,
    verify_config: &VerifyConfig,
    opts: &MultiPartGuardOptions<'_>,
) -> MultiPartGuardResult {
    let clean_res = MultiPartGuardResult {
        applicable: false,
        parts: Vec::new(),
        covered: true,
        reasons: Vec::new(),
    };
    let Ok(real_root) = fs::canonicalize(root) else {
        return clean_res;
    };
    let Some(plan_text) = read_safe_utf8(&real_root, "product/plan.md", DEFAULT_MAX_FILE_BYTES)
    else {
        return clean_res;
    };
    if plan_text.trim().is_empty() {
        return clean_res;
    }
    let map_text =
        read_safe_utf8(&real_root, "product/map.md", DEFAULT_MAX_FILE_BYTES).unwrap_or_default();
    let (parts, folder_by_part) = extract_product_parts_from_plan(&plan_text, &map_text);

    if parts.len() < 2 {
        let has_map = !map_text.trim().is_empty();
        let has_contracts = has_contract_markdown_files(&real_root);
        let subdirs = list_multi_part_candidate_subdirs(&real_root);
        if subdirs.len() >= 2 && (parts.is_empty() || has_map || has_contracts) {
            let preview: Vec<&str> = subdirs.iter().take(4).map(String::as_str).collect();
            let detail = format_teaching_detail(
                &format!(
                    "product/plan.md exists alongside >=2 subdirectories ({}), yet only {} product part(s) could be parsed",
                    preview.join(", "),
                    parts.len()
                ),
                "Format product/map.md \"## Parts\" as a \"| Part | Folder | What it is |\" table (or bullet list) and product/plan.md \"## Runs\" with a \"Part\" column so multi-part integration checks can verify wiring",
                "pdd prove",
            );
            return MultiPartGuardResult {
                applicable: true,
                parts,
                covered: false,
                reasons: vec![format!(
                    "product/plan.md:1 [multi-part-plan-unparseable] {detail}"
                )],
            };
        }
        return MultiPartGuardResult {
            applicable: false,
            parts,
            covered: true,
            reasons: Vec::new(),
        };
    }

    let surfaces = opts.changed_surfaces.unwrap_or(&[]);
    let mut declared_contracts = extract_declared_contract_paths(&plan_text, &map_text);
    if let Some(base_ref) = opts.base_ref.map(str::trim).filter(|s| !s.is_empty()) {
        let read_git_file = |rel: &str| -> String {
            let spec = format!("{base_ref}:{rel}");
            let show = git_exec(&real_root, &["show", &spec]);
            if show.ok() {
                show.stdout_utf8()
            } else {
                String::new()
            }
        };
        let base_plan = read_git_file("product/plan.md");
        let base_map = read_git_file("product/map.md");
        if !base_plan.is_empty() || !base_map.is_empty() {
            let mut seen: HashSet<String> = declared_contracts.iter().cloned().collect();
            for cp in extract_declared_contract_paths(&base_plan, &base_map) {
                if seen.insert(cp.clone()) {
                    declared_contracts.push(cp);
                }
            }
        }
    }
    let mut touched_contract_set: BTreeSet<String> = BTreeSet::new();
    for file in opts
        .touched_files
        .unwrap_or(&[])
        .iter()
        .chain(surfaces.iter())
    {
        if is_cross_part_contract_file(file, &declared_contracts) {
            let clean_f = file.trim().strip_prefix("./").unwrap_or(file.trim());
            touched_contract_set.insert(clean_f.to_string());
        }
    }
    let touched_contract_files: Vec<String> = touched_contract_set.into_iter().collect();

    if opts.focused
        && !focused_diff_requires_cross_part_integration(
            surfaces,
            &touched_contract_files,
            &parts,
            &folder_by_part,
        )
    {
        return MultiPartGuardResult {
            applicable: true,
            parts,
            covered: true,
            reasons: Vec::new(),
        };
    }

    let integration_recipes: Vec<&VerifyPathRecipe> = verify_config
        .paths()
        .iter()
        .filter(|r| recipe_covers_cross_part_integration(r))
        .collect();

    // Evaluate surface-level integration exemption once for both missing-recipe and
    // non-passing-recipe branches so the exemption policy stays uniform.
    if touched_contract_files.is_empty() && !surfaces.is_empty() {
        let wired_parts = extract_wired_boundary_parts(&plan_text, &map_text);
        if surfaces_exempt_from_integration(
            surfaces,
            &parts,
            &folder_by_part,
            &wired_parts,
            &integration_recipes,
            verify_config.integration_exclude_parts(),
        ) {
            return MultiPartGuardResult {
                applicable: true,
                parts,
                covered: true,
                reasons: Vec::new(),
            };
        }
    }

    if integration_recipes.is_empty() {
        let first_two: Vec<&str> = parts.iter().take(2).map(String::as_str).collect();
        let detail = format_teaching_detail(
            &format!(
                "multi-part product has >=2 parts in product/plan.md ({}) but no unmocked cross-part integration recipe in pdd.json verify.paths",
                parts.join(", ")
            ),
            &format!(
                "Add a verify.paths recipe in pdd.json with \"scope\": \"integration\" (or \"scope\": \"cross-part\" / \"cross_part\": true) covering {} that runs an unmocked cross-part integration test",
                first_two.join(" and ")
            ),
            "pdd prove",
        );
        return MultiPartGuardResult {
            applicable: true,
            parts,
            covered: false,
            reasons: vec![format!(
                "pdd.json:1 [multi-part-integration-missing] {detail}"
            )],
        };
    }

    if let Some(proved_ids) = opts.executed_proved_ids {
        if !surfaces.is_empty() || !touched_contract_files.is_empty() {
            let integration_ids: Vec<&str> = integration_recipes.iter().map(|r| r.id()).collect();
            let ran_integration = integration_ids.iter().any(|id| proved_ids.contains(*id));
            if !ran_integration {
                let outcome_of = |id: &str| {
                    opts.matched_outcomes
                        .and_then(|m| m.get(id))
                        .map(String::as_str)
                };
                let withheld: Vec<&str> = integration_ids
                    .iter()
                    .copied()
                    .filter(|id| outcome_of(id) == Some("withheld"))
                    .collect();
                // Recipes that ran (or could not run) and did not pass. A withheld
                // recipe never hides one of these.
                let not_passed: Vec<String> = integration_ids
                    .iter()
                    .filter_map(|id| match outcome_of(id) {
                        Some("withheld") | None => None,
                        Some(o) => Some(format!("{id}: {o}")),
                    })
                    .collect();
                let mut reasons = Vec::new();
                if !not_passed.is_empty() {
                    let detail = format_teaching_detail(
                        &format!(
                            "cross-part integration recipe ({}) matched the changed production surfaces of multi-part product ({}) but did not pass",
                            not_passed.join(", "),
                            parts.join(", ")
                        ),
                        "Fix the result reported for that recipe above; the pdd.json `when` globs need no change",
                        "pdd prove",
                    );
                    reasons.push(format!(
                        "pdd.json:1 [multi-part-integration-not-passed] {detail}"
                    ));
                }
                if !withheld.is_empty() {
                    let detail = format_teaching_detail(
                        &format!(
                            "cross-part integration recipe ({}) matched the changed production surfaces of multi-part product ({}), but pdd prove withheld it because of untrusted working-tree/branch edits it depends on",
                            withheld.join(", "),
                            parts.join(", ")
                        ),
                        "Get human review of the untrusted edits named above and land them on the base branch; the pdd.json `when` globs need no change",
                        "pdd prove",
                    );
                    reasons.push(format!(
                        "pdd.json:1 [multi-part-integration-withheld] {detail}"
                    ));
                }
                if !reasons.is_empty() {
                    return MultiPartGuardResult {
                        applicable: true,
                        parts,
                        covered: false,
                        reasons,
                    };
                }
                let invariant = if !surfaces.is_empty() {
                    format!(
                        "multi-part product ({}) changed production surfaces ({}) without executing a passing cross-part integration recipe ({})",
                        parts.join(", "),
                        surfaces.join(", "),
                        integration_ids.join(", ")
                    )
                } else {
                    format!(
                        "multi-part product ({}) changed cross-part contract boundary ({}) without executing a passing cross-part integration recipe ({})",
                        parts.join(", "),
                        touched_contract_files.join(", "),
                        integration_ids.join(", ")
                    )
                };
                let detail = format_teaching_detail(
                    &invariant,
                    "Expand the cross-part integration recipe `when` globs in pdd.json so it executes for touched product surfaces",
                    "pdd prove",
                );
                return MultiPartGuardResult {
                    applicable: true,
                    parts,
                    covered: false,
                    reasons: vec![format!(
                        "pdd.json:1 [multi-part-integration-not-executed] {detail}"
                    )],
                };
            }
        }
    }

    MultiPartGuardResult {
        applicable: true,
        parts,
        covered: true,
        reasons: Vec::new(),
    }
}

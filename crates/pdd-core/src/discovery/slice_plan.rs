// Prompt: prompts/cli/slice-plan.prompt.md

//! Pure offline parallel slice wave planner and disjoint ownership validator.
//!
//! Parses `product/plan.md ## Runs` (and optional repo inventory counts) with
//! zero AI and zero network calls, outputting topological waves, `mode`
//! (`serial` | `split` | `slices`), `ready`/`blocked` slices, per-slice
//! `weight`/`owns`/`brief`, and flat heavy-slice splitting under cap 5.

use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub const SLICE_PLAN_SCHEMA_VERSION: &str = "pdd.slices.v1";
pub const MAX_PARALLEL_WORKERS: usize = 5;

pub const FROZEN_STAGE0_PATHS: &[&str] = &[
    "product/map.md",
    "product/plan.md",
    "product/design.md",
    "product/architecture.md",
    "contracts/**",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SlicePlanFinding {
    pub path: String,
    pub line: usize,
    pub code: String,
    pub severity: String,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SliceWaveEntry {
    pub run: String,
    pub part: String,
    pub slice: String,
    pub stories: Vec<String>,
    pub needs: Vec<String>,
    pub owns: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub contract_owns: Vec<String>,
    pub shared_surfaces: Vec<String>,
    pub weight: usize,
    pub brief: String,
    pub verify_commands: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub split_from: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SliceWave {
    pub wave: usize,
    pub slices: Vec<SliceWaveEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BlockedSliceEntry {
    pub run: String,
    pub wave: usize,
    pub blocked_by: Vec<String>,
    pub weight: usize,
    pub owns: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SlicePlan {
    pub schema_version: &'static str,
    pub present: bool,
    pub has_owns: bool,
    pub valid: bool,
    pub mode: &'static str,
    pub max_workers: usize,
    pub frozen_stage0_paths: Vec<String>,
    pub ready: Vec<SliceWaveEntry>,
    pub blocked: Vec<BlockedSliceEntry>,
    pub waves: Vec<SliceWave>,
    pub rollup_commands: Vec<String>,
    pub findings: Vec<SlicePlanFinding>,
}

#[derive(Debug, Clone, Default)]
pub struct RepoModeHints {
    pub prompt_count: usize,
    pub ui_screen_count: usize,
    pub part_count: usize,
    pub total_pdd_files: usize,
}

#[derive(Debug, Clone)]
struct ParsedRunRow {
    line: usize,
    run: String,
    part: String,
    slice: String,
    stories: Vec<String>,
    needs_raw: Vec<String>,
    owns_raw: String,
    owns: Vec<String>,
    contract_owns: Vec<String>,
    shared_surfaces: Vec<String>,
}

fn clean_token(raw: &str) -> String {
    let mut s = raw.trim();
    if s.len() >= 2 && s.starts_with('`') && s.ends_with('`') {
        s = &s[1..s.len() - 1];
    }
    s = s.trim();
    if let Some(rest) = s.strip_prefix("./") {
        s = rest;
    }
    s.to_string()
}

fn is_contract_name_token(tok: &str) -> bool {
    tok.starts_with("port:") || tok.starts_with("record:") || tok.starts_with("state:")
}

fn is_valid_owns_pattern(pat: &str) -> bool {
    !(pat.is_empty()
        || pat.starts_with('/')
        || pat.contains('\\')
        || pat == "."
        || pat == ".."
        || pat.split('/').any(|seg| seg == "..")
        || pat.contains("//"))
}

fn canonicalize_glob(raw: &str) -> String {
    let s = clean_token(raw);
    if s.ends_with('/') {
        format!("{s}**")
    } else {
        s
    }
}

fn seg_globs_overlap(a: &str, b: &str) -> bool {
    let ac: Vec<char> = a.chars().collect();
    let bc: Vec<char> = b.chars().collect();
    let mut memo: HashMap<(usize, usize), bool> = HashMap::new();
    fn go(
        i: usize,
        j: usize,
        ac: &[char],
        bc: &[char],
        memo: &mut HashMap<(usize, usize), bool>,
    ) -> bool {
        if let Some(&v) = memo.get(&(i, j)) {
            return v;
        }
        let ans = match (ac.get(i), bc.get(j)) {
            (None, None) => true,
            (Some('*'), _) => {
                go(i + 1, j, ac, bc, memo)
                    || (j < bc.len()
                        && (go(i, j + 1, ac, bc, memo)
                            || (bc[j] == '*' && go(i + 1, j + 1, ac, bc, memo))))
            }
            (_, Some('*')) => {
                go(i, j + 1, ac, bc, memo) || (i < ac.len() && go(i + 1, j, ac, bc, memo))
            }
            (Some('?'), Some(_)) | (Some(_), Some('?')) => go(i + 1, j + 1, ac, bc, memo),
            (Some(x), Some(y)) => x == y && go(i + 1, j + 1, ac, bc, memo),
            _ => false,
        };
        memo.insert((i, j), ans);
        ans
    }
    go(0, 0, &ac, &bc, &mut memo)
}

/// Pure, conservative, symmetric glob-pattern intersection test (`patterns_overlap`).
pub fn patterns_overlap(a: &str, b: &str) -> bool {
    let ca = canonicalize_glob(a);
    let cb = canonicalize_glob(b);
    if ca.is_empty() || cb.is_empty() {
        return false;
    }
    if ca == cb {
        return true;
    }
    let sa: Vec<&str> = ca.split('/').collect();
    let sb: Vec<&str> = cb.split('/').collect();
    let mut memo: HashMap<(usize, usize), bool> = HashMap::new();
    fn go_segs(
        i: usize,
        j: usize,
        sa: &[&str],
        sb: &[&str],
        memo: &mut HashMap<(usize, usize), bool>,
    ) -> bool {
        if let Some(&v) = memo.get(&(i, j)) {
            return v;
        }
        let ans = match (sa.get(i), sb.get(j)) {
            (None, None) => true,
            (Some(&"**"), _) => {
                go_segs(i + 1, j, sa, sb, memo) || (j < sb.len() && go_segs(i, j + 1, sa, sb, memo))
            }
            (_, Some(&"**")) => {
                go_segs(i, j + 1, sa, sb, memo) || (i < sa.len() && go_segs(i + 1, j, sa, sb, memo))
            }
            (Some(x), Some(y)) => seg_globs_overlap(x, y) && go_segs(i + 1, j + 1, sa, sb, memo),
            _ => false,
        };
        memo.insert((i, j), ans);
        ans
    }
    go_segs(0, 0, &sa, &sb, &mut memo)
}

fn split_pipe_row(line: &str) -> Vec<String> {
    let trimmed = line.trim();
    let mut cells = Vec::new();
    let mut cur = String::new();
    let chars: Vec<char> = trimmed.chars().collect();
    let mut idx = 0;
    while idx < chars.len() {
        if chars[idx] == '\\' && idx + 1 < chars.len() && chars[idx + 1] == '|' {
            cur.push('|');
            idx += 2;
        } else if chars[idx] == '|' {
            cells.push(cur.trim().to_string());
            cur.clear();
            idx += 1;
        } else {
            cur.push(chars[idx]);
            idx += 1;
        }
    }
    cells.push(cur.trim().to_string());
    if trimmed.starts_with('|') && !cells.is_empty() {
        cells.remove(0);
    }
    if trimmed.ends_with('|') && !trimmed.ends_with("\\|") && !cells.is_empty() {
        cells.pop();
    }
    cells
}

fn is_separator_row(cells: &[String]) -> bool {
    !cells.is_empty()
        && cells.iter().all(|c| {
            let t = c.trim();
            !t.is_empty() && t.chars().all(|ch| matches!(ch, '-' | ':' | ' ')) && t.contains('-')
        })
}

fn is_none_marker(raw: &str) -> bool {
    let lower = clean_token(raw).to_ascii_lowercase();
    matches!(lower.as_str(), "" | "-" | "—" | "–" | "none" | "n/a")
}

fn split_list_cell(raw: &str) -> Vec<String> {
    if is_none_marker(raw) {
        return Vec::new();
    }
    raw.split([',', ';'])
        .map(clean_token)
        .filter(|s| !s.is_empty() && !is_none_marker(s))
        .collect()
}

fn is_stage0_need_token(tok: &str) -> bool {
    let lower = tok.trim().to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "plan pr"
            | "stage 0"
            | "stage0"
            | "prd"
            | "docs/prd.md"
            | "contracts"
            | "foundation"
            | "setup"
            | "none"
            | "-"
            | "—"
            | "–"
    )
}

fn build_worker_brief(
    run: &str,
    part: &str,
    slice: &str,
    stories: &[String],
    owns: &[String],
    contract_owns: &[String],
    verify_commands: &[String],
) -> String {
    let mut parts = vec![format!(
        "Own slice `{run}` (part: `{part}`, slice: {slice})."
    )];
    if !stories.is_empty() {
        parts.push(format!("Stories: {}.", stories.join(", ")));
    }
    if !owns.is_empty() {
        parts.push(format!("Exclusive Owns: {}.", owns.join(", ")));
    }
    if !contract_owns.is_empty() {
        parts.push(format!(
            "Owned contract names: {}.",
            contract_owns.join(", ")
        ));
    }
    parts.push(
        "Workflow: draft prompts + views -> run `pdd lint --diff` until clean -> draft Stories + tests from PRD/contracts (never copy guesses from prompts) -> run slice verify commands. Never spawn subagents (`depth <= 1`) or edit outside `Owns` / Stage 0 contracts."
            .to_string(),
    );
    if !verify_commands.is_empty() {
        parts.push(format!("Verify: `{}`.", verify_commands.join(" && ")));
    }
    parts.join(" ")
}

fn estimate_weight(stories: &[String], owns: &[String]) -> usize {
    let prompt_pats = owns
        .iter()
        .filter(|p| p.starts_with("prompts/") || p.ends_with(".prompt.md"))
        .count();
    let story_count = stories.len();
    let base = prompt_pats.max(1) * 2 + story_count;
    base.max(1)
}

fn build_verify_commands(owns: &[String], stories: &[String]) -> Vec<String> {
    let mut cmds = Vec::new();
    let mut targets: Vec<String> = Vec::new();
    for pat in owns {
        if !pat.contains('*') && !pat.contains('?') {
            targets.push(pat.clone());
        }
    }
    if targets.is_empty() {
        cmds.push("pdd lint --diff".to_string());
    } else {
        cmds.push(format!("pdd lint {}", targets.join(" ")));
    }
    let concrete_stories: Vec<String> = stories
        .iter()
        .filter(|s| !s.contains('*') && !s.contains(".."))
        .cloned()
        .collect();
    if !concrete_stories.is_empty() && concrete_stories.len() <= 6 {
        cmds.push(format!("pdd test --no-open {}", concrete_stories.join(" ")));
    }
    cmds
}

fn compute_mode(
    waves: &[SliceWave],
    has_runs: bool,
    hints: Option<&RepoModeHints>,
) -> &'static str {
    if has_runs {
        let total_slices: usize = waves.iter().map(|w| w.slices.len()).sum();
        if total_slices >= 2 {
            return "slices";
        }
        if total_slices == 1 {
            let single = &waves[0].slices[0];
            if single.part.contains(',')
                || single.part.contains('+')
                || hints.is_some_and(|h| h.part_count >= 2)
            {
                return "slices";
            }
            if hints.is_some_and(|h| h.ui_screen_count >= 1) {
                return "split";
            }
            return "serial";
        }
    }
    if let Some(h) = hints {
        if h.part_count >= 2 {
            return "slices";
        }
        if h.ui_screen_count >= 1 && (h.total_pdd_files >= 3 || h.prompt_count >= 1) {
            return "split";
        }
    }
    "serial"
}

fn maybe_split_heavy_wave1(mut wave1: Vec<SliceWaveEntry>) -> Vec<SliceWaveEntry> {
    wave1.sort_by(|a, b| b.weight.cmp(&a.weight).then_with(|| a.run.cmp(&b.run)));
    while wave1.len() < MAX_PARALLEL_WORKERS {
        let candidate_idx = wave1.iter().position(|entry| {
            entry.split_from.is_none()
                && entry
                    .owns
                    .iter()
                    .filter(|p| p.starts_with("prompts/") && !p.ends_with("/views/**"))
                    .count()
                    >= 3
        });
        let Some(idx) = candidate_idx else {
            break;
        };
        let orig = wave1.remove(idx);
        let (prompt_owns, other_owns): (Vec<String>, Vec<String>) = orig
            .owns
            .iter()
            .cloned()
            .partition(|p| p.starts_with("prompts/") && !p.ends_with("/views/**"));
        let mid = prompt_owns.len().div_ceil(2);
        let mut owns_a = prompt_owns[..mid].to_vec();
        let mut owns_b = prompt_owns[mid..].to_vec();
        let story_mid = orig.stories.len().div_ceil(2);
        let stories_a = orig.stories[..story_mid].to_vec();
        let stories_b = orig.stories[story_mid..].to_vec();
        let other_mid = other_owns.len().div_ceil(2);
        owns_a.extend(other_owns[..other_mid].iter().cloned());
        owns_b.extend(other_owns[other_mid..].iter().cloned());

        let run_a = format!("{}-a", orig.run);
        let run_b = format!("{}-b", orig.run);
        let vc_a = build_verify_commands(&owns_a, &stories_a);
        let vc_b = build_verify_commands(&owns_b, &stories_b);
        let w_a = estimate_weight(&stories_a, &owns_a);
        let w_b = estimate_weight(&stories_b, &owns_b);
        let brief_a = build_worker_brief(
            &run_a,
            &orig.part,
            &orig.slice,
            &stories_a,
            &owns_a,
            &orig.contract_owns,
            &vc_a,
        );
        let brief_b = build_worker_brief(
            &run_b,
            &orig.part,
            &orig.slice,
            &stories_b,
            &owns_b,
            &[],
            &vc_b,
        );
        wave1.push(SliceWaveEntry {
            run: run_a,
            part: orig.part.clone(),
            slice: orig.slice.clone(),
            stories: stories_a,
            needs: orig.needs.clone(),
            owns: owns_a,
            contract_owns: orig.contract_owns.clone(),
            shared_surfaces: orig.shared_surfaces.clone(),
            weight: w_a,
            brief: brief_a,
            verify_commands: vc_a,
            split_from: Some(orig.run.clone()),
        });
        wave1.push(SliceWaveEntry {
            run: run_b,
            part: orig.part,
            slice: orig.slice,
            stories: stories_b,
            needs: orig.needs,
            owns: owns_b,
            contract_owns: Vec::new(),
            shared_surfaces: orig.shared_surfaces,
            weight: w_b,
            brief: brief_b,
            verify_commands: vc_b,
            split_from: Some(orig.run),
        });
        wave1.sort_by(|a, b| b.weight.cmp(&a.weight).then_with(|| a.run.cmp(&b.run)));
    }
    wave1
}

/// Plan waves from `product/plan.md` text with optional repository mode hints.
pub fn plan_slices_with_hints(
    plan_text: Option<&str>,
    plan_path: Option<&str>,
    hints: Option<&RepoModeHints>,
) -> SlicePlan {
    let path_str = plan_path
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("product/plan.md")
        .to_string();
    let frozen: Vec<String> = FROZEN_STAGE0_PATHS.iter().map(|s| s.to_string()).collect();

    let empty_plan = |present: bool, has_owns: bool| SlicePlan {
        schema_version: SLICE_PLAN_SCHEMA_VERSION,
        present,
        has_owns,
        valid: true,
        mode: compute_mode(&[], false, hints),
        max_workers: MAX_PARALLEL_WORKERS,
        frozen_stage0_paths: frozen.clone(),
        ready: Vec::new(),
        blocked: Vec::new(),
        waves: Vec::new(),
        rollup_commands: Vec::new(),
        findings: Vec::new(),
    };

    let Some(text) = plan_text.map(str::trim).filter(|s| !s.is_empty()) else {
        return empty_plan(false, false);
    };

    let mut in_fence = false;
    let mut fence_char = '\0';
    let mut in_runs = false;
    let mut table_lines: Vec<(usize, String)> = Vec::new();
    let mut saw_table = false;

    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw_line.trim();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            let fc = trimmed.chars().next().unwrap_or('`');
            if !in_fence {
                in_fence = true;
                fence_char = fc;
            } else if fc == fence_char {
                in_fence = false;
            }
            continue;
        }
        if in_fence {
            continue;
        }
        if !in_runs {
            if let Some(rest) = trimmed.strip_prefix("##") {
                if !rest.starts_with('#') && rest.trim().eq_ignore_ascii_case("runs") {
                    in_runs = true;
                }
            }
            continue;
        }
        if (trimmed.starts_with("# ") || trimmed.starts_with("## ")) && !trimmed.starts_with("###")
        {
            break;
        }
        if trimmed.contains('|') {
            saw_table = true;
            table_lines.push((line_no, raw_line.to_string()));
        } else if saw_table && trimmed.is_empty() {
            break;
        }
    }

    if table_lines.len() < 2 {
        return empty_plan(false, false);
    }

    let header_cells = split_pipe_row(&table_lines[0].1);
    let mut col_run = None;
    let mut col_part = None;
    let mut col_slice = None;
    let mut col_stories = None;
    let mut col_needs = None;
    let mut col_owns = None;
    let mut col_shared = None;

    for (i, h) in header_cells.iter().enumerate() {
        let key = h.trim().to_ascii_lowercase();
        match key.as_str() {
            "run" => col_run = Some(i),
            "part" => col_part = Some(i),
            "slice" => col_slice = Some(i),
            "stories" => col_stories = Some(i),
            "needs" => col_needs = Some(i),
            "owns" => col_owns = Some(i),
            "shared surfaces" | "shared" => col_shared = Some(i),
            _ => {}
        }
    }

    let Some(run_idx) = col_run else {
        return empty_plan(false, false);
    };
    let has_owns = col_owns.is_some();

    let mut rows: Vec<ParsedRunRow> = Vec::new();
    for (line_no, raw_line) in table_lines.iter().skip(1) {
        let cells = split_pipe_row(raw_line);
        if is_separator_row(&cells) {
            continue;
        }
        let get = |opt: Option<usize>| -> String {
            opt.and_then(|i| cells.get(i))
                .cloned()
                .unwrap_or_default()
                .trim()
                .to_string()
        };
        let run = clean_token(&get(Some(run_idx)));
        if run.is_empty() {
            continue;
        }
        let part = clean_token(&get(col_part));
        let slice = get(col_slice);
        let stories = split_list_cell(&get(col_stories));
        let needs_raw = split_list_cell(&get(col_needs));
        let owns_raw = get(col_owns);
        let all_owns_tokens = split_list_cell(&owns_raw);
        let mut owns = Vec::new();
        let mut contract_owns = Vec::new();
        for tok in all_owns_tokens {
            if is_contract_name_token(&tok) {
                contract_owns.push(tok);
            } else {
                owns.push(tok);
            }
        }
        let shared_surfaces = split_list_cell(&get(col_shared));
        rows.push(ParsedRunRow {
            line: *line_no,
            run,
            part,
            slice,
            stories,
            needs_raw,
            owns_raw,
            owns,
            contract_owns,
            shared_surfaces,
        });
    }

    if rows.is_empty() {
        return empty_plan(false, has_owns);
    }

    let mut findings: Vec<SlicePlanFinding> = Vec::new();
    let mut seen_runs: HashMap<String, usize> = HashMap::new();
    let mut row_by_run: BTreeMap<String, &ParsedRunRow> = BTreeMap::new();
    for row in &rows {
        if let Some(&first_line) = seen_runs.get(&row.run) {
            findings.push(SlicePlanFinding {
                path: path_str.clone(),
                line: row.line,
                code: "slice-duplicate-run".to_string(),
                severity: "error".to_string(),
                message: format!(
                    "Duplicate run `{}` in `## Runs` (first declared on line {first_line}).",
                    row.run
                ),
            });
        } else {
            seen_runs.insert(row.run.clone(), row.line);
            row_by_run.insert(row.run.clone(), row);
        }
    }

    let mut deps_by_run: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for row in &rows {
        let mut deps = Vec::new();
        for need in &row.needs_raw {
            if is_stage0_need_token(need) {
                continue;
            }
            if row_by_run.contains_key(need) {
                if !deps.contains(need) {
                    deps.push(need.clone());
                }
            } else if has_owns {
                findings.push(SlicePlanFinding {
                    path: path_str.clone(),
                    line: row.line,
                    code: "slice-unknown-need".to_string(),
                    severity: "error".to_string(),
                    message: format!(
                        "Run `{}` lists unknown prerequisite `{need}` in `Needs`.",
                        row.run
                    ),
                });
            }
        }
        deps_by_run.entry(row.run.clone()).or_insert(deps);
    }

    if has_owns {
        for row in &rows {
            if is_none_marker(&row.owns_raw)
                || (row.owns.is_empty() && row.contract_owns.is_empty())
            {
                findings.push(SlicePlanFinding {
                    path: path_str.clone(),
                    line: row.line,
                    code: "slice-owns-empty".to_string(),
                    severity: "error".to_string(),
                    message: format!(
                        "Run `{}` has an empty `Owns` cell; list exclusive owned path patterns.",
                        row.run
                    ),
                });
                continue;
            }
            for pat in &row.owns {
                if !is_valid_owns_pattern(pat) {
                    findings.push(SlicePlanFinding {
                        path: path_str.clone(),
                        line: row.line,
                        code: "slice-owns-invalid".to_string(),
                        severity: "error".to_string(),
                        message: format!(
                            "Run `{}` has invalid `Owns` pattern `{pat}` (must be repo-relative POSIX without `..` or leading `/`).",
                            row.run
                        ),
                    });
                    continue;
                }
                for stage0 in FROZEN_STAGE0_PATHS {
                    if patterns_overlap(pat, stage0) {
                        findings.push(SlicePlanFinding {
                            path: path_str.clone(),
                            line: row.line,
                            code: "slice-claims-frozen-stage0".to_string(),
                            severity: "error".to_string(),
                            message: format!(
                                "Run `{}` claims frozen Stage 0 path `{pat}` (overlaps `{stage0}`). Only the coordinator edits Stage 0 contracts.",
                                row.run
                            ),
                        });
                        break;
                    }
                }
            }
        }
    }

    let mut in_deg: BTreeMap<String, usize> = BTreeMap::new();
    let mut rev_adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for run in row_by_run.keys() {
        let deps = deps_by_run.get(run).cloned().unwrap_or_default();
        in_deg.insert(run.clone(), deps.len());
        for d in deps {
            rev_adj.entry(d).or_default().push(run.clone());
        }
    }

    let mut raw_waves: Vec<Vec<String>> = Vec::new();
    let mut remaining: BTreeSet<String> = row_by_run.keys().cloned().collect();

    while !remaining.is_empty() {
        let mut ready_now: Vec<String> = remaining
            .iter()
            .filter(|r| in_deg.get(*r).copied().unwrap_or(0) == 0)
            .cloned()
            .collect();
        if ready_now.is_empty() {
            let cycle_runs: Vec<String> = remaining.iter().cloned().collect();
            let first_line = cycle_runs
                .iter()
                .filter_map(|r| row_by_run.get(r).map(|row| row.line))
                .min()
                .unwrap_or(1);
            findings.push(SlicePlanFinding {
                path: path_str.clone(),
                line: first_line,
                code: "slice-dependency-cycle".to_string(),
                severity: "error".to_string(),
                message: format!(
                    "Dependency cycle in `## Runs` involving: {}.",
                    cycle_runs.join(", ")
                ),
            });
            break;
        }
        ready_now.sort();
        for r in &ready_now {
            remaining.remove(r);
            if let Some(children) = rev_adj.get(r) {
                for c in children {
                    if let Some(d) = in_deg.get_mut(c) {
                        *d = d.saturating_sub(1);
                    }
                }
            }
        }
        raw_waves.push(ready_now);
    }

    if has_owns {
        for wave_runs in &raw_waves {
            for i in 0..wave_runs.len() {
                for j in (i + 1)..wave_runs.len() {
                    let a = row_by_run[&wave_runs[i]];
                    let b = row_by_run[&wave_runs[j]];
                    'pair: for pa in &a.owns {
                        if !is_valid_owns_pattern(pa) {
                            continue;
                        }
                        for pb in &b.owns {
                            if !is_valid_owns_pattern(pb) {
                                continue;
                            }
                            if patterns_overlap(pa, pb) {
                                findings.push(SlicePlanFinding {
                                    path: path_str.clone(),
                                    line: b.line,
                                    code: "slice-owns-overlap".to_string(),
                                    severity: "error".to_string(),
                                    message: format!(
                                        "Concurrent runs `{}` and `{}` have overlapping `Owns` patterns (`{pa}` vs `{pb}`).",
                                        a.run, b.run
                                    ),
                                });
                                break 'pair;
                            }
                        }
                    }
                    let ca_set: HashSet<&str> =
                        a.contract_owns.iter().map(String::as_str).collect();
                    for cb in &b.contract_owns {
                        if ca_set.contains(cb.as_str()) {
                            findings.push(SlicePlanFinding {
                                path: path_str.clone(),
                                line: b.line,
                                code: "contract-owner-collision".to_string(),
                                severity: "error".to_string(),
                                message: format!(
                                    "Concurrent runs `{}` and `{}` both claim contract name `{cb}` in `Owns`.",
                                    a.run, b.run
                                ),
                            });
                        }
                    }
                }
            }
        }
    }

    findings.sort_by(|a, b| {
        a.line
            .cmp(&b.line)
            .then_with(|| a.code.cmp(&b.code))
            .then_with(|| a.message.cmp(&b.message))
    });

    if !findings.is_empty() {
        return SlicePlan {
            schema_version: SLICE_PLAN_SCHEMA_VERSION,
            present: true,
            has_owns,
            valid: false,
            mode: "serial",
            max_workers: MAX_PARALLEL_WORKERS,
            frozen_stage0_paths: frozen,
            ready: Vec::new(),
            blocked: Vec::new(),
            waves: Vec::new(),
            rollup_commands: Vec::new(),
            findings,
        };
    }

    let mut waves: Vec<SliceWave> = Vec::new();
    let mut has_journeys = false;
    for (idx, run_names) in raw_waves.into_iter().enumerate() {
        let mut entries: Vec<SliceWaveEntry> = run_names
            .into_iter()
            .map(|rn| {
                let row = row_by_run[&rn];
                if row
                    .owns
                    .iter()
                    .any(|p| p.contains("journeys") || p.contains("tests/J"))
                    || row.stories.iter().any(|s| s.starts_with('J'))
                {
                    has_journeys = true;
                }
                let verify_commands = build_verify_commands(&row.owns, &row.stories);
                let weight = estimate_weight(&row.stories, &row.owns);
                let brief = build_worker_brief(
                    &row.run,
                    &row.part,
                    &row.slice,
                    &row.stories,
                    &row.owns,
                    &row.contract_owns,
                    &verify_commands,
                );
                SliceWaveEntry {
                    run: row.run.clone(),
                    part: row.part.clone(),
                    slice: row.slice.clone(),
                    stories: row.stories.clone(),
                    needs: deps_by_run.get(&row.run).cloned().unwrap_or_default(),
                    owns: row.owns.clone(),
                    contract_owns: row.contract_owns.clone(),
                    shared_surfaces: row.shared_surfaces.clone(),
                    weight,
                    brief,
                    verify_commands,
                    split_from: None,
                }
            })
            .collect();
        if idx == 0 {
            entries = maybe_split_heavy_wave1(entries);
        } else {
            entries.sort_by(|a, b| b.weight.cmp(&a.weight).then_with(|| a.run.cmp(&b.run)));
        }
        waves.push(SliceWave {
            wave: idx + 1,
            slices: entries,
        });
    }

    let mode = compute_mode(&waves, true, hints);
    let ready = waves.first().map(|w| w.slices.clone()).unwrap_or_default();
    let mut blocked = Vec::new();
    for w in waves.iter().skip(1) {
        for s in &w.slices {
            blocked.push(BlockedSliceEntry {
                run: s.run.clone(),
                wave: w.wave,
                blocked_by: s.needs.clone(),
                weight: s.weight,
                owns: s.owns.clone(),
            });
        }
    }

    let mut rollup_commands = vec![
        "pdd lint --fix".to_string(),
        "pdd test --no-open".to_string(),
    ];
    if has_journeys {
        rollup_commands.push("pdd test --journeys --no-open".to_string());
    }

    let mut advisory_findings = Vec::new();
    if has_owns {
        let row_line: HashMap<&str, usize> =
            rows.iter().map(|r| (r.run.as_str(), r.line)).collect();
        for s in &ready {
            if s.stories.len() >= 6 && s.split_from.is_none() {
                advisory_findings.push(SlicePlanFinding {
                    path: path_str.clone(),
                    line: *row_line.get(s.run.as_str()).unwrap_or(&1),
                    code: "slice-overloaded".to_string(),
                    severity: "warn".to_string(),
                    message: format!(
                        "Slice `{}` packs {} Stories into one worker. Split it into balanced disjoint slices (<= 4 Stories each, explicit Owns paths, `Needs: —` when independent) before spawning.",
                        s.run,
                        s.stories.len()
                    ),
                });
            }
        }
    }

    SlicePlan {
        schema_version: SLICE_PLAN_SCHEMA_VERSION,
        present: true,
        has_owns,
        valid: true,
        mode,
        max_workers: MAX_PARALLEL_WORKERS,
        frozen_stage0_paths: frozen,
        ready,
        blocked,
        waves,
        rollup_commands,
        findings: advisory_findings,
    }
}

pub fn plan_slices(plan_text: Option<&str>, plan_path: Option<&str>) -> SlicePlan {
    plan_slices_with_hints(plan_text, plan_path, None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patterns_overlap_handles_globs_and_disjoint_paths() {
        assert!(patterns_overlap(
            "prompts/web/**",
            "prompts/web/home.prompt.md"
        ));
        assert!(patterns_overlap(
            "prompts/web/a*",
            "prompts/web/app.prompt.md"
        ));
        assert!(patterns_overlap("contracts/**", "contracts/orders.md"));
        assert!(!patterns_overlap("prompts/web/**", "prompts/api/**"));
        assert!(!patterns_overlap("tests/S1*.json", "tests/S2*.json"));
    }

    #[test]
    fn valid_plan_computes_waves_mode_and_splits_heavy_wave1() {
        let md = r#"# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns | Shared surfaces |
|---|---|---|---|---|---|---|
| R1-core | api | Core | S1, S2, S3 | plan PR | prompts/api/a.prompt.md, prompts/api/b.prompt.md, prompts/api/c.prompt.md, user_stories/api/**, tests/S1*.json | contracts/api.md |
| R2-web | web | Web | S4 | plan PR | prompts/web/home.prompt.md, user_stories/web/**, tests/S4*.json | contracts/api.md |
| R3-journeys | all | E2E | J1 | R1-core, R2-web | user_stories/journeys/**, tests/J*.json | contracts/api.md |
"#;
        let plan = plan_slices(Some(md), Some("product/plan.md"));
        assert!(plan.valid, "findings: {:?}", plan.findings);
        assert_eq!(plan.mode, "slices");
        assert_eq!(plan.waves.len(), 2);
        assert_eq!(plan.ready.len(), 3);
        assert!(plan
            .ready
            .iter()
            .any(|s| s.split_from.as_deref() == Some("R1-core")));
        assert_eq!(plan.blocked.len(), 1);
        assert_eq!(plan.blocked[0].run, "R3-journeys");
    }

    #[test]
    fn detects_overlap_stage0_and_cycle() {
        let bad = r#"# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
|---|---|---|---|---|---|
| R1 | api | A | S1 | R2 | prompts/api/**, contracts/shared.md |
| R2 | web | B | S2 | R1 | prompts/api/auth.prompt.md |
"#;
        let plan = plan_slices(Some(bad), None);
        assert!(!plan.valid);
        assert!(plan.waves.is_empty());
        let codes: Vec<&str> = plan.findings.iter().map(|f| f.code.as_str()).collect();
        assert!(codes.contains(&"slice-claims-frozen-stage0"), "{codes:?}");
        assert!(codes.contains(&"slice-dependency-cycle"), "{codes:?}");
    }

    #[test]
    fn detects_concurrent_contract_name_collision_in_owns() {
        let md = r#"# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
|---|---|---|---|---|---|
| R1 | api | A | S1 | plan PR | prompts/api/**, port:orders.create |
| R2 | worker | B | S2 | plan PR | prompts/worker/**, port:orders.create |
"#;
        let plan = plan_slices(Some(md), None);
        assert!(!plan.valid);
        assert!(plan
            .findings
            .iter()
            .any(|f| f.code == "contract-owner-collision"));
    }
}

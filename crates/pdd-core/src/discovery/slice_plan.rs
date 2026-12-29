// Prompt: prompts/cli/slice-plan.prompt.md

//! Pure offline parallel slice wave planner and disjoint ownership validator.
//!
//! Parses `product/plan.md ## Runs` (and optional repo inventory counts) with
//! zero AI and zero network calls, outputting topological waves, `mode`
//! (`serial` | `split` | `slices` | `invalid`), `ready`/`blocked` slices,
//! per-slice `weight`/`owns`/`brief` (worker-scoped lint), and safe
//! ownership-grouped heavy-slice splitting under cap 5.

use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};

pub const SLICE_PLAN_SCHEMA_VERSION: &str = "pdd.slices.v1";
pub const MAX_PARALLEL_WORKERS: usize = 5;

pub const FROZEN_STAGE0_PATHS: &[&str] = &[
    "product/",
    "contracts/",
    "pdd.json",
    "AGENTS.md",
    "CLAUDE.md",
    ".gitattributes",
    ".pdd/",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SlicePlanFinding {
    pub path: String,
    pub line: usize,
    pub code: String,
    pub category: String,
    pub severity: String,
    pub message: String,
    pub rerun: String,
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
    pub is_journey: bool,
    pub line: usize,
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
    pub plan_path: String,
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
    invalid_empty_owns_tokens: usize,
    contract_owns: Vec<String>,
    shared_surfaces: Vec<String>,
    is_journey: bool,
    is_journey_only: bool,
}

fn clean_token(raw: &str) -> String {
    let mut s = raw.trim();
    if s.len() >= 2 && s.starts_with('`') && s.ends_with('`') {
        s = &s[1..s.len() - 1];
    }
    s = s.trim();
    while let Some(rest) = s.strip_prefix("./") {
        s = rest;
    }
    s.to_string()
}

fn clean_run_or_label(raw: &str) -> String {
    let mut s = raw.trim();
    if s.len() >= 2 && s.starts_with('`') && s.ends_with('`') {
        s = &s[1..s.len() - 1];
    }
    s.trim().to_string()
}

fn is_contract_name_token(tok: &str) -> bool {
    tok.starts_with("port:") || tok.starts_with("record:") || tok.starts_with("state:")
}

fn has_windows_drive_prefix(pat: &str) -> bool {
    let bytes = pat.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':'
}

fn is_valid_owns_pattern(pat: &str) -> bool {
    if pat.is_empty()
        || pat.starts_with('/')
        || pat.starts_with('~')
        || has_windows_drive_prefix(pat)
        || pat.contains("//")
        || matches!(pat, "*" | "**" | "**/*")
    {
        return false;
    }
    if pat.bytes().any(|b| {
        b < 0x20
            || b == 0x7F
            || matches!(
                b,
                b'\\' | b'?' | b'[' | b']' | b'{' | b'}' | b'!' | b' ' | b'\t'
            )
    }) {
        return false;
    }
    let trimmed_dir = pat.strip_suffix('/').unwrap_or(pat);
    if trimmed_dir.is_empty() {
        return false;
    }
    for seg in trimmed_dir.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return false;
        }
        if seg.contains("**") && seg != "**" {
            return false;
        }
    }
    true
}

fn canonicalize_glob(raw: &str) -> String {
    let mut s = clean_token(raw);
    if s.ends_with('/') {
        s.push_str("**");
    }
    while s.contains("/**/**") {
        s = s.replace("/**/**", "/**");
    }
    s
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
            (Some(x), Some(y)) => x == y && go(i + 1, j + 1, ac, bc, memo),
            _ => false,
        };
        memo.insert((i, j), ans);
        ans
    }
    go(0, 0, &ac, &bc, &mut memo)
}

/// Pure, exact, case-sensitive, symmetric glob-pattern intersection test (`patterns_overlap`).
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

fn is_dash_or_empty(raw: &str) -> bool {
    let t = clean_run_or_label(raw);
    matches!(t.as_str(), "" | "-" | "—" | "–")
}

fn is_none_marker(raw: &str) -> bool {
    let lower = clean_run_or_label(raw).to_ascii_lowercase();
    matches!(lower.as_str(), "" | "-" | "—" | "–" | "none" | "n/a")
}

fn split_list_cell(raw: &str) -> Vec<String> {
    if is_none_marker(raw) {
        return Vec::new();
    }
    raw.split([',', ';'])
        .map(clean_run_or_label)
        .filter(|s| !s.is_empty() && !is_dash_or_empty(s))
        .collect()
}

fn split_needs_cell(raw: &str) -> Vec<String> {
    if raw.trim().is_empty() {
        return Vec::new();
    }
    raw.split([',', ';'])
        .map(clean_run_or_label)
        .filter(|s| !s.is_empty())
        .collect()
}

fn is_stage0_need_token(tok: &str) -> bool {
    let lower = tok.trim().to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "plan pr"
            | "stage 0"
            | "stage-0"
            | "stage0"
            | "prd"
            | "docs/prd.md"
            | "contracts"
            | "foundation"
            | "setup"
            | "none"
            | "n/a"
            | "na"
            | "-"
            | "—"
            | "–"
    )
}

fn is_journey_story_token(story: &str) -> bool {
    let lower = story.trim().to_ascii_lowercase();
    lower.contains("journeys/")
        || (lower.starts_with('j') && lower.as_bytes().get(1).is_some_and(u8::is_ascii_digit))
}

fn row_is_journey(part_tokens: &[String], stories: &[String]) -> bool {
    part_tokens.iter().any(|p| p.eq_ignore_ascii_case("all"))
        || stories.iter().any(|s| is_journey_story_token(s))
}

fn row_is_journey_only(part_tokens: &[String], stories: &[String]) -> bool {
    part_tokens.iter().any(|p| p.eq_ignore_ascii_case("all"))
        || (!stories.is_empty() && stories.iter().all(|s| is_journey_story_token(s)))
}

fn shell_quote_token(token: &str) -> String {
    if token
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '/' | '.' | '-' | '_' | ':' | '@' | '+'))
    {
        token.to_string()
    } else {
        format!("'{}'", token.replace('\'', "'\\''"))
    }
}

/// Convert an `Owns` pattern into a concrete, non-glob repo-relative path or directory
/// prefix accepted by `pdd lint` (`scope.rs` does not expand globs).
fn concrete_non_glob_target(pat: &str) -> Option<String> {
    let trimmed = pat.trim().trim_end_matches('/');
    if trimmed.is_empty() {
        return None;
    }
    if !trimmed.contains('*') && !trimmed.contains('?') {
        return Some(trimmed.to_string());
    }
    let mut prefix_segs = Vec::new();
    for seg in trimmed.split('/') {
        if seg.contains('*') || seg.contains('?') {
            break;
        }
        if !seg.is_empty() {
            prefix_segs.push(seg);
        }
    }
    if prefix_segs.is_empty() {
        None
    } else {
        Some(prefix_segs.join("/"))
    }
}

fn is_story_or_test_own(pat: &str) -> bool {
    let lower = pat.to_ascii_lowercase();
    lower.starts_with("user_stories/")
        || lower == "user_stories"
        || lower.starts_with("tests/")
        || lower == "tests"
        || lower.starts_with("test/")
        || lower == "test"
        || lower.ends_with(".json")
}

fn is_draft_prompt_or_view_own(pat: &str) -> bool {
    let lower = pat.to_ascii_lowercase();
    lower.starts_with("prompts/")
        || lower == "prompts"
        || lower.ends_with(".prompt.md")
        || lower.starts_with("views/")
        || lower == "views"
        || lower.starts_with("design/")
        || lower == "design"
        || lower.ends_with(".ui.svg")
}

fn lint_targets_from_owns(owns: &[String]) -> Vec<String> {
    // Prefer prompt and view/design paths for the draft-phase lint command so workers do not
    // fail with exit 2 on Stories/tests they have not written yet.
    let mut targets: Vec<String> = Vec::new();
    for pat in owns.iter().filter(|p| is_draft_prompt_or_view_own(p)) {
        if let Some(candidate) = concrete_non_glob_target(pat) {
            let quoted = shell_quote_token(&candidate);
            if !targets.contains(&quoted) {
                targets.push(quoted);
            }
        }
    }
    if !targets.is_empty() {
        return targets;
    }
    // If the slice owns no prompt/view paths (e.g. a dedicated journeys/test or code-only slice),
    // target concrete non-glob owned paths or dedicated subdirectories (depth >= 2 for story/test dirs).
    for pat in owns {
        if let Some(candidate) = concrete_non_glob_target(pat) {
            let is_broad_root = matches!(candidate.as_str(), "tests" | "test" | "user_stories");
            if is_broad_root {
                continue;
            }
            let quoted = shell_quote_token(&candidate);
            if !targets.contains(&quoted) {
                targets.push(quoted);
            }
        }
    }
    targets
}

fn build_lint_command(owns: &[String], has_owns: bool) -> Option<String> {
    if !has_owns {
        return Some("pdd lint --diff".to_string());
    }
    let targets = lint_targets_from_owns(owns);
    if targets.is_empty() {
        None
    } else {
        Some(format!("pdd lint {}", targets.join(" ")))
    }
}

fn own_test_targets(owns: &[String]) -> Vec<String> {
    let mut test_files: Vec<String> = Vec::new();
    let mut story_files: Vec<String> = Vec::new();
    for pat in owns {
        if !is_story_or_test_own(pat) {
            continue;
        }
        let Some(candidate) = concrete_non_glob_target(pat) else {
            continue;
        };
        // Never collapse `tests/S1*.json` into root `tests` (which would run other workers' tests).
        // Only accept exact files or dedicated subdirectories (depth >= 2).
        let is_exact = !pat.contains('*') && !pat.contains('?');
        let has_subdir = candidate.contains('/');
        if !is_exact && !has_subdir {
            continue;
        }
        if matches!(candidate.as_str(), "tests" | "test" | "user_stories") {
            continue;
        }
        let quoted = shell_quote_token(&candidate);
        let lower = candidate.to_ascii_lowercase();
        if lower.starts_with("tests/") || lower.starts_with("test/") || lower.ends_with(".json") {
            if !test_files.contains(&quoted) {
                test_files.push(quoted);
            }
        } else if !story_files.contains(&quoted) {
            story_files.push(quoted);
        }
    }
    if !test_files.is_empty() {
        test_files
    } else {
        story_files
    }
}

fn build_verify_commands(
    owns: &[String],
    stories: &[String],
    has_owns: bool,
    is_journey_only: bool,
) -> Vec<String> {
    let mut cmds = Vec::new();
    if let Some(lint_cmd) = build_lint_command(owns, has_owns) {
        cmds.push(lint_cmd);
    }
    if is_journey_only {
        cmds.push("pdd test --journeys --no-open".to_string());
    } else {
        let own_targets = own_test_targets(owns);
        if !own_targets.is_empty() {
            cmds.push(format!("pdd test --no-open {}", own_targets.join(" ")));
        } else {
            let concrete_stories: Vec<String> = stories
                .iter()
                .filter(|s| !s.contains('*') && !s.contains('?') && !s.contains(".."))
                .map(|s| shell_quote_token(s))
                .collect();
            if !concrete_stories.is_empty() {
                cmds.push(format!("pdd test --no-open {}", concrete_stories.join(" ")));
            }
        }
    }
    cmds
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
    let lint_cmd = verify_commands
        .iter()
        .find(|c| c.starts_with("pdd lint"))
        .map(String::as_str)
        .unwrap_or("pdd lint --contracts");
    parts.push(format!(
        "Workflow: draft prompts + views -> run `{lint_cmd}` until clean -> draft Stories + tests from PRD/contracts (never copy guesses from prompts) -> run slice verify commands. Never spawn subagents (`depth <= 1`) or edit outside `Owns` / Stage 0 contracts."
    ));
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

fn is_prompt_own_pattern(pat: &str) -> bool {
    (pat.starts_with("prompts/") || pat.ends_with(".prompt.md"))
        && !pat.ends_with("/views/**")
        && !pat.contains("/views/")
        && !pat.ends_with(".ui.svg")
}

/// Extract a lowercase canonical ownership stem for a prompt pattern like
/// `prompts/api/orders.prompt.md` -> `Some("orders")` or `prompts/web/catalog*` -> `Some("catalog")`.
/// Returns `None` for broad catch-all patterns like `prompts/**` or `prompts/api/**`.
fn prompt_group_stem(pat: &str) -> Option<String> {
    let trimmed = pat.trim_end_matches('/');
    let base = trimmed.rsplit('/').next().unwrap_or(trimmed);
    if base.is_empty() || base == "*" || base == "**" {
        return None;
    }
    let stem = base
        .strip_suffix(".prompt.md")
        .or_else(|| base.strip_suffix(".md"))
        .unwrap_or(base)
        .trim_end_matches('*')
        .trim_end_matches(['-', '_', '.']);
    let norm = stem.to_ascii_lowercase();
    if norm.is_empty() {
        None
    } else {
        Some(norm)
    }
}

/// Extract candidate ownership tokens from a Story ID, file path, or contract name token.
fn extract_match_stem_and_tokens(raw: &str) -> (String, Vec<String>) {
    let cleaned = raw
        .trim()
        .strip_prefix("port:")
        .or_else(|| raw.trim().strip_prefix("record:"))
        .or_else(|| raw.trim().strip_prefix("state:"))
        .unwrap_or(raw.trim());
    let no_dir = cleaned.trim_end_matches('/').trim_end_matches("/**");
    let base = no_dir.rsplit('/').next().unwrap_or(no_dir);
    let stripped = base
        .strip_suffix(".prompt.md")
        .or_else(|| base.strip_suffix(".ui.svg"))
        .or_else(|| base.strip_suffix(".json"))
        .or_else(|| base.strip_suffix(".md"))
        .unwrap_or(base)
        .trim_end_matches('*')
        .trim_end_matches(['-', '_', '.']);
    let stem = stripped.to_ascii_lowercase();
    let tokens: Vec<String> = stem
        .split(['-', '_', '.', '/', '*'])
        .filter(|t| !t.is_empty())
        .map(str::to_string)
        .collect();
    (stem, tokens)
}

fn stem_matches_group(raw: &str, group_stem: &str) -> bool {
    let (stem, tokens) = extract_match_stem_and_tokens(raw);
    if stem.is_empty() || group_stem.is_empty() {
        return false;
    }
    if stem == group_stem {
        return true;
    }
    if let Some(rest) = stem.strip_prefix(group_stem) {
        if rest.starts_with(['-', '_', '.']) {
            return true;
        }
    }
    if let Some(rest) = stem.strip_suffix(group_stem) {
        if rest.ends_with(['-', '_', '.']) {
            return true;
        }
    }
    tokens.iter().any(|t| t == group_stem)
}

fn pattern_matches_story(pat: &str, story: &str) -> bool {
    let (pat_stem, _pat_tokens) = extract_match_stem_and_tokens(pat);
    let (story_stem, _story_tokens) = extract_match_stem_and_tokens(story);
    if pat_stem.is_empty() || story_stem.is_empty() {
        return false;
    }
    if pat_stem == story_stem {
        return true;
    }
    if let Some(rest) = pat_stem.strip_prefix(&story_stem) {
        if rest.is_empty() || rest.starts_with(['-', '_', '.']) {
            return true;
        }
    }
    if let Some(rest) = story_stem.strip_prefix(&pat_stem) {
        if rest.starts_with(['-', '_', '.']) {
            return true;
        }
    }
    false
}

#[derive(Debug, Clone)]
struct OwnershipGroup {
    stem: String,
    owns: Vec<String>,
    stories: Vec<String>,
    contract_owns: Vec<String>,
}

/// Group prompt patterns with their matching owned files, Stories, tests, and contract
/// tokens before splitting so a Story and its tests NEVER split across different workers.
/// Returns `None` if the slice contains ambiguous/shared patterns or unattributable Stories.
fn try_group_for_safe_split(orig: &SliceWaveEntry) -> Option<(OwnershipGroup, OwnershipGroup)> {
    let (prompt_owns, other_owns): (Vec<String>, Vec<String>) = orig
        .owns
        .iter()
        .cloned()
        .partition(|p| is_prompt_own_pattern(p));
    if prompt_owns.len() < 3 {
        return None;
    }

    let mut groups: Vec<OwnershipGroup> = Vec::new();
    let mut group_idx_by_stem: HashMap<String, usize> = HashMap::new();
    for pat in prompt_owns {
        let stem = prompt_group_stem(&pat)?;
        if let Some(&idx) = group_idx_by_stem.get(&stem) {
            groups[idx].owns.push(pat);
        } else {
            let idx = groups.len();
            group_idx_by_stem.insert(stem.clone(), idx);
            groups.push(OwnershipGroup {
                stem,
                owns: vec![pat],
                stories: Vec::new(),
                contract_owns: Vec::new(),
            });
        }
    }

    if groups.len() < 2 {
        return None;
    }

    // 1. Attribute every Story to a unique prompt group by stem/token match.
    for story in &orig.stories {
        let matches: Vec<usize> = groups
            .iter()
            .enumerate()
            .filter_map(|(idx, g)| stem_matches_group(story, &g.stem).then_some(idx))
            .collect();
        if matches.len() != 1 {
            return None;
        }
        groups[matches[0]].stories.push(story.clone());
    }

    // 2. Attribute every non-prompt owned pattern (user_stories, tests, views, src) to a
    //    unique group — matching either the group's stem or a Story assigned to that group.
    for pat in &other_owns {
        // Broad catch-all folder globs like `user_stories/api/**` or `tests/api/` cannot be
        // safely attributed to a single prompt group unless the folder itself matches one group.
        let matches: Vec<usize> = groups
            .iter()
            .enumerate()
            .filter_map(|(idx, g)| {
                let by_stem = stem_matches_group(pat, &g.stem);
                let by_story = g.stories.iter().any(|s| pattern_matches_story(pat, s));
                (by_stem || by_story).then_some(idx)
            })
            .collect();
        if matches.len() != 1 {
            return None;
        }
        groups[matches[0]].owns.push(pat.clone());
    }

    // 3. Attribute every contract_owns token to a unique group.
    for tok in &orig.contract_owns {
        let matches: Vec<usize> = groups
            .iter()
            .enumerate()
            .filter_map(|(idx, g)| stem_matches_group(tok, &g.stem).then_some(idx))
            .collect();
        if matches.len() != 1 {
            return None;
        }
        groups[matches[0]].contract_owns.push(tok.clone());
    }

    // 4. Merge any two groups whose owned patterns or contract names overlap so a glob
    //    like `prompts/pay*` and `prompts/payroll.prompt.md` (or `tests/S1*.json` and
    //    `tests/S10*.json`) can NEVER land on different workers.
    let mut merged = true;
    while merged {
        merged = false;
        'outer: for i in 0..groups.len() {
            for j in (i + 1)..groups.len() {
                let owns_collide = groups[i]
                    .owns
                    .iter()
                    .any(|a| groups[j].owns.iter().any(|b| patterns_overlap(a, b)));
                let contracts_collide = groups[i]
                    .contract_owns
                    .iter()
                    .any(|a| groups[j].contract_owns.contains(a));
                if owns_collide || contracts_collide {
                    let other = groups.remove(j);
                    groups[i].owns.extend(other.owns);
                    groups[i].stories.extend(other.stories);
                    groups[i].contract_owns.extend(other.contract_owns);
                    merged = true;
                    break 'outer;
                }
            }
        }
    }

    if groups.len() < 2 {
        return None;
    }

    let mid = groups.len().div_ceil(2);
    let mut left = OwnershipGroup {
        stem: "a".to_string(),
        owns: Vec::new(),
        stories: Vec::new(),
        contract_owns: Vec::new(),
    };
    let mut right = OwnershipGroup {
        stem: "b".to_string(),
        owns: Vec::new(),
        stories: Vec::new(),
        contract_owns: Vec::new(),
    };
    for (idx, g) in groups.into_iter().enumerate() {
        let dst = if idx < mid { &mut left } else { &mut right };
        dst.owns.extend(g.owns);
        dst.stories.extend(g.stories);
        dst.contract_owns.extend(g.contract_owns);
    }
    if left.owns.is_empty() || right.owns.is_empty() {
        return None;
    }
    // Final strict disjointness check across the two resulting halves.
    if left
        .owns
        .iter()
        .any(|a| right.owns.iter().any(|b| patterns_overlap(a, b)))
        || left
            .contract_owns
            .iter()
            .any(|a| right.contract_owns.contains(a))
        || left.stories.iter().any(|s| right.stories.contains(s))
    {
        return None;
    }
    Some((left, right))
}

fn reserve_split_run_ids(base: &str, used_ids: &mut HashSet<String>) -> (String, String) {
    for suffix_num in 0usize.. {
        let (cand_a, cand_b) = if suffix_num == 0 {
            (format!("{base}-a"), format!("{base}-b"))
        } else {
            let n = suffix_num + 1;
            (format!("{base}-a{n}"), format!("{base}-b{n}"))
        };
        if !used_ids.contains(&cand_a) && !used_ids.contains(&cand_b) {
            used_ids.insert(cand_a.clone());
            used_ids.insert(cand_b.clone());
            return (cand_a, cand_b);
        }
    }
    unreachable!("unbounded suffix search always finds unused IDs")
}

fn maybe_split_heavy_wave1(
    mut wave1: Vec<SliceWaveEntry>,
    has_owns: bool,
    used_run_ids: &mut HashSet<String>,
) -> (Vec<SliceWaveEntry>, HashMap<String, Vec<String>>) {
    let mut skipped: HashSet<String> = HashSet::new();
    let mut split_replacements: HashMap<String, Vec<String>> = HashMap::new();
    while wave1.len() < MAX_PARALLEL_WORKERS {
        // Choose heaviest unsplit candidate deterministically without disturbing final table order.
        let candidate_idx = wave1
            .iter()
            .enumerate()
            .filter(|(_, entry)| {
                entry.split_from.is_none()
                    && !skipped.contains(&entry.run)
                    && entry
                        .owns
                        .iter()
                        .filter(|p| is_prompt_own_pattern(p))
                        .count()
                        >= 3
            })
            .max_by(|(_, a), (_, b)| a.weight.cmp(&b.weight).then_with(|| b.run.cmp(&a.run)))
            .map(|(idx, _)| idx);
        let Some(idx) = candidate_idx else {
            break;
        };
        let Some((group_a, group_b)) = try_group_for_safe_split(&wave1[idx]) else {
            skipped.insert(wave1[idx].run.clone());
            continue;
        };
        // Verify neither generated half overlaps any sibling wave-1 worker.
        let sibling_overlap = wave1.iter().enumerate().any(|(other_idx, other)| {
            other_idx != idx
                && (group_a
                    .owns
                    .iter()
                    .chain(group_b.owns.iter())
                    .any(|p| other.owns.iter().any(|q| patterns_overlap(p, q)))
                    || group_a
                        .contract_owns
                        .iter()
                        .chain(group_b.contract_owns.iter())
                        .any(|c| other.contract_owns.contains(c)))
        });
        if sibling_overlap {
            skipped.insert(wave1[idx].run.clone());
            continue;
        }

        let orig = wave1.remove(idx);
        let (run_a, run_b) = reserve_split_run_ids(&orig.run, used_run_ids);
        let orig_parts: Vec<String> = split_list_cell(&orig.part);
        let is_journey_a = row_is_journey(&orig_parts, &group_a.stories);
        let is_journey_b = row_is_journey(&orig_parts, &group_b.stories);
        let is_journey_only_a = row_is_journey_only(&orig_parts, &group_a.stories);
        let is_journey_only_b = row_is_journey_only(&orig_parts, &group_b.stories);
        let vc_a =
            build_verify_commands(&group_a.owns, &group_a.stories, has_owns, is_journey_only_a);
        let vc_b =
            build_verify_commands(&group_b.owns, &group_b.stories, has_owns, is_journey_only_b);
        split_replacements.insert(orig.run.clone(), vec![run_a.clone(), run_b.clone()]);
        let w_a = estimate_weight(&group_a.stories, &group_a.owns);
        let w_b = estimate_weight(&group_b.stories, &group_b.owns);
        let brief_a = build_worker_brief(
            &run_a,
            &orig.part,
            &orig.slice,
            &group_a.stories,
            &group_a.owns,
            &group_a.contract_owns,
            &vc_a,
        );
        let brief_b = build_worker_brief(
            &run_b,
            &orig.part,
            &orig.slice,
            &group_b.stories,
            &group_b.owns,
            &group_b.contract_owns,
            &vc_b,
        );
        let entry_a = SliceWaveEntry {
            run: run_a,
            part: orig.part.clone(),
            slice: orig.slice.clone(),
            stories: group_a.stories,
            needs: orig.needs.clone(),
            owns: group_a.owns,
            contract_owns: group_a.contract_owns,
            shared_surfaces: orig.shared_surfaces.clone(),
            is_journey: is_journey_a,
            line: orig.line,
            weight: w_a,
            brief: brief_a,
            verify_commands: vc_a,
            split_from: Some(orig.run.clone()),
        };
        let entry_b = SliceWaveEntry {
            run: run_b,
            part: orig.part,
            slice: orig.slice,
            stories: group_b.stories,
            needs: orig.needs,
            owns: group_b.owns,
            contract_owns: group_b.contract_owns,
            shared_surfaces: orig.shared_surfaces,
            is_journey: is_journey_b,
            line: orig.line,
            weight: w_b,
            brief: brief_b,
            verify_commands: vc_b,
            split_from: Some(orig.run),
        };
        wave1.insert(idx, entry_b);
        wave1.insert(idx, entry_a);
    }
    (wave1, split_replacements)
}

/// Tarjan's strongly connected components over canonical runs (`run -> need`).
fn find_cyclic_sccs(
    canonical_runs: &[String],
    deps_by_run: &BTreeMap<String, Vec<String>>,
) -> Vec<Vec<String>> {
    struct TarjanState<'a> {
        deps: &'a BTreeMap<String, Vec<String>>,
        index: usize,
        indices: HashMap<String, usize>,
        lowlink: HashMap<String, usize>,
        stack: Vec<String>,
        on_stack: HashSet<String>,
        sccs: Vec<Vec<String>>,
    }

    fn strongconnect(v: &str, st: &mut TarjanState<'_>) {
        st.indices.insert(v.to_string(), st.index);
        st.lowlink.insert(v.to_string(), st.index);
        st.index += 1;
        st.stack.push(v.to_string());
        st.on_stack.insert(v.to_string());

        let neighbors = st.deps.get(v).cloned().unwrap_or_default();
        for w in neighbors {
            if !st.indices.contains_key(&w) {
                strongconnect(&w, st);
                let lw = st.lowlink[&w];
                let lv = st.lowlink.get_mut(v).unwrap();
                if lw < *lv {
                    *lv = lw;
                }
            } else if st.on_stack.contains(&w) {
                let iw = st.indices[&w];
                let lv = st.lowlink.get_mut(v).unwrap();
                if iw < *lv {
                    *lv = iw;
                }
            }
        }

        if st.lowlink[v] == st.indices[v] {
            let mut comp = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(&w);
                let done = w == v;
                comp.push(w);
                if done {
                    break;
                }
            }
            if comp.len() >= 2
                || (comp.len() == 1
                    && st
                        .deps
                        .get(&comp[0])
                        .is_some_and(|ds| ds.contains(&comp[0])))
            {
                st.sccs.push(comp);
            }
        }
    }

    let mut state = TarjanState {
        deps: deps_by_run,
        index: 0,
        indices: HashMap::new(),
        lowlink: HashMap::new(),
        stack: Vec::new(),
        on_stack: HashSet::new(),
        sccs: Vec::new(),
    };
    for run in canonical_runs {
        if !state.indices.contains_key(run) {
            strongconnect(run, &mut state);
        }
    }
    state.sccs
}

fn format_scc_cycle(
    scc: &[String],
    row_by_run: &BTreeMap<String, &ParsedRunRow>,
    deps_by_run: &BTreeMap<String, Vec<String>>,
) -> (usize, String) {
    let scc_set: HashSet<&str> = scc.iter().map(String::as_str).collect();
    let start = scc
        .iter()
        .min_by_key(|r| (row_by_run[*r].line, r.as_str()))
        .expect("non-empty SCC");
    let start_line = row_by_run[start].line;

    let mut path: Vec<String> = vec![start.clone()];
    let mut pos: HashMap<String, usize> = HashMap::from([(start.clone(), 0)]);
    let mut cur = start.as_str();
    while let Some(next) = deps_by_run
        .get(cur)
        .and_then(|ds| ds.iter().find(|d| scc_set.contains(d.as_str())))
    {
        if let Some(&loop_idx) = pos.get(next) {
            let mut cycle = path[loop_idx..].to_vec();
            cycle.push(next.clone());
            return (start_line, cycle.join(" -> "));
        }
        pos.insert(next.clone(), path.len());
        path.push(next.clone());
        cur = next.as_str();
    }
    (start_line, path.join(" -> "))
}

fn compute_transitive_ancestors(
    canonical_runs: &[String],
    deps_by_run: &BTreeMap<String, Vec<String>>,
) -> HashMap<String, HashSet<String>> {
    let mut ancestors: HashMap<String, HashSet<String>> = HashMap::new();
    for run in canonical_runs {
        let mut seen = HashSet::new();
        let mut stack: Vec<String> = deps_by_run.get(run).cloned().unwrap_or_default();
        while let Some(cur) = stack.pop() {
            if seen.insert(cur.clone()) {
                if let Some(ds) = deps_by_run.get(&cur) {
                    for d in ds {
                        if !seen.contains(d) {
                            stack.push(d.clone());
                        }
                    }
                }
            }
        }
        ancestors.insert(run.clone(), seen);
    }
    ancestors
}

fn compute_wave_number(
    run: &str,
    deps_by_run: &BTreeMap<String, Vec<String>>,
    memo: &mut HashMap<String, usize>,
) -> usize {
    if let Some(&w) = memo.get(run) {
        return w;
    }
    let deps = deps_by_run.get(run).map(Vec::as_slice).unwrap_or(&[]);
    let w = if deps.is_empty() {
        1
    } else {
        1 + deps
            .iter()
            .map(|d| compute_wave_number(d, deps_by_run, memo))
            .max()
            .unwrap_or(0)
    };
    memo.insert(run.to_string(), w);
    w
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
        plan_path: path_str.clone(),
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

    let Some(text) = plan_text.filter(|s| !s.trim().is_empty()) else {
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
        let run_raw = get(Some(run_idx));
        if is_dash_or_empty(&run_raw) {
            continue;
        }
        let run = clean_run_or_label(&run_raw);
        let part_raw = get(col_part);
        let part_tokens = split_list_cell(&part_raw);
        let part = clean_run_or_label(&part_raw);
        let slice_raw = get(col_slice);
        let slice = if is_dash_or_empty(&slice_raw) {
            String::new()
        } else {
            slice_raw
        };
        let stories = split_list_cell(&get(col_stories));
        let needs_raw = split_needs_cell(&get(col_needs));
        let owns_raw = get(col_owns);
        let mut owns = Vec::new();
        let mut contract_owns = Vec::new();
        let mut invalid_empty_owns_tokens = 0usize;
        if has_owns && !is_none_marker(&owns_raw) {
            for raw_tok in owns_raw.split([',', ';']) {
                let trimmed = raw_tok.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let cleaned = clean_token(trimmed);
                if cleaned.is_empty() {
                    invalid_empty_owns_tokens += 1;
                } else if is_contract_name_token(&cleaned) {
                    contract_owns.push(cleaned);
                } else {
                    owns.push(cleaned);
                }
            }
        }
        let shared_surfaces = split_list_cell(&get(col_shared));
        let is_journey = row_is_journey(&part_tokens, &stories);
        let is_journey_only = row_is_journey_only(&part_tokens, &stories);
        rows.push(ParsedRunRow {
            line: *line_no,
            run,
            part,
            slice,
            stories,
            needs_raw,
            owns_raw,
            owns,
            invalid_empty_owns_tokens,
            contract_owns,
            shared_surfaces,
            is_journey,
            is_journey_only,
        });
    }

    if rows.is_empty() {
        return empty_plan(false, false);
    }

    let make_finding =
        |line: usize, code: &str, severity: &str, message: String| SlicePlanFinding {
            path: path_str.clone(),
            line,
            code: code.to_string(),
            category: "slice plan".to_string(),
            severity: severity.to_string(),
            message,
            rerun: "pdd lint".to_string(),
        };

    let mut findings: Vec<SlicePlanFinding> = Vec::new();
    let mut seen_runs: HashMap<String, usize> = HashMap::new();
    let mut canonical_rows: Vec<&ParsedRunRow> = Vec::new();
    let mut row_by_run: BTreeMap<String, &ParsedRunRow> = BTreeMap::new();
    for row in &rows {
        if let Some(&first_line) = seen_runs.get(&row.run) {
            findings.push(make_finding(
                row.line,
                "slice-duplicate-run",
                "error",
                format!(
                    "Duplicate run `{}` in `## Runs` (first declared on line {first_line}).",
                    row.run
                ),
            ));
        } else {
            seen_runs.insert(row.run.clone(), row.line);
            canonical_rows.push(row);
            row_by_run.insert(row.run.clone(), row);
        }
    }

    let canonical_run_ids: Vec<String> = canonical_rows.iter().map(|r| r.run.clone()).collect();

    let mut deps_by_run: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for row in &canonical_rows {
        let mut deps = Vec::new();
        for need in &row.needs_raw {
            if row_by_run.contains_key(need) {
                if !deps.contains(need) {
                    deps.push(need.clone());
                }
            } else if is_stage0_need_token(need) {
                continue;
            } else if !has_owns && need.contains(char::is_whitespace) {
                findings.push(make_finding(
                    row.line,
                    "slice-unknown-need",
                    "warning",
                    format!(
                        "Legacy plan run `{}` lists prose prerequisite `{need}` in `Needs` without an `Owns` column.",
                        row.run
                    ),
                ));
            } else {
                findings.push(make_finding(
                    row.line,
                    "slice-unknown-need",
                    "error",
                    format!(
                        "Run `{}` lists unknown prerequisite `{need}` in `Needs`.",
                        row.run
                    ),
                ));
            }
        }
        deps_by_run.insert(row.run.clone(), deps);
    }

    if has_owns {
        for row in &canonical_rows {
            if is_none_marker(&row.owns_raw)
                || (row.owns.is_empty()
                    && row.contract_owns.is_empty()
                    && row.invalid_empty_owns_tokens == 0)
            {
                findings.push(make_finding(
                    row.line,
                    "slice-empty-owns",
                    "error",
                    format!(
                        "Run `{}` has an empty `Owns` cell; list exclusive owned path patterns.",
                        row.run
                    ),
                ));
                continue;
            }
            for _ in 0..row.invalid_empty_owns_tokens {
                findings.push(make_finding(
                    row.line,
                    "slice-invalid-owns-path",
                    "error",
                    format!(
                        "Run `{}` has an invalid empty `Owns` path pattern.",
                        row.run
                    ),
                ));
            }
            for pat in &row.owns {
                if !is_valid_owns_pattern(pat) {
                    findings.push(make_finding(
                        row.line,
                        "slice-invalid-owns-path",
                        "error",
                        format!(
                            "Run `{}` has invalid `Owns` pattern `{pat}` (must be a safe repo-relative POSIX pattern without `..`, leading `/`, `?`, `[]`, `{{}}`, `!`, whitespace, or bare `*`/`**`).",
                            row.run
                        ),
                    ));
                    continue;
                }
                for stage0 in FROZEN_STAGE0_PATHS {
                    if patterns_overlap(pat, stage0) {
                        findings.push(make_finding(
                            row.line,
                            "slice-claims-frozen-stage0",
                            "error",
                            format!(
                                "Run `{}` claims frozen Stage 0 path `{pat}` (overlaps `{stage0}`). Only the coordinator edits Stage 0 contracts.",
                                row.run
                            ),
                        ));
                        break;
                    }
                }
            }
        }
    }

    for scc in find_cyclic_sccs(&canonical_run_ids, &deps_by_run) {
        let (line, cycle_str) = format_scc_cycle(&scc, &row_by_run, &deps_by_run);
        findings.push(make_finding(
            line,
            "slice-dependency-cycle",
            "error",
            format!("Dependency cycle in `## Runs`: {cycle_str}."),
        ));
    }

    if has_owns {
        let ancestors = compute_transitive_ancestors(&canonical_run_ids, &deps_by_run);
        for i in 0..canonical_rows.len() {
            for j in (i + 1)..canonical_rows.len() {
                let a = canonical_rows[i];
                let b = canonical_rows[j];
                let ordered = ancestors
                    .get(&a.run)
                    .is_some_and(|set| set.contains(&b.run))
                    || ancestors
                        .get(&b.run)
                        .is_some_and(|set| set.contains(&a.run));
                if ordered {
                    continue;
                }
                let report_line = a.line.max(b.line);
                'pair: for pa in &a.owns {
                    if !is_valid_owns_pattern(pa) {
                        continue;
                    }
                    for pb in &b.owns {
                        if !is_valid_owns_pattern(pb) {
                            continue;
                        }
                        if patterns_overlap(pa, pb) {
                            findings.push(make_finding(
                                report_line,
                                "slice-owns-overlap",
                                "error",
                                format!(
                                    "Concurrent runs `{}` and `{}` have overlapping `Owns` patterns (`{pa}` vs `{pb}`).",
                                    a.run, b.run
                                ),
                            ));
                            break 'pair;
                        }
                    }
                }
                let ca_set: HashSet<&str> = a.contract_owns.iter().map(String::as_str).collect();
                for cb in &b.contract_owns {
                    if ca_set.contains(cb.as_str()) {
                        findings.push(make_finding(
                            report_line,
                            "contract-owner-collision",
                            "error",
                            format!(
                                "Concurrent runs `{}` and `{}` both claim contract name `{cb}` in `Owns`.",
                                a.run, b.run
                            ),
                        ));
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

    let has_errors = findings.iter().any(|f| f.severity == "error");
    if has_errors {
        return SlicePlan {
            schema_version: SLICE_PLAN_SCHEMA_VERSION,
            plan_path: path_str,
            present: true,
            has_owns,
            valid: false,
            mode: "invalid",
            max_workers: MAX_PARALLEL_WORKERS,
            frozen_stage0_paths: frozen,
            ready: Vec::new(),
            blocked: Vec::new(),
            waves: Vec::new(),
            rollup_commands: Vec::new(),
            findings,
        };
    }

    let mut wave_memo: HashMap<String, usize> = HashMap::new();
    let mut wave_buckets: BTreeMap<usize, Vec<&ParsedRunRow>> = BTreeMap::new();
    for row in &canonical_rows {
        let w = compute_wave_number(&row.run, &deps_by_run, &mut wave_memo);
        wave_buckets.entry(w).or_default().push(*row);
    }

    let mut used_run_ids: HashSet<String> = canonical_run_ids.iter().cloned().collect();
    let mut split_replacements: HashMap<String, Vec<String>> = HashMap::new();
    let mut waves: Vec<SliceWave> = Vec::new();
    let mut has_journeys = false;
    for (wave_num, bucket) in wave_buckets {
        let mut entries: Vec<SliceWaveEntry> = bucket
            .into_iter()
            .map(|row| {
                if row.is_journey {
                    has_journeys = true;
                }
                let verify_commands =
                    build_verify_commands(&row.owns, &row.stories, has_owns, row.is_journey_only);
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
                    is_journey: row.is_journey,
                    line: row.line,
                    weight,
                    brief,
                    verify_commands,
                    split_from: None,
                }
            })
            .collect();
        if wave_num == 1 {
            let (split_entries, replacements) =
                maybe_split_heavy_wave1(entries, has_owns, &mut used_run_ids);
            entries = split_entries;
            split_replacements = replacements;
        }
        waves.push(SliceWave {
            wave: wave_num,
            slices: entries,
        });
    }

    // Rewrite downstream `needs` references from split parents to their generated child IDs.
    if !split_replacements.is_empty() {
        for wave in waves.iter_mut().skip(1) {
            for slice in &mut wave.slices {
                let mut updated = Vec::new();
                for dep in &slice.needs {
                    if let Some(children) = split_replacements.get(dep) {
                        for child in children {
                            if !updated.contains(child) {
                                updated.push(child.clone());
                            }
                        }
                    } else if !updated.contains(dep) {
                        updated.push(dep.clone());
                    }
                }
                slice.needs = updated;
            }
        }
    }

    // Final post-split overlap validation across all unordered concurrent worker pairs.
    if has_owns {
        let final_slices: Vec<&SliceWaveEntry> =
            waves.iter().flat_map(|w| w.slices.iter()).collect();
        let final_ids: Vec<String> = final_slices.iter().map(|s| s.run.clone()).collect();
        let final_deps: BTreeMap<String, Vec<String>> = final_slices
            .iter()
            .map(|s| (s.run.clone(), s.needs.clone()))
            .collect();
        let final_ancestors = compute_transitive_ancestors(&final_ids, &final_deps);
        let mut post_errors = Vec::new();
        for i in 0..final_slices.len() {
            for j in (i + 1)..final_slices.len() {
                let a = final_slices[i];
                let b = final_slices[j];
                let ordered = final_ancestors
                    .get(&a.run)
                    .is_some_and(|anc| anc.contains(&b.run))
                    || final_ancestors
                        .get(&b.run)
                        .is_some_and(|anc| anc.contains(&a.run));
                if ordered {
                    continue;
                }
                for pa in &a.owns {
                    for pb in &b.owns {
                        if patterns_overlap(pa, pb) {
                            post_errors.push(make_finding(
                                a.line.max(b.line),
                                "slice-owns-overlap",
                                "error",
                                format!(
                                    "Concurrent runs `{}` (`{pa}`) and `{}` (`{pb}`) have overlapping `Owns` patterns.",
                                    a.run, b.run
                                ),
                            ));
                        }
                    }
                }
            }
        }
        if !post_errors.is_empty() {
            findings.extend(post_errors);
            findings.sort_by(|a, b| {
                a.line
                    .cmp(&b.line)
                    .then_with(|| a.code.cmp(&b.code))
                    .then_with(|| a.message.cmp(&b.message))
            });
            return SlicePlan {
                schema_version: SLICE_PLAN_SCHEMA_VERSION,
                plan_path: path_str,
                present: true,
                has_owns,
                valid: false,
                mode: "invalid",
                max_workers: MAX_PARALLEL_WORKERS,
                frozen_stage0_paths: frozen,
                ready: Vec::new(),
                blocked: Vec::new(),
                waves: Vec::new(),
                rollup_commands: Vec::new(),
                findings,
            };
        }
    }

    let mode = compute_mode(&waves, true, hints);
    let mut ready = waves.first().map(|w| w.slices.clone()).unwrap_or_default();
    ready.sort_by(|a, b| b.weight.cmp(&a.weight).then_with(|| a.run.cmp(&b.run)));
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
        "pdd draw".to_string(),
        "pdd lint".to_string(),
        "pdd test --no-open".to_string(),
    ];
    if has_journeys {
        rollup_commands.push("pdd test --journeys --no-open".to_string());
    }

    let mut advisory_findings = findings;
    if has_owns {
        for s in &ready {
            if s.stories.len() >= 6 && s.split_from.is_none() {
                advisory_findings.push(make_finding(
                    s.line,
                    "slice-overloaded",
                    "warn",
                    format!(
                        "Slice `{}` packs {} Stories into one worker. Split it into balanced disjoint slices (<= 4 Stories each, explicit Owns paths, `Needs: —` when independent) before spawning.",
                        s.run,
                        s.stories.len()
                    ),
                ));
            }
        }
    }

    SlicePlan {
        schema_version: SLICE_PLAN_SCHEMA_VERSION,
        plan_path: path_str,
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
        assert!(patterns_overlap("contracts/", "contracts"));
        assert!(patterns_overlap("*.md", "AGENTS.md"));
        assert!(patterns_overlap("a*b", "*c*"));
        assert!(!patterns_overlap("prompts/web/**", "prompts/api/**"));
        assert!(!patterns_overlap("prompts/**", "contracts/"));
        assert!(!patterns_overlap("tests/S1*.json", "tests/S2*.json"));
    }

    #[test]
    fn valid_plan_computes_waves_mode_and_splits_grouped_heavy_wave1() {
        let md = r#"# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns | Shared surfaces |
|---|---|---|---|---|---|---|
| R1-core | api | Core | S1-auth, S2-billing, S3-catalog | plan PR | prompts/api/auth.prompt.md, prompts/api/billing.prompt.md, prompts/api/catalog.prompt.md, user_stories/catalog.md, tests/catalog.json, user_stories/auth.md, tests/auth.json, user_stories/billing.md, tests/billing.json | contracts/api.md |
| R2-web | web | Web | S4-home | plan PR | prompts/web/home.prompt.md, user_stories/home.md, tests/home.json | contracts/api.md |
| R3-journeys | all | E2E | J1 | R1-core, R2-web | user_stories/journeys/**, tests/J*.json | contracts/api.md |
"#;
        let plan = plan_slices(Some(md), Some("product/plan.md"));
        assert!(plan.valid, "findings: {:?}", plan.findings);
        assert_eq!(plan.mode, "slices");
        assert_eq!(plan.waves.len(), 2);
        assert_eq!(plan.ready.len(), 3);
        let split_a = plan.ready.iter().find(|s| s.run == "R1-core-a").unwrap();
        let split_b = plan.ready.iter().find(|s| s.run == "R1-core-b").unwrap();
        assert_eq!(split_a.split_from.as_deref(), Some("R1-core"));
        assert_eq!(split_b.split_from.as_deref(), Some("R1-core"));
        // Auth + billing stay together with their own Stories and tests in split_a.
        assert_eq!(split_a.stories, vec!["S1-auth", "S2-billing"]);
        assert!(split_a.owns.contains(&"user_stories/auth.md".to_string()));
        assert!(split_a.owns.contains(&"tests/auth.json".to_string()));
        assert!(split_a
            .owns
            .contains(&"user_stories/billing.md".to_string()));
        assert!(split_a.owns.contains(&"tests/billing.json".to_string()));
        assert!(!split_a.owns.contains(&"tests/catalog.json".to_string()));
        // Catalog stays together with its Story and tests in split_b.
        assert_eq!(split_b.stories, vec!["S3-catalog"]);
        assert!(split_b
            .owns
            .contains(&"prompts/api/catalog.prompt.md".to_string()));
        assert!(split_b
            .owns
            .contains(&"user_stories/catalog.md".to_string()));
        assert!(split_b.owns.contains(&"tests/catalog.json".to_string()));
        // Worker briefs use worker-scoped `pdd lint <own paths>`, never repo-wide `pdd lint --diff`.
        for entry in &plan.ready {
            assert!(!entry.brief.contains("pdd lint --diff"), "{}", entry.brief);
            assert!(
                entry.brief.contains(&entry.verify_commands[0]),
                "brief should reference worker lint command: {}",
                entry.brief
            );
        }
        assert_eq!(plan.blocked.len(), 1);
        assert_eq!(plan.blocked[0].run, "R3-journeys");
    }

    #[test]
    fn ambiguous_heavy_slice_is_not_unsafely_halved() {
        let md = r#"# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
|---|---|---|---|---|---|
| R1-core | api | Core | S1, S2, S3 | plan PR | prompts/api/a.prompt.md, prompts/api/b.prompt.md, prompts/api/c.prompt.md, user_stories/api/**, tests/S1*.json |
| R2-web | web | Web | S4 | plan PR | prompts/web/home.prompt.md, user_stories/web/**, tests/S4*.json |
"#;
        let plan = plan_slices(Some(md), Some("product/plan.md"));
        assert!(plan.valid, "findings: {:?}", plan.findings);
        assert_eq!(plan.ready.len(), 2, "ambiguous slice must stay intact");
        assert!(plan.ready.iter().all(|s| s.split_from.is_none()));
    }

    #[test]
    fn detects_overlap_stage0_and_cycle_and_returns_invalid_mode() {
        let bad = r#"# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
|---|---|---|---|---|---|
| R1 | api | A | S1 | R2 | prompts/api/**, contracts/shared.md |
| R2 | web | B | S2 | R1 | prompts/api/auth.prompt.md |
"#;
        let plan = plan_slices(Some(bad), None);
        assert!(!plan.valid);
        assert_eq!(plan.mode, "invalid");
        assert!(plan.waves.is_empty());
        let codes: Vec<&str> = plan.findings.iter().map(|f| f.code.as_str()).collect();
        assert!(codes.contains(&"slice-claims-frozen-stage0"), "{codes:?}");
        assert!(codes.contains(&"slice-dependency-cycle"), "{codes:?}");
    }

    #[test]
    fn detects_concurrent_overlap_across_different_waves() {
        let md = r#"# App: plan

## Runs

| Run | Part | Slice | Stories | Needs | Owns |
|---|---|---|---|---|---|
| R1-base | api | A | S1 | plan PR | prompts/api/base.prompt.md |
| R2-indep | web | B | S2 | plan PR | prompts/shared/util.prompt.md |
| R3-after-base | worker | C | S3 | R1-base | prompts/shared/util.prompt.md |
"#;
        let plan = plan_slices(Some(md), None);
        assert!(!plan.valid);
        assert_eq!(plan.mode, "invalid");
        assert!(plan
            .findings
            .iter()
            .any(|f| f.code == "slice-owns-overlap" && f.line == 9));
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
        assert_eq!(plan.mode, "invalid");
        assert!(plan
            .findings
            .iter()
            .any(|f| f.code == "contract-owner-collision"));
    }
}

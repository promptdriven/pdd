// Prompt: prompts/cli/project-setup.prompt.md

use super::{global_file, GlobalInstructionError, GlobalPromptSpaceOutcome, END, PDD_BLOCK, START};
use crate::skills::{parse_abs_env_path, RETIRED_SKILL_NAMES};
use pdd_infra::git::git_root;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BlockState {
    Absent,
    Current,
    Stale { deprecated_refs: Vec<String> },
    Malformed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockScope {
    Repo,
    Global,
}

impl BlockScope {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Repo => "repo",
            Self::Global => "global",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InspectedBlockStatus {
    Ok,
    Stale,
    Malformed,
}

impl InspectedBlockStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Ok => "ok",
            Self::Stale => "stale",
            Self::Malformed => "malformed",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InspectedInstructionFile {
    pub scope: BlockScope,
    pub path: PathBuf,
    pub status: InspectedBlockStatus,
    pub deprecated_refs: Vec<String>,
    pub remediation: Option<String>,
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn contains_token_with_boundaries(haystack: &str, needle: &str) -> bool {
    let h = haystack.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || h.len() < n.len() {
        return false;
    }
    let mut start = 0;
    while let Some(rel) = haystack[start..].find(needle) {
        let idx = start + rel;
        let end = idx + n.len();
        let before_ok = idx == 0 || !is_ident_byte(h[idx - 1]);
        let after_ok = end == h.len() || !is_ident_byte(h[end]);
        if before_ok && after_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

/// Detect retired command, file, and split-skill references inside a stale managed span.
pub fn find_deprecated_refs(span: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut push = |label: &str| {
        if !found.iter().any(|existing: &String| existing == label) {
            found.push(label.to_string());
        }
    };

    for retired_cmd in ["pdd workflow run", "pdd run", "RUNBOOK.md"] {
        if contains_token_with_boundaries(span, retired_cmd) {
            push(retired_cmd);
        }
    }
    for &skill in RETIRED_SKILL_NAMES {
        if contains_token_with_boundaries(span, skill) {
            push(skill);
        }
    }
    found
}

/// Inspect raw instruction file bytes for a managed `<!-- pdd:start -->`...`<!-- pdd:end -->` span.
pub fn inspect_pdd_block_bytes(raw: &[u8]) -> BlockState {
    let mut start = None;
    let mut end = None;
    let mut offset = 0;
    for raw_line in raw.split_inclusive(|&byte| byte == b'\n') {
        let line = match raw_line.strip_suffix(b"\n") {
            Some(line) => line.strip_suffix(b"\r").unwrap_or(line),
            None => raw_line,
        };
        let duplicate = if line == START.as_bytes() {
            start.replace(offset).is_some()
        } else if line == END.as_bytes() {
            end.replace(offset + line.len()).is_some()
        } else {
            false
        };
        if duplicate {
            return BlockState::Malformed;
        }
        offset += raw_line.len();
    }

    match (start, end) {
        (None, None) => BlockState::Absent,
        (Some(s), Some(e)) if s < e => {
            let span = String::from_utf8_lossy(&raw[s..e]).replace("\r\n", "\n");
            if span == PDD_BLOCK {
                BlockState::Current
            } else {
                let deprecated_refs = find_deprecated_refs(&span);
                BlockState::Stale { deprecated_refs }
            }
        }
        _ => BlockState::Malformed,
    }
}

/// Ordered deduplicated list of known user-global instruction file paths.
pub fn global_instruction_candidates(home: &Path, env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let mut paths = Vec::new();
    let mut seen = HashSet::new();
    let has_home = !home.as_os_str().is_empty();

    let mut push = |p: PathBuf| {
        if seen.insert(p.clone()) {
            paths.push(p);
        }
    };

    if let Some(ch) = parse_abs_env_path(env, "CODEX_HOME") {
        push(ch.join("AGENTS.md"));
    }
    if has_home {
        push(home.join(".codex").join("AGENTS.md"));
    }
    if let Some(cc) = parse_abs_env_path(env, "CLAUDE_CONFIG_DIR") {
        push(cc.join("CLAUDE.md"));
    }
    if has_home {
        push(home.join(".claude").join("CLAUDE.md"));
        push(home.join(".gemini").join("GEMINI.md"));
        push(home.join(".agents").join("AGENTS.md"));
        // Avoid treating $HOME/AGENTS.md as a global file if $HOME lies inside a Git worktree.
        let home_check = fs::canonicalize(home).unwrap_or_else(|_| home.to_path_buf());
        if !global_file::has_git_ancestor(&home_check) {
            push(home.join("AGENTS.md"));
        }
    }
    paths
}

fn inspect_candidate_file(
    scope: BlockScope,
    path: PathBuf,
    seen_canon: &mut HashSet<PathBuf>,
) -> Option<InspectedInstructionFile> {
    let Ok(canon) = fs::canonicalize(&path) else {
        return None;
    };
    let Ok(meta) = fs::symlink_metadata(&canon) else {
        return None;
    };
    if !meta.is_file() {
        return None;
    }
    // Keep global inspection aligned with `refresh_existing`: never classify a file inside a
    // Git worktree as a global target (which would recommend `pdd setup` even though setup
    // refuses to write into Git repositories).
    if scope == BlockScope::Global && canon.parent().is_some_and(global_file::has_git_ancestor) {
        return None;
    }
    if !seen_canon.insert(canon) {
        return None;
    }
    let Ok(raw) = fs::read(&path) else {
        return None;
    };
    let refresh_cmd = match scope {
        BlockScope::Repo => "pdd init",
        BlockScope::Global => "pdd setup",
    };
    match inspect_pdd_block_bytes(&raw) {
        BlockState::Absent => None,
        BlockState::Current => Some(InspectedInstructionFile {
            scope,
            path,
            status: InspectedBlockStatus::Ok,
            deprecated_refs: Vec::new(),
            remediation: None,
        }),
        BlockState::Stale { deprecated_refs } => Some(InspectedInstructionFile {
            scope,
            path,
            status: InspectedBlockStatus::Stale,
            deprecated_refs,
            remediation: Some(refresh_cmd.to_string()),
        }),
        BlockState::Malformed => Some(InspectedInstructionFile {
            scope,
            path,
            status: InspectedBlockStatus::Malformed,
            deprecated_refs: Vec::new(),
            remediation: Some(format!(
                "Repair or remove the {START} / {END} markers, then run `{refresh_cmd}`"
            )),
        }),
    }
}

/// Strictly read-only inspection of repository and user-global PDD instruction blocks.
pub fn inspect_pdd_blocks(
    cwd: &Path,
    home: &Path,
    env: &BTreeMap<String, String>,
) -> Vec<InspectedInstructionFile> {
    let mut results = Vec::new();
    let mut seen_canon = HashSet::new();

    let git_repo_root = (!cwd.as_os_str().is_empty())
        .then(|| git_root(cwd))
        .flatten();

    if let Some(root) = git_repo_root {
        // Inside a Git repo: repo targets take precedence so a global symlink into this repo
        // is classified as repo (`pdd init`) and never mutated by `pdd setup`.
        for name in ["AGENTS.md", "CLAUDE.md"] {
            if let Some(item) =
                inspect_candidate_file(BlockScope::Repo, root.join(name), &mut seen_canon)
            {
                results.push(item);
            }
        }
        for path in global_instruction_candidates(home, env) {
            if let Some(item) = inspect_candidate_file(BlockScope::Global, path, &mut seen_canon) {
                results.push(item);
            }
        }
    } else {
        // Outside Git: global targets take precedence so running from ~/.codex, ~/.agents,
        // ~/.claude, ~/.gemini, or ~ classifies those files as global (`pdd setup`).
        for path in global_instruction_candidates(home, env) {
            if let Some(item) = inspect_candidate_file(BlockScope::Global, path, &mut seen_canon) {
                results.push(item);
            }
        }
        let cwd_is_home = !home.as_os_str().is_empty()
            && !cwd.as_os_str().is_empty()
            && fs::canonicalize(cwd)
                .ok()
                .zip(fs::canonicalize(home).ok())
                .is_some_and(|(a, b)| a == b);
        if !cwd.as_os_str().is_empty() && !cwd_is_home {
            for name in ["AGENTS.md", "CLAUDE.md"] {
                if let Some(item) =
                    inspect_candidate_file(BlockScope::Repo, cwd.join(name), &mut seen_canon)
                {
                    results.push(item);
                }
            }
        }
    }

    results
}

/// Strictly read-only inspection of user-global PDD instruction blocks only.
pub fn inspect_global_pdd_blocks(
    home: &Path,
    env: &BTreeMap<String, String>,
) -> Vec<InspectedInstructionFile> {
    let mut results = Vec::new();
    let mut seen_canon = HashSet::new();
    for path in global_instruction_candidates(home, env) {
        if let Some(item) = inspect_candidate_file(BlockScope::Global, path, &mut seen_canon) {
            results.push(item);
        }
    }
    results
}

/// Auto-refresh stale `<!-- pdd:start -->`...`<!-- pdd:end -->` spans inside already-existing
/// user-global instruction files only. Never creates new files, never edits text outside the
/// markers, and never touches repository files.
pub fn refresh_existing_global_pdd_blocks(
    home: &Path,
    env: &BTreeMap<String, String>,
) -> GlobalPromptSpaceOutcome {
    let mut outcome = GlobalPromptSpaceOutcome {
        updated_files: Vec::new(),
        unchanged_files: Vec::new(),
        errors: Vec::new(),
    };
    let mut seen_canon = HashSet::new();

    for path in global_instruction_candidates(home, env) {
        let Ok(canon) = fs::canonicalize(&path) else {
            continue;
        };
        if !seen_canon.insert(canon) {
            continue;
        }
        match global_file::refresh_existing(&path) {
            Ok(global_file::RefreshOutcome::Updated) => outcome.updated_files.push(path),
            Ok(global_file::RefreshOutcome::Unchanged) => outcome.unchanged_files.push(path),
            Ok(global_file::RefreshOutcome::Skipped) => {}
            Err((reason, fix)) => outcome
                .errors
                .push(GlobalInstructionError { path, reason, fix }),
        }
    }
    outcome
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_block_is_current_with_lf_and_crlf() {
        let lf = format!("# User header\n\n{PDD_BLOCK}\n\n# User footer\n");
        assert_eq!(inspect_pdd_block_bytes(lf.as_bytes()), BlockState::Current);

        let crlf = lf.replace('\n', "\r\n");
        assert_eq!(
            inspect_pdd_block_bytes(crlf.as_bytes()),
            BlockState::Current
        );
    }

    #[test]
    fn files_without_markers_are_absent_even_with_retired_words() {
        let text = "# Notes\nDo not use pdd run or RUNBOOK.md or pdd-prompting.\n";
        assert_eq!(inspect_pdd_block_bytes(text.as_bytes()), BlockState::Absent);
    }

    #[test]
    fn stale_block_detects_retired_commands_files_and_skills_without_false_positives() {
        let stale = concat!(
            "# Header\n",
            "<!-- pdd:start -->\n",
            "Use `pdd run`, `pdd workflow run`, `RUNBOOK.md`, `/pdd-prompting`, `$pdd-feature`.\n",
            "Also note pdd runner and pdd runtime should not falsely trigger.\n",
            "<!-- pdd:end -->\n",
        );
        assert_eq!(
            inspect_pdd_block_bytes(stale.as_bytes()),
            BlockState::Stale {
                deprecated_refs: vec![
                    "pdd workflow run".to_string(),
                    "pdd run".to_string(),
                    "RUNBOOK.md".to_string(),
                    "pdd-prompting".to_string(),
                    "pdd-feature".to_string(),
                ]
            }
        );

        let runner_only = "<!-- pdd:start -->\nUse pdd runner and pdd runtime.\n<!-- pdd:end -->\n";
        assert_eq!(
            inspect_pdd_block_bytes(runner_only.as_bytes()),
            BlockState::Stale {
                deprecated_refs: Vec::new()
            }
        );
    }

    #[test]
    fn malformed_markers_are_classified_cleanly() {
        assert_eq!(
            inspect_pdd_block_bytes(b"<!-- pdd:start -->\nmissing end\n"),
            BlockState::Malformed
        );
        assert_eq!(
            inspect_pdd_block_bytes(b"<!-- pdd:end -->\n<!-- pdd:start -->\n"),
            BlockState::Malformed
        );
        assert_eq!(
            inspect_pdd_block_bytes(b"<!-- pdd:start -->\n<!-- pdd:start -->\n<!-- pdd:end -->\n"),
            BlockState::Malformed
        );
    }
}

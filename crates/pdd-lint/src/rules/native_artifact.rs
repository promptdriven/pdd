// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Native-only artifact-path lint: a `kind: native-only` prompt is never
//! executed by the interpreter, so a stale repository-relative path in its
//! prose (a verification script, a production source file, a test helper) can
//! drift for a long time without an execution failure. This rule extracts
//! explicit artifact references from Markdown prose structurally (inline code
//! spans outside fences and comments) and resolves them against the visible
//! repository file index and the real directory tree.
//!
//! Limits of the shared Markdown scanner: fenced code and HTML comments are
//! excluded, but four-space-indented code blocks are not distinguished from
//! prose. Inline code spans are paired within one line, so a span that wraps
//! onto the next line is not recognized.

use crate::rules::prompt_rules::find_exact_case_on_disk;
use crate::rules::RawFinding;
use pdd_core::prompt_meta::{
    is_markdown_table_separator, is_native_only_prompt, scan_markdown_lines_and_fences,
    strip_prompt_metadata_preserving_lines,
};
use pdd_infra::path::join_posix;
use pdd_infra::redact::format_teaching_detail;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

pub(crate) const NATIVE_ONLY_STALE_PATH: &str = "native-only-stale-path";
const CATEGORY: &str = "prompt artifact";
const SEVERITY: &str = "warn";

/// Generated, vendored or runtime-state directories. A reference into one of
/// them is never an authored artifact that a prompt can go stale on.
const NON_AUTHORED_DIRS: &[&str] = &[
    ".git",
    ".next",
    ".pdd",
    ".pytest_cache",
    ".venv",
    "__pycache__",
    "build",
    "coverage",
    "dist",
    "node_modules",
    "out",
    "target",
    "vendor",
    "venv",
];

/// Prose that marks a path as planned, conditional, illustrative or historical
/// rather than a concrete artifact that must exist today.
const NON_CONCRETE_MARKERS: &[&str] = &[
    "conceptually",
    "deleted",
    "e.g.",
    "example",
    "for example",
    "for instance",
    "future",
    "hypothetical",
    "if available",
    "if needed",
    "if present",
    "illustrative",
    "imagine",
    "like",
    "may",
    "no longer",
    "not yet",
    "optional",
    "placeholder",
    "planned",
    "previously",
    "proposal",
    "removed",
    "renamed",
    "sketch",
    "such as",
    "tbd",
    "to be added",
    "to be created",
    "todo",
    "used to be",
    "when available",
    "when present",
    "will be",
];

/// Short alphabetic markers (`may`, `like`) must stand alone as words so that
/// `maybe` or `likely` do not count as illustrative prose.
fn marker_present(text: &str, marker: &str) -> bool {
    if marker.chars().all(|c| c.is_ascii_alphabetic()) && marker.len() <= 4 {
        return text.match_indices(marker).any(|(start, _)| {
            let before = text[..start].chars().next_back();
            let after = text[start + marker.len()..].chars().next();
            !before.is_some_and(|c| c.is_alphanumeric())
                && !after.is_some_and(|c| c.is_alphanumeric())
        });
    }
    text.contains(marker)
}

/// Characters that never occur in a concrete repository-relative reference:
/// globs, placeholders, URLs/schemes, shell expansions, quotes, Windows
/// separators and punctuation from surrounding Markdown emphasis.
const NON_PATH_CHARS: &[char] = &[
    '*', '?', '[', ']', '{', '}', '<', '>', '|', '\'', '"', '`', '$', '%', '~', '\\', '=', '&',
    '^', '(', ')', ':',
];

fn heading_title(line: &str) -> Option<&str> {
    let hashes = line.bytes().take_while(|&byte| byte == b'#').count();
    let rest = &line[hashes..];
    if !(1..=6).contains(&hashes) || (!rest.is_empty() && !rest.starts_with([' ', '\t'])) {
        return None;
    }
    Some(rest.trim().trim_end_matches('#').trim_end())
}

/// Backticked paths in these sections are covered by the dependency and link rules.
fn is_link_owned_section(title: &str) -> bool {
    let lower = title.trim().to_ascii_lowercase();
    lower.starts_with("dependenc") || lower.starts_with("caller")
}

/// Inline code spans of one Markdown line as content byte ranges, using
/// CommonMark's run-length pairing (a backtick run closes on the next run of
/// exactly the same length). Escaped backticks are literal and unterminated
/// spans are ignored.
fn inline_code_spans(line: &str) -> Vec<(usize, usize)> {
    let bytes = line.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        if bytes[i] != b'`' {
            i += 1;
            continue;
        }
        let mut run_end = i + 1;
        while run_end < bytes.len() && bytes[run_end] == b'`' {
            run_end += 1;
        }
        let run = run_end - i;
        let mut j = run_end;
        let mut close: Option<usize> = None;
        while j < bytes.len() {
            if bytes[j] != b'`' {
                j += 1;
                continue;
            }
            let mut next = j + 1;
            while next < bytes.len() && bytes[next] == b'`' {
                next += 1;
            }
            if next - j == run {
                close = Some(j);
                break;
            }
            j = next;
        }
        match close {
            Some(close) => {
                spans.push((run_end, close));
                i = close + run;
            }
            None => i = run_end,
        }
    }
    spans
}

fn is_env_variable_segment(segment: &str) -> bool {
    segment.len() > 1
        && segment
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

/// Trim Markdown punctuation that commonly wraps a path, then keep the word
/// only when it can be an explicit repository-relative artifact reference.
fn candidate_token(word: &str) -> Option<&str> {
    let token = word
        .trim()
        .trim_start_matches('(')
        .trim_end_matches([',', ';', ':', '.', '!', '?', ')']);
    let token = token.split(['#', '?']).next().unwrap_or(token);
    if token.is_empty() || token.len() > 1000 || !token.contains('/') {
        return None;
    }
    if token.starts_with('/') || token.starts_with('@') || token.starts_with("..") {
        return None;
    }
    if let Some(rest) = token.strip_prefix("./") {
        // `./name.ext` is a module-relative sibling reference, not a repository path.
        if !rest.contains('/') {
            return None;
        }
    }
    if token
        .chars()
        .any(|c| c.is_whitespace() || NON_PATH_CHARS.contains(&c))
    {
        return None;
    }
    let clean = token.strip_prefix("./").unwrap_or(token);
    let segments: Vec<&str> = clean
        .split('/')
        .filter(|segment| !segment.is_empty() && *segment != ".")
        .collect();
    if segments.is_empty() {
        return None;
    }
    if segments.iter().enumerate().any(|(index, segment)| {
        *segment == ".."
            || NON_AUTHORED_DIRS.contains(segment)
            || (index == 0 && is_env_variable_segment(segment))
    }) {
        return None;
    }
    let base = segments.last()?;
    let (stem, extension) = base.rsplit_once('.')?;
    if stem.is_empty() && !base.starts_with('.') {
        return None;
    }
    if extension.is_empty()
        || !extension.as_bytes()[0].is_ascii_alphabetic()
        || !extension.chars().all(|c| c.is_ascii_alphanumeric())
    {
        return None;
    }
    if stem
        .split('.')
        .any(|part| part.len() == 1 && part.as_bytes()[0].is_ascii_uppercase())
        || stem.contains("...")
    {
        return None;
    }
    Some(token)
}

fn resolve_repo_path(token: &str) -> Option<String> {
    let clean = token.strip_prefix("./").unwrap_or(token);
    let resolved = join_posix(".", clean);
    if resolved.is_empty() || resolved == "." || resolved == ".." || resolved.starts_with("../") {
        return None;
    }
    if resolved.starts_with('/') || !pdd_infra::path::is_canonical_repo_path(&resolved) {
        return None;
    }
    Some(resolved)
}

fn stale_path_finding(
    prompt_path: &str,
    line: usize,
    order: usize,
    resolved: &str,
    actual_case: Option<&str>,
) -> RawFinding {
    let (invariant, fix) = match actual_case {
        Some(actual) => (
            format!(
                "Native-only prompt cites repository artifact \"{resolved}\", but the actual path on disk is \"{actual}\" (wrong letter case; fails on case-sensitive Linux CI)"
            ),
            format!(
                "Fix the letter case of \"{resolved}\" in {prompt_path}:{line} to match \"{actual}\""
            ),
        ),
        None => (
            format!(
                "Native-only prompt cites repository artifact \"{resolved}\", but no Git-visible file or directory exists at that path"
            ),
            format!(
                "Update or remove the stale reference at {prompt_path}:{line}, or restore {resolved}"
            ),
        ),
    };
    RawFinding::new(
        prompt_path,
        line,
        order,
        NATIVE_ONLY_STALE_PATH,
        CATEGORY,
        SEVERITY,
        format_teaching_detail(&invariant, &fix, "pdd lint"),
        None,
    )
}

/// Report explicit repository-relative artifact references that no longer
/// resolve in a `kind: native-only` prompt.
///
/// `is_excluded` receives the normalized repository path and covers workspace
/// policy, secret paths and lint ignore patterns. A reference whose leading
/// directory is not part of the repository is treated as an external or
/// historical layout mention and skipped, except on an `Own ...` line, which
/// is an explicit artifact claim.
pub(crate) fn collect_native_only_stale_path_findings<F, G>(
    target_prompts: &[String],
    all_visible_files: &[String],
    real_root: &Path,
    is_excluded: G,
    mut get_prompt_text: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
    G: Fn(&str) -> bool,
{
    let file_set: HashSet<&str> = all_visible_files.iter().map(String::as_str).collect();
    let mut top_level_set: HashSet<&str> = HashSet::new();
    let mut dir_set: HashSet<String> = HashSet::new();
    for file in all_visible_files {
        match file.split_once('/') {
            Some((first, _)) => {
                top_level_set.insert(first);
            }
            None => {
                top_level_set.insert(file.as_str());
            }
        }
        let mut index = file.find('/');
        while let Some(pos) = index {
            dir_set.insert(file[..pos].to_string());
            index = file[pos + 1..].find('/').map(|next| pos + 1 + next);
        }
    }

    let mut findings = Vec::new();
    let mut dir_cache: HashMap<PathBuf, Vec<String>> = HashMap::new();
    for prompt_path in target_prompts {
        let Some(text) = get_prompt_text(prompt_path) else {
            continue;
        };
        if !is_native_only_prompt(&text) {
            continue;
        }
        let cleaned = strip_prompt_metadata_preserving_lines(&text);
        let scan = scan_markdown_lines_and_fences(&cleaned);
        let mut section: Option<&str> = None;
        let mut seen: HashSet<(usize, String)> = HashSet::new();
        for item in scan.prose_lines() {
            let raw = item.text();
            let trimmed = raw.trim_start();
            if let Some(title) = heading_title(trimmed) {
                section = Some(title);
                continue;
            }
            if section.is_some_and(is_link_owned_section) || is_markdown_table_separator(raw) {
                continue;
            }
            if !raw.contains('`') {
                continue;
            }
            let spans = inline_code_spans(raw);
            let mut masked = raw.as_bytes().to_vec();
            for (start, end) in &spans {
                for byte in &mut masked[*start..*end] {
                    *byte = b' ';
                }
            }
            let marker_text = String::from_utf8_lossy(&masked).to_ascii_lowercase();
            if NON_CONCRETE_MARKERS
                .iter()
                .any(|marker| marker_present(&marker_text, marker))
            {
                continue;
            }
            let subject = trimmed.trim_start_matches(['-', '*', '+']).trim_start();
            let own_line = subject.starts_with("Own ");
            for (start, end) in spans {
                for word in raw[start..end].split_whitespace() {
                    let Some(token) = candidate_token(word) else {
                        continue;
                    };
                    let Some(resolved) = resolve_repo_path(token) else {
                        continue;
                    };
                    if is_excluded(&resolved) {
                        continue;
                    }
                    if !own_line {
                        let first = resolved.split('/').next().unwrap_or("");
                        if !top_level_set.contains(first) {
                            continue;
                        }
                    }
                    if !seen.insert((item.line_no(), resolved.clone())) {
                        continue;
                    }
                    if file_set.contains(resolved.as_str()) || dir_set.contains(&resolved) {
                        continue;
                    }
                    let (exact, actual) =
                        find_exact_case_on_disk(real_root, &resolved, &mut dir_cache);
                    if exact {
                        continue;
                    }
                    findings.push(stale_path_finding(
                        prompt_path,
                        item.line_no(),
                        findings.len(),
                        &resolved,
                        actual.as_deref(),
                    ));
                }
            }
        }
    }
    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_code_spans_pair_runs_by_length() {
        let spans = |line: &str| -> Vec<String> {
            inline_code_spans(line)
                .into_iter()
                .map(|(start, end)| line[start..end].to_string())
                .collect()
        };
        assert_eq!(spans("`a.mjs` and `b/c.mjs`"), ["a.mjs", "b/c.mjs"]);
        assert_eq!(spans("``a ` b``"), ["a ` b"]);
        assert_eq!(spans("`unclosed"), Vec::<String>::new());
        assert_eq!(spans("\\`not code\\`"), Vec::<String>::new());
        assert_eq!(spans("plain text"), Vec::<String>::new());
    }

    #[test]
    fn candidate_tokens_keep_only_explicit_repo_relative_artifacts() {
        assert_eq!(
            candidate_token("test/foo.test.mjs"),
            Some("test/foo.test.mjs")
        );
        assert_eq!(candidate_token("./src/foo.mjs,"), Some("./src/foo.mjs"));
        assert_eq!(candidate_token("./runtime-seam.mjs"), None);
        assert_eq!(candidate_token("(src/foo.rs)"), Some("src/foo.rs"));
        assert_eq!(candidate_token("src/foo.mjs#anchor"), Some("src/foo.mjs"));
        assert_eq!(candidate_token("src/*.mjs"), None);
        assert_eq!(candidate_token("https://example.test/a.mjs"), None);
        assert_eq!(candidate_token("@scope/pkg/file.mjs"), None);
        assert_eq!(candidate_token("~/.local/state/x.json"), None);
        assert_eq!(candidate_token("HOME/.local/state/x.json"), None);
        assert_eq!(candidate_token("docs/API/x.md"), Some("docs/API/x.md"));
        assert_eq!(candidate_token("../outside/file.mjs"), None);
        assert_eq!(candidate_token("src/foo"), None);
        assert_eq!(candidate_token("src/foo."), None);
        assert_eq!(candidate_token("tests/<S>.json"), None);
        assert_eq!(candidate_token("user_stories/S.md"), None);
        assert_eq!(candidate_token("node_modules/pkg/index.js"), None);
        assert_eq!(candidate_token("src/v1.2"), None);
        assert_eq!(candidate_token("just-a-name.mjs"), None);
    }

    #[test]
    fn short_markers_match_whole_words_only() {
        assert!(marker_present("a file may be added", "may"));
        assert!(!marker_present("maybe later", "may"));
        assert!(marker_present("files like `a.mjs`", "like"));
        assert!(!marker_present("likely stale", "like"));
        assert!(marker_present("for example `a.mjs`", "for example"));
    }

    #[test]
    fn resolution_rejects_escaping_and_noncanonical_paths() {
        assert_eq!(
            resolve_repo_path("test/a.mjs"),
            Some("test/a.mjs".to_string())
        );
        assert_eq!(
            resolve_repo_path("./test/a.mjs"),
            Some("test/a.mjs".to_string())
        );
        assert_eq!(
            resolve_repo_path("test/a/../b.mjs"),
            Some("test/b.mjs".to_string())
        );
        assert_eq!(resolve_repo_path("../../etc/passwd"), None);
        assert_eq!(resolve_repo_path("test/../../etc/passwd"), None);
        assert_eq!(resolve_repo_path(".git/config"), None);
    }
}

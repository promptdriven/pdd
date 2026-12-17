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

/// Words that explicitly identify a browser or site URL rather than an authored
/// repository artifact.
const URL_NOUNS: &[&str] = &[
    "url",
    "urls",
    "uri",
    "uris",
    "href",
    "hrefs",
    "permalink",
    "permalinks",
];

/// Nouns that identify an authored repository artifact column rather than a URL
/// (for example `URL parser` or `Route file`).
const AUTHORED_ARTIFACT_NOUNS: &[&str] = &[
    "artifact",
    "artifacts",
    "builder",
    "code",
    "contract",
    "contracts",
    "file",
    "files",
    "fixture",
    "fixtures",
    "generator",
    "handler",
    "handlers",
    "input",
    "inputs",
    "module",
    "modules",
    "parser",
    "prompt",
    "prompts",
    "repo",
    "repository",
    "script",
    "scripts",
    "source",
    "sources",
    "template",
    "templates",
    "test",
    "tests",
];

/// Qualifiers that turn `link`/`route` in inline prose into a browser/site URL
/// label rather than a source-file reference.
const LINK_OR_ROUTE_URL_QUALIFIERS: &[&str] = &[
    "browser",
    "external",
    "generated",
    "html",
    "http",
    "https",
    "nav",
    "navigation",
    "page",
    "public",
    "published",
    "relative",
    "site",
    "url",
    "web",
];

/// Leading words in a Markdown table header that identify generated/build output
/// columns (as long as the header does not refer to authored inputs or tests).
const GENERATED_OUTPUT_LEADERS: &[&str] = &[
    "built",
    "compiled",
    "emitted",
    "generated",
    "published",
    "rendered",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TableColumnMode {
    /// Normal authored-artifact column: every concrete repo-relative path is checked.
    Checked,
    /// Link/route column (for example `Link`, `Browser link`, `Route`): skips `./...`
    /// relative URLs while still checking bare authored paths like `docs/missing.md`.
    SkipDotRelativeUrls,
    /// Explicit URL/href or generated/build output column (for example `Browser URL`,
    /// `Generated file`, `Build output`): skips all spans in the column.
    SkipAll,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CodeSpan {
    open_start: usize,
    content_start: usize,
    content_end: usize,
    close_end: usize,
}

fn normalized_words(text: &str) -> Vec<String> {
    text.split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|word| !word.is_empty())
        .map(|word| word.to_ascii_lowercase())
        .collect()
}

fn is_explicit_url_header_words(words: &[String]) -> bool {
    let Some(last) = words.last().map(String::as_str) else {
        return false;
    };
    words.iter().any(|w| URL_NOUNS.contains(&w.as_str()))
        && !AUTHORED_ARTIFACT_NOUNS.contains(&last)
}

fn is_link_or_route_header_words(words: &[String]) -> bool {
    let Some(last) = words.last().map(String::as_str) else {
        return false;
    };
    matches!(last, "link" | "links" | "route" | "routes")
        && !words
            .iter()
            .any(|w| AUTHORED_ARTIFACT_NOUNS.contains(&w.as_str()))
}

fn is_url_header_words(words: &[String]) -> bool {
    is_explicit_url_header_words(words) || is_link_or_route_header_words(words)
}

fn is_generated_output_header_words(words: &[String]) -> bool {
    if words.is_empty() {
        return false;
    }
    if words.iter().any(|w| {
        matches!(
            w.as_str(),
            "from"
                | "source"
                | "sources"
                | "input"
                | "inputs"
                | "authored"
                | "template"
                | "templates"
                | "test"
                | "tests"
                | "fixture"
                | "fixtures"
                | "prompt"
                | "prompts"
                | "contract"
                | "contracts"
        )
    }) {
        return false;
    }
    if GENERATED_OUTPUT_LEADERS.contains(&words[0].as_str()) {
        return true;
    }
    words.len() >= 2
        && matches!(
            (words[0].as_str(), words[1].as_str()),
            (
                "build",
                "output" | "outputs" | "artifact" | "artifacts" | "file" | "files"
            ) | ("site", "output" | "outputs")
        )
}

fn classify_table_column(header: &str) -> TableColumnMode {
    let words = normalized_words(header);
    if is_explicit_url_header_words(&words) || is_generated_output_header_words(&words) {
        TableColumnMode::SkipAll
    } else if is_link_or_route_header_words(&words) {
        TableColumnMode::SkipDotRelativeUrls
    } else {
        TableColumnMode::Checked
    }
}

fn count_preceding_backslashes(bytes: &[u8], start: usize, pos: usize) -> usize {
    let mut count = 0usize;
    let mut i = pos;
    while i > start && bytes[i - 1] == b'\\' {
        count += 1;
        i -= 1;
    }
    count
}

fn split_table_row_ranges(line: &str) -> Option<Vec<(usize, usize)>> {
    if !line.contains('|') {
        return None;
    }
    let bytes = line.as_bytes();
    let mut start = 0usize;
    let mut end = bytes.len();
    while start < end && bytes[start].is_ascii_whitespace() {
        start += 1;
    }
    while end > start && bytes[end - 1].is_ascii_whitespace() {
        end -= 1;
    }
    if start >= end {
        return None;
    }
    if bytes[start] == b'|' {
        start += 1;
    }
    if end > start
        && bytes[end - 1] == b'|'
        && count_preceding_backslashes(bytes, start, end - 1).is_multiple_of(2)
    {
        end -= 1;
    }
    if start >= end {
        return None;
    }
    let mut ranges = Vec::new();
    let mut cell_start = start;
    for i in start..end {
        if bytes[i] == b'|' && count_preceding_backslashes(bytes, start, i).is_multiple_of(2) {
            ranges.push((cell_start, i));
            cell_start = i + 1;
        }
    }
    ranges.push((cell_start, end));
    Some(ranges)
}

fn is_url_list_connector(between: &str) -> bool {
    matches!(
        between.trim().to_ascii_lowercase().as_str(),
        "," | "and" | ", and" | "or" | ", or" | "/" | ";" | "&"
    )
}

fn has_preceding_url_label(before: &str, dot_relative: bool) -> bool {
    let trimmed_ws = before.trim_end();
    if trimmed_ws.ends_with(['.', '!', '?', ';']) {
        return false;
    }
    let clause = trimmed_ws
        .rsplit_once(['.', '!', '?', ';'])
        .map_or(trimmed_ws, |(_, tail)| tail);
    let before_emphasis = clause.trim_end_matches(|c: char| {
        c.is_whitespace() || matches!(c, '*' | '_' | '"' | '\'' | '(' | '[')
    });
    let has_explicit_delim =
        before_emphasis.ends_with([':', '=', '>', '→']) || before_emphasis.ends_with("->");
    let stripped = clause.trim_end_matches(|c: char| {
        c.is_whitespace()
            || matches!(
                c,
                ':' | '=' | '-' | '—' | '–' | '>' | '→' | '(' | '[' | '"' | '\'' | '*' | '_'
            )
    });
    let words = normalized_words(stripped);
    let Some(last) = words.last().map(String::as_str) else {
        return false;
    };
    if URL_NOUNS.contains(&last) {
        return true;
    }
    if !dot_relative {
        return false;
    }
    let prev = words.len().checked_sub(2).map(|i| words[i].as_str());
    if matches!(last, "link" | "links" | "route" | "routes") {
        if prev.is_some_and(|p| LINK_OR_ROUTE_URL_QUALIFIERS.contains(&p)) {
            return true;
        }
        if has_explicit_delim && words.len() == 1 {
            return true;
        }
    }
    last == "to"
        && prev.is_some_and(|p| {
            matches!(
                p,
                "link"
                    | "links"
                    | "linked"
                    | "linking"
                    | "navigate"
                    | "navigates"
                    | "redirect"
                    | "redirects"
            )
        })
}

fn has_trailing_url_qualifier(after: &str, dot_relative: bool) -> bool {
    if !dot_relative {
        return false;
    }
    let trimmed = after.trim_start();
    let Some(rest) = trimmed.strip_prefix('(') else {
        return false;
    };
    let Some((inside, _)) = rest.split_once(')') else {
        return false;
    };
    let words = normalized_words(inside);
    is_url_header_words(&words)
}

fn is_inline_url_span(segment: &str, spans: &[CodeSpan], idx: usize, prev_was_url: bool) -> bool {
    let span = spans[idx];
    let before_start = if idx == 0 {
        0
    } else {
        spans[idx - 1].close_end
    };
    let after_end = if idx + 1 < spans.len() {
        spans[idx + 1].open_start
    } else {
        segment.len()
    };
    let before = &segment[before_start..span.open_start];
    let after = &segment[span.close_end..after_end];
    let span_text = segment[span.content_start..span.content_end].trim();
    let dot_relative = span_text.starts_with("./");
    if prev_was_url && dot_relative && is_url_list_connector(before) {
        return true;
    }
    has_preceding_url_label(before, dot_relative) || has_trailing_url_qualifier(after, dot_relative)
}

/// Inline code spans of one Markdown line as outer + content byte ranges, using
/// CommonMark's run-length pairing (a backtick run closes on the next run of
/// exactly the same length). Escaped backticks are literal and unterminated
/// spans are ignored.
fn code_spans(line: &str) -> Vec<CodeSpan> {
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
                spans.push(CodeSpan {
                    open_start: i,
                    content_start: run_end,
                    content_end: close,
                    close_end: close + run,
                });
                i = close + run;
            }
            None => i = run_end,
        }
    }
    spans
}

#[cfg(test)]
fn inline_code_spans(line: &str) -> Vec<(usize, usize)> {
    code_spans(line)
        .into_iter()
        .map(|span| (span.content_start, span.content_end))
        .collect()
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

#[derive(Clone, Copy)]
struct SegmentMode {
    own_line: bool,
    skip_dot_relative: bool,
}

struct ActiveTable {
    col_modes: Vec<TableColumnMode>,
    last_line: usize,
}

struct ArtifactScanContext<'a, G> {
    file_set: HashSet<&'a str>,
    top_level_set: HashSet<&'a str>,
    dir_set: HashSet<String>,
    real_root: &'a Path,
    is_excluded: G,
    dir_cache: HashMap<PathBuf, Vec<String>>,
}

impl<'a, G: Fn(&str) -> bool> ArtifactScanContext<'a, G> {
    fn new(all_visible_files: &'a [String], real_root: &'a Path, is_excluded: G) -> Self {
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
        Self {
            file_set,
            top_level_set,
            dir_set,
            real_root,
            is_excluded,
            dir_cache: HashMap::new(),
        }
    }

    fn collect_segment_findings(
        &mut self,
        segment: &str,
        prompt_path: &str,
        line_no: usize,
        mode: SegmentMode,
        seen: &mut HashSet<(usize, String)>,
        findings: &mut Vec<RawFinding>,
    ) {
        let spans = code_spans(segment);
        let mut prev_was_url = false;
        for (idx, span) in spans.iter().enumerate() {
            let is_url = is_inline_url_span(segment, &spans, idx, prev_was_url);
            prev_was_url = is_url;
            if is_url {
                continue;
            }
            for word in segment[span.content_start..span.content_end].split_whitespace() {
                let Some(token) = candidate_token(word) else {
                    continue;
                };
                if mode.skip_dot_relative && token.starts_with("./") {
                    continue;
                }
                let Some(resolved) = resolve_repo_path(token) else {
                    continue;
                };
                if (self.is_excluded)(&resolved) {
                    continue;
                }
                if !mode.own_line {
                    let first = resolved.split('/').next().unwrap_or("");
                    if !self.top_level_set.contains(first) {
                        continue;
                    }
                }
                if !seen.insert((line_no, resolved.clone())) {
                    continue;
                }
                if self.file_set.contains(resolved.as_str()) || self.dir_set.contains(&resolved) {
                    continue;
                }
                let (exact, actual) =
                    find_exact_case_on_disk(self.real_root, &resolved, &mut self.dir_cache);
                if exact {
                    continue;
                }
                findings.push(stale_path_finding(
                    prompt_path,
                    line_no,
                    findings.len(),
                    &resolved,
                    actual.as_deref(),
                ));
            }
        }
    }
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
    let mut ctx = ArtifactScanContext::new(all_visible_files, real_root, is_excluded);
    let mut findings = Vec::new();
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
        let mut active_table: Option<ActiveTable> = None;
        let mut prev_table_candidate: Option<(usize, &str)> = None;
        for item in scan.prose_lines() {
            let line_no = item.line_no();
            let raw = item.text();
            let trimmed = raw.trim_start();
            if active_table
                .as_ref()
                .is_some_and(|table| line_no != table.last_line + 1)
            {
                active_table = None;
            }
            if let Some(title) = heading_title(trimmed) {
                section = Some(title);
                active_table = None;
                prev_table_candidate = None;
                continue;
            }
            if is_markdown_table_separator(raw) {
                let sep_len = split_table_row_ranges(raw).map(|ranges| ranges.len());
                active_table = prev_table_candidate
                    .filter(|(prev_no, _)| *prev_no + 1 == line_no)
                    .and_then(|(_, prev_line)| {
                        split_table_row_ranges(prev_line).map(|ranges| (prev_line, ranges))
                    })
                    .filter(|(_, ranges)| sep_len == Some(ranges.len()))
                    .map(|(prev_line, ranges)| ActiveTable {
                        col_modes: ranges
                            .into_iter()
                            .map(|(start, end)| classify_table_column(&prev_line[start..end]))
                            .collect(),
                        last_line: line_no,
                    });
                prev_table_candidate = None;
                continue;
            }
            let table_row_ranges = if let Some(table) = active_table.as_mut() {
                if raw.trim().is_empty() {
                    active_table = None;
                    None
                } else if let Some(ranges) = split_table_row_ranges(raw) {
                    table.last_line = line_no;
                    Some(ranges)
                } else {
                    active_table = None;
                    None
                }
            } else {
                None
            };
            prev_table_candidate = if table_row_ranges.is_none() && raw.contains('|') {
                Some((line_no, raw))
            } else {
                None
            };
            if section.is_some_and(is_link_owned_section) || !raw.contains('`') {
                continue;
            }
            let spans = code_spans(raw);
            let mut masked = raw.as_bytes().to_vec();
            for span in &spans {
                for byte in &mut masked[span.content_start..span.content_end] {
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
            if let Some(ranges) = table_row_ranges {
                let col_modes = active_table
                    .as_ref()
                    .map(|table| table.col_modes.as_slice())
                    .unwrap_or(&[]);
                for (col_idx, (cell_start, cell_end)) in ranges.into_iter().enumerate() {
                    let mode = col_modes
                        .get(col_idx)
                        .copied()
                        .unwrap_or(TableColumnMode::Checked);
                    if mode == TableColumnMode::SkipAll {
                        continue;
                    }
                    ctx.collect_segment_findings(
                        &raw[cell_start..cell_end],
                        prompt_path,
                        line_no,
                        SegmentMode {
                            own_line: false,
                            skip_dot_relative: mode == TableColumnMode::SkipDotRelativeUrls,
                        },
                        &mut seen,
                        &mut findings,
                    );
                }
            } else {
                let subject = trimmed.trim_start_matches(['-', '*', '+']).trim_start();
                let own_line = subject.starts_with("Own ");
                ctx.collect_segment_findings(
                    raw,
                    prompt_path,
                    line_no,
                    SegmentMode {
                        own_line,
                        skip_dot_relative: false,
                    },
                    &mut seen,
                    &mut findings,
                );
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

    #[test]
    fn table_row_ranges_handle_pipes_and_escapes() {
        let cells = |line: &str| -> Option<Vec<String>> {
            split_table_row_ranges(line).map(|ranges| {
                ranges
                    .into_iter()
                    .map(|(s, e)| line[s..e].trim().to_string())
                    .collect()
            })
        };
        assert_eq!(
            cells("| Source | Generated file | Browser URL |"),
            Some(vec![
                "Source".to_string(),
                "Generated file".to_string(),
                "Browser URL".to_string()
            ])
        );
        assert_eq!(
            cells("Source | Generated file | Browser URL"),
            Some(vec![
                "Source".to_string(),
                "Generated file".to_string(),
                "Browser URL".to_string()
            ])
        );
        assert_eq!(
            cells(r"| `docs/source.md` | `a\|b` | `./docs/page.html` |"),
            Some(vec![
                "`docs/source.md`".to_string(),
                r"`a\|b`".to_string(),
                "`./docs/page.html`".to_string()
            ])
        );
        assert_eq!(cells("no pipes here"), None);
        assert_eq!(cells("|"), None);
    }

    #[test]
    fn table_column_classifier_distinguishes_urls_generated_outputs_and_sources() {
        for skipped in [
            "Browser URL",
            "URL",
            "Relative URL",
            "Site URL (published)",
            "Href",
            "Generated file",
            "Generated output",
            "Generated HTML",
            "Build output",
            "Published file",
            "Rendered page",
        ] {
            assert_eq!(
                classify_table_column(skipped),
                TableColumnMode::SkipAll,
                "expected column {skipped:?} to skip all entries"
            );
        }
        for relative_only in ["Browser link", "Site link", "Link", "Route", "Web route"] {
            assert_eq!(
                classify_table_column(relative_only),
                TableColumnMode::SkipDotRelativeUrls,
                "expected column {relative_only:?} to skip only ./ relative URLs"
            );
        }
        for checked in [
            "Source",
            "Source file",
            "Input",
            "Authored file",
            "File",
            "Path",
            "Module",
            "Output file",
            "URL parser",
            "URL source",
            "URL file",
            "Route file",
            "Route handler",
            "Source link",
            "Prompt link",
            "Generated from",
            "Generated source",
            "Generated tests",
        ] {
            assert_eq!(
                classify_table_column(checked),
                TableColumnMode::Checked,
                "expected column {checked:?} to remain checked"
            );
        }
    }

    #[test]
    fn inline_url_span_detection_is_scoped_to_labeled_urls() {
        let flags = |line: &str| -> Vec<bool> {
            let spans = code_spans(line);
            let mut prev = false;
            spans
                .iter()
                .enumerate()
                .map(|(idx, _)| {
                    let matched = is_inline_url_span(line, &spans, idx, prev);
                    prev = matched;
                    matched
                })
                .collect()
        };

        assert_eq!(flags("- Browser URL: `./docs/page.html`"), [true]);
        assert_eq!(
            flags("- Renders `docs/source.md` to browser URL `./docs/page.html`."),
            [false, true]
        );
        assert_eq!(
            flags("- Browser URLs: `./docs/page.html` and `./docs/other.html`, from `docs/source.md`."),
            [true, true, false]
        );
        assert_eq!(
            flags("- Browser URL `./docs/page.html`, `src/Missing.rs`."),
            [true, false]
        );
        assert_eq!(flags("- Links to `./docs/page.html` from the nav."), [true]);
        assert_eq!(flags("- The README links to `docs/Missing.md`."), [false]);
        assert_eq!(flags("- Adds a link to `src/Missing.rs`."), [false]);
        assert_eq!(flags("- Browser link: `./docs/page.html`"), [true]);
        assert_eq!(flags("- Browser link: `docs/Missing.md`"), [false]);
        assert_eq!(flags("- Docs link `docs/Missing.md`"), [false]);
        assert_eq!(flags("- **Link:** `./docs/page.html`"), [true]);
        assert_eq!(flags("- `./docs/page.html` (browser URL)"), [true]);
        assert_eq!(
            flags("Serve the browser URL. `docs/missing.md` builds it."),
            [false]
        );
        assert_eq!(
            flags("- The URL parser lives in `docs/missing.md`."),
            [false]
        );
        assert_eq!(flags("- Source: `./docs/missing.md`"), [false]);
        assert_eq!(flags("- `./docs/missing.md` (source file)"), [false]);
        assert_eq!(flags("- Link `docs/missing.md` into the build."), [false]);
    }
}

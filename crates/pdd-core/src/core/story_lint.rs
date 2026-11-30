// Prompt: prompts/pdd-core/story-lint.prompt.md

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::core::discovery::{
    detect_fence_open, extract_markdown_link_targets, is_fence_close, normalize_text,
    strip_html_comments_preserving_lines, FenceState,
};
use crate::core::paths::{canonical_repo_path_checked, resolve_relative_repo_path};

pub const MAX_STORY_CRITERIA: usize = 6;
pub const MAX_STORY_LINES: usize = 35;
pub const MAX_EXCERPT_CHARS: usize = 140;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoryLintProblem {
    pub path: String,
    pub line: usize,
    pub code: String,
    pub severity: String,
    pub message: String,
    pub fix: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoryLintResult {
    pub ok: bool,
    pub path: String,
    pub problems: Vec<StoryLintProblem>,
}

pub fn is_lintable_story_path(path: &str) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if !lower.ends_with(".md") {
        return false;
    }
    let segs: Vec<&str> = lower.split('/').collect();
    if segs.len() < 2 {
        return false;
    }
    let dirs = &segs[..segs.len() - 1];
    let has_user_stories = dirs.contains(&"user_stories");
    let has_pdd_stories = dirs.windows(2).any(|w| w[0] == "pdd" && w[1] == "stories");
    if !has_user_stories && !has_pdd_stories {
        return false;
    }
    let base = segs[segs.len() - 1];
    base != "plan.md" && base != "readme.md"
}

fn truncate_excerpt(line: &str) -> String {
    let trimmed = line.trim();
    let count = trimmed.chars().count();
    if count <= MAX_EXCERPT_CHARS {
        trimmed.to_string()
    } else {
        let mut out: String = trimmed.chars().take(MAX_EXCERPT_CHARS - 1).collect();
        out.push('…');
        out
    }
}

fn ascii_words(line: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut cur = String::new();
    for ch in line.chars() {
        if ch.is_ascii_alphanumeric() {
            cur.push(ch.to_ascii_lowercase());
        } else if !cur.is_empty() {
            words.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        words.push(cur);
    }
    words
}

fn matches_generic_role(line: &str) -> bool {
    let lower: Vec<u8> = line.bytes().map(|b| b.to_ascii_lowercase()).collect();
    let len = lower.len();
    let mut i = 0;
    while i + 2 <= len {
        let start_ok = i == 0 || !lower[i - 1].is_ascii_alphanumeric();
        if start_ok && lower[i..].starts_with(b"as") {
            let mut j = i + 2;
            let ws0 = j;
            while j < len && lower[j].is_ascii_whitespace() {
                j += 1;
            }
            if j > ws0 {
                let art_len = if lower[j..].starts_with(b"the")
                    && (j + 3 == len || lower[j + 3].is_ascii_whitespace())
                {
                    3
                } else if lower[j..].starts_with(b"an")
                    && (j + 2 == len || lower[j + 2].is_ascii_whitespace())
                {
                    2
                } else if lower[j..].starts_with(b"a")
                    && (j + 1 == len || lower[j + 1].is_ascii_whitespace())
                {
                    1
                } else {
                    0
                };
                if art_len > 0 {
                    j += art_len;
                    while j < len && lower[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if lower[j..].starts_with(b"end-") || lower[j..].starts_with(b"end ") {
                        j += 4;
                    }
                    let role_len = if lower[j..].starts_with(b"user") {
                        4
                    } else if lower[j..].starts_with(b"system") || lower[j..].starts_with(b"caller")
                    {
                        6
                    } else {
                        0
                    };
                    if role_len > 0 {
                        let k = j + role_len;
                        let end_word = k == len || !lower[k].is_ascii_alphanumeric();
                        if end_word {
                            let mut r = k;
                            while r < len && lower[r].is_ascii_whitespace() {
                                r += 1;
                            }
                            let rest = &lower[r..];
                            if rest.is_empty()
                                || rest.starts_with(b",")
                                || rest.starts_with(b";")
                                || rest.starts_with(b".")
                                || rest.starts_with(b"i want")
                                || rest.starts_with(b"i can")
                                || rest.starts_with(b"i need")
                            {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    false
}

fn has_concrete_anchor(line: &str) -> bool {
    let w = ascii_words(line);
    for i in 0..w.len() {
        if (w[i] == "exit" || w[i] == "exits")
            && i + 3 < w.len()
            && w[i + 1] == "with"
            && (w[i + 2] == "code" || w[i + 2] == "status")
            && w[i + 3].bytes().all(|b| b.is_ascii_digit())
        {
            return true;
        }
        if w[i] == "http"
            && i + 1 < w.len()
            && w[i + 1].len() == 3
            && w[i + 1].bytes().all(|b| b.is_ascii_digit())
        {
            return true;
        }
        if w[i] == "status" {
            if i + 1 < w.len() && w[i + 1].bytes().all(|b| b.is_ascii_digit()) {
                return true;
            }
            if i + 2 < w.len() && w[i + 1] == "code" && w[i + 2].bytes().all(|b| b.is_ascii_digit())
            {
                return true;
            }
        }
        if w[i].bytes().all(|b| b.is_ascii_digit())
            && i + 1 < w.len()
            && (w[i + 1] == "time" || w[i + 1] == "times")
        {
            return true;
        }
        if w[i] == "saves" && i + 1 < w.len() && w[i + 1] == "nothing" {
            return true;
        }
    }
    false
}

fn has_vague_filler(line: &str) -> bool {
    let w = ascii_words(line);
    for i in 0..w.len() {
        if matches!(
            w[i].as_str(),
            "seamlessly" | "gracefully" | "properly" | "correctly"
        ) {
            return true;
        }
        if w[i] == "as" && i + 1 < w.len() && w[i + 1] == "expected" {
            return true;
        }
    }
    false
}

fn is_runner_command_content(inner: &str) -> bool {
    let first = inner.split_whitespace().next().unwrap_or("");
    matches!(
        first.to_ascii_lowercase().as_str(),
        "node" | "npm" | "pnpm" | "yarn" | "pytest" | "cargo" | "go" | "pdd" | "pdd-core"
    )
}

fn strip_runner_commands(line: &str) -> String {
    let chars: Vec<char> = line.chars().collect();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '`' || c == '"' || c == '\'' {
            let boundary_before = i == 0 || !chars[i - 1].is_alphanumeric();
            if c == '\'' && !boundary_before {
                out.push(c);
                i += 1;
                continue;
            }
            if let Some(close_rel) = chars[i + 1..].iter().position(|&ch| ch == c) {
                let close_idx = i + 1 + close_rel;
                let inner: String = chars[i + 1..close_idx].iter().collect();
                if is_runner_command_content(&inner) {
                    out.push(' ');
                    i = close_idx + 1;
                    continue;
                }
            }
        }
        out.push(c);
        i += 1;
    }
    out
}

fn has_quoted_ui_literal(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '"' {
            if let Some(rel) = chars[i + 1..].iter().position(|&ch| ch == '"') {
                if rel > 0 {
                    return true;
                }
                i = i + 1 + rel + 1;
                continue;
            }
        } else if c == '\'' {
            let before_ok = i == 0 || !chars[i - 1].is_alphanumeric();
            if before_ok {
                if let Some(rel) = chars[i + 1..].iter().position(|&ch| ch == '\'') {
                    let close_idx = i + 1 + rel;
                    let after_ok =
                        close_idx + 1 == chars.len() || !chars[close_idx + 1].is_alphanumeric();
                    if rel > 0 && after_ok {
                        return true;
                    }
                    i = close_idx + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    false
}

fn strip_quoted_spans(line: &str) -> String {
    let chars: Vec<char> = line.chars().collect();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '"' || c == '`' {
            if let Some(rel) = chars[i + 1..].iter().position(|&ch| ch == c) {
                out.push(' ');
                i = i + 1 + rel + 1;
                continue;
            }
        } else if c == '\'' {
            let before_ok = i == 0 || !chars[i - 1].is_alphanumeric();
            if before_ok {
                if let Some(rel) = chars[i + 1..].iter().position(|&ch| ch == '\'') {
                    let close_idx = i + 1 + rel;
                    let after_ok =
                        close_idx + 1 == chars.len() || !chars[close_idx + 1].is_alphanumeric();
                    if after_ok {
                        out.push(' ');
                        i = close_idx + 1;
                        continue;
                    }
                }
            }
        }
        out.push(c);
        i += 1;
    }
    out
}

fn is_numbered_criterion(line: &str) -> bool {
    let trimmed = line.trim_start_matches([' ', '\t']);
    let digits = trimmed.bytes().take_while(|b| b.is_ascii_digit()).count();
    if digits == 0 {
        return false;
    }
    let after = &trimmed[digits..];
    let Some(rest) = after.strip_prefix('.').or_else(|| after.strip_prefix(')')) else {
        return false;
    };
    (rest.starts_with(' ') || rest.starts_with('\t')) && !rest.trim().is_empty()
}

fn is_top_level_bullet(line: &str) -> bool {
    let bytes = line.as_bytes();
    bytes.len() >= 2
        && matches!(bytes[0], b'-' | b'*' | b'+')
        && matches!(bytes[1], b' ' | b'\t')
        && !line[2..].trim().is_empty()
}

fn extract_prompt_paths_from_boundary_line(
    story_path: &str,
    line: &str,
) -> Vec<(String, Option<String>)> {
    let mut out = Vec::new();
    for raw_tok in line.split(|c: char| {
        c.is_whitespace() || matches!(c, ',' | ';' | '"' | '\'' | '`' | '(' | ')' | '[' | ']')
    }) {
        let tok = raw_tok.trim();
        if tok.to_ascii_lowercase().ends_with(".prompt.md") {
            let resolved = if canonical_repo_path_checked(tok).is_ok() {
                Some(tok.to_string())
            } else {
                resolve_relative_repo_path(story_path, tok)
            };
            out.push((tok.to_string(), resolved));
        }
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StorySection {
    Intro,
    Acceptance,
    MustNotChange,
    Other,
}

pub fn lint_story(
    path: &str,
    raw_text: &str,
    criteria_hygiene: bool,
    visible_files: Option<&BTreeSet<String>>,
) -> StoryLintResult {
    let norm = normalize_text(raw_text);
    let clean = strip_html_comments_preserving_lines(&norm);
    let orig_lines: Vec<&str> = norm.lines().collect();
    let lines: Vec<&str> = clean.lines().collect();

    let mut problems: Vec<StoryLintProblem> = Vec::new();
    let mut fence: Option<(FenceState, bool)> = None; // (state, is_pdd_boundary)
    let mut section = StorySection::Intro;

    let mut acceptance_heading_line: Option<usize> = None;
    let mut first_non_empty_line: Option<usize> = None;
    let mut numbered_lines: Vec<usize> = Vec::new();
    let mut bullet_lines: Vec<usize> = Vec::new();

    for (idx, line) in lines.iter().enumerate() {
        let line_no = idx + 1;
        let orig_line = orig_lines.get(idx).copied().unwrap_or(line);

        if first_non_empty_line.is_none() && !line.trim().is_empty() {
            first_non_empty_line = Some(line_no);
        }

        if let Some((open, is_boundary)) = fence {
            if is_fence_close(line, open) {
                fence = None;
                continue;
            }
            if is_boundary {
                if let Some(vis) = visible_files {
                    for (raw_tok, resolved) in extract_prompt_paths_from_boundary_line(path, line) {
                        let exists = resolved.as_deref().is_some_and(|r| vis.contains(r));
                        if !exists {
                            problems.push(StoryLintProblem {
                                path: path.to_string(),
                                line: line_no,
                                code: "story-broken-prompt-ref".to_string(),
                                severity: "error".to_string(),
                                message: format!(
                                    "Prompt reference \"{raw_tok}\" in pdd-boundary does not exist in Git-visible files"
                                ),
                                fix: "update or remove the broken .prompt.md reference".to_string(),
                                excerpt: truncate_excerpt(orig_line),
                            });
                        }
                    }
                }
            }
            continue;
        }

        if let Some((f, info)) = detect_fence_open(line) {
            let lang = info.split_whitespace().next().unwrap_or("");
            fence = Some((f, lang.eq_ignore_ascii_case("pdd-boundary")));
            continue;
        }

        // Check broken .prompt.md Markdown links anywhere outside fences
        if let Some(vis) = visible_files {
            for target in extract_markdown_link_targets(line) {
                let lower = target.to_ascii_lowercase();
                if lower.starts_with("http://")
                    || lower.starts_with("https://")
                    || lower.starts_with("mailto:")
                    || target.starts_with('#')
                {
                    continue;
                }
                let stripped = target.split('#').next().unwrap_or("").trim();
                if !stripped.to_ascii_lowercase().ends_with(".prompt.md") {
                    continue;
                }
                let resolved = resolve_relative_repo_path(path, stripped).or_else(|| {
                    if canonical_repo_path_checked(stripped).is_ok() && vis.contains(stripped) {
                        Some(stripped.to_string())
                    } else {
                        None
                    }
                });
                let exists = resolved.as_deref().is_some_and(|r| vis.contains(r));
                if !exists {
                    problems.push(StoryLintProblem {
                        path: path.to_string(),
                        line: line_no,
                        code: "story-broken-prompt-ref".to_string(),
                        severity: "error".to_string(),
                        message: format!(
                            "Broken prompt link \"{target}\" does not resolve to a Git-visible .prompt.md file"
                        ),
                        fix: "point the link to an existing .prompt.md file".to_string(),
                        excerpt: truncate_excerpt(orig_line),
                    });
                }
            }
        }

        if let Some(rest) = line.strip_prefix("## ") {
            let heading = rest.trim();
            if heading.eq_ignore_ascii_case("acceptance")
                || heading.eq_ignore_ascii_case("acceptance criteria")
            {
                section = StorySection::Acceptance;
                if acceptance_heading_line.is_none() {
                    acceptance_heading_line = Some(line_no);
                }
            } else if heading.eq_ignore_ascii_case("what must not change")
                || heading.eq_ignore_ascii_case("must not change")
            {
                section = StorySection::MustNotChange;
            } else {
                section = StorySection::Other;
            }
            continue;
        }

        let in_clarity_scope = line.starts_with("# ")
            || matches!(
                section,
                StorySection::Intro | StorySection::Acceptance | StorySection::MustNotChange
            );

        if in_clarity_scope && matches_generic_role(line) {
            problems.push(StoryLintProblem {
                path: path.to_string(),
                line: line_no,
                code: "story-generic-role".to_string(),
                severity: "warn".to_string(),
                message: "Use a specific actor role instead of generic \"user\", \"system\", or \"caller\"".to_string(),
                fix: "replace the generic role with a concrete actor (for example \"checkout customer\" or \"release engineer\")".to_string(),
                excerpt: truncate_excerpt(orig_line),
            });
        }

        if section == StorySection::Acceptance {
            if is_numbered_criterion(line) {
                numbered_lines.push(line_no);
            } else if is_top_level_bullet(line) {
                bullet_lines.push(line_no);
            }

            if !line.trim().is_empty() {
                let without_runners = strip_runner_commands(line);
                let grounded = has_quoted_ui_literal(&without_runners)
                    || has_concrete_anchor(&without_runners);
                if !grounded {
                    let unquoted = strip_quoted_spans(&without_runners);
                    if has_vague_filler(&unquoted) {
                        problems.push(StoryLintProblem {
                            path: path.to_string(),
                            line: line_no,
                            code: "story-vague-criterion".to_string(),
                            severity: "warn".to_string(),
                            message: "Acceptance criterion uses vague filler without a concrete quoted output or outcome anchor".to_string(),
                            fix: "state the exact observable output, status, or exit code".to_string(),
                            excerpt: truncate_excerpt(orig_line),
                        });
                    }
                }
            }
        }
    }

    if criteria_hygiene {
        let item_lines = if !numbered_lines.is_empty() {
            &numbered_lines
        } else {
            &bullet_lines
        };

        if acceptance_heading_line.is_none() || item_lines.is_empty() {
            let report_line = acceptance_heading_line
                .or(first_non_empty_line)
                .unwrap_or(1);
            let excerpt = orig_lines
                .get(report_line.saturating_sub(1))
                .copied()
                .map(truncate_excerpt)
                .unwrap_or_default();
            problems.push(StoryLintProblem {
                path: path.to_string(),
                line: report_line,
                code: "story-missing-criteria".to_string(),
                severity: "error".to_string(),
                message: "Story must include a \"## Acceptance criteria\" section with at least 1 acceptance item".to_string(),
                fix: "add \"## Acceptance criteria\" with numbered observable items".to_string(),
                excerpt,
            });
        } else if item_lines.len() > MAX_STORY_CRITERIA {
            let seventh_line = item_lines[MAX_STORY_CRITERIA];
            let excerpt = orig_lines
                .get(seventh_line.saturating_sub(1))
                .copied()
                .map(truncate_excerpt)
                .unwrap_or_default();
            problems.push(StoryLintProblem {
                path: path.to_string(),
                line: seventh_line,
                code: "story-bloated-criteria".to_string(),
                severity: "warn".to_string(),
                message: format!(
                    "Story has {} acceptance criteria (max {MAX_STORY_CRITERIA})",
                    item_lines.len()
                ),
                fix: "split or tighten acceptance criteria to at most 6 focused items".to_string(),
                excerpt,
            });
        }

        let mut trimmed_line_count = orig_lines.len();
        while trimmed_line_count > 0 && orig_lines[trimmed_line_count - 1].trim().is_empty() {
            trimmed_line_count -= 1;
        }
        if trimmed_line_count > MAX_STORY_LINES {
            let line_no = MAX_STORY_LINES + 1;
            let excerpt = orig_lines
                .get(line_no - 1)
                .copied()
                .map(truncate_excerpt)
                .unwrap_or_default();
            problems.push(StoryLintProblem {
                path: path.to_string(),
                line: line_no,
                code: "story-too-long".to_string(),
                severity: "warn".to_string(),
                message: format!(
                    "Story is {trimmed_line_count} lines long (max {MAX_STORY_LINES} lines)"
                ),
                fix:
                    "move implementation details to the owning .prompt.md and keep Stories concise"
                        .to_string(),
                excerpt,
            });
        }
    }

    problems.sort_by(|a, b| (a.line, &a.code).cmp(&(b.line, &b.code)));
    let ok = problems.is_empty();
    StoryLintResult {
        ok,
        path: path.to_string(),
        problems,
    }
}

pub fn format_story_lint(result: &StoryLintResult) -> String {
    let mut out = String::new();
    for p in &result.problems {
        let sev = if p.severity == "error" {
            "Error"
        } else {
            "Warning"
        };
        out.push_str(&format!(
            "{sev}: story: {}:{} [{}] {}. Fix: {}.\n",
            p.path, p.line, p.code, p.message, p.fix
        ));
    }
    out
}

// Prompt: prompts/cli/story-lint.prompt.md

pub use pdd_core::graph::facts::is_lintable_story_path;
use pdd_core::scenario::{extract_story_criteria, normalize_line_endings};
use pdd_infra::test_paths::is_candidate_scenario_json_path;
use regex::Regex;
use serde::Serialize;
use std::sync::OnceLock;

#[derive(Debug, Clone, Serialize)]
pub struct StoryProblem {
    path: String,
    line: usize,
    code: String,
    severity: String,
    message: String,
    fix: String,
    excerpt: String,
}

impl StoryProblem {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn severity(&self) -> &str {
        &self.severity
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn fix(&self) -> &str {
        &self.fix
    }

    pub fn excerpt(&self) -> &str {
        &self.excerpt
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct StoryLintResult {
    ok: bool,
    path: String,
    problems: Vec<StoryProblem>,
}

impl StoryLintResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn problems(&self) -> &[StoryProblem] {
        &self.problems
    }
}

fn trim_excerpt(line: &str) -> String {
    let trimmed = line.trim();
    if trimmed.chars().count() <= 140 {
        trimmed.to_string()
    } else {
        let mut s: String = trimmed.chars().take(139).collect();
        s.push('…');
        s
    }
}

fn blank_html_comments_preserving_newlines(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(open) = rest.find("<!--") {
        out.push_str(&rest[..open]);
        let after_open = &rest[open + 4..];
        if let Some(close) = after_open.find("-->") {
            let comment = &rest[open..open + 4 + close + 3];
            for ch in comment.chars() {
                out.push(if ch == '\n' { ch } else { ' ' });
            }
            rest = &after_open[close + 3..];
        } else {
            out.push_str(&rest[open..]);
            return out;
        }
    }
    out.push_str(rest);
    out
}

fn strip_fences_and_comments_preserving_lines(normalized: &str) -> (String, Option<usize>) {
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static AC_HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re = FENCE_RE.get_or_init(|| Regex::new(r"^\s*(`{3,}|~{3,})(.*)$").expect("re"));
    let ac_re = AC_HEADING_RE.get_or_init(|| {
        Regex::new(r"(?i)^#{2,3}[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*:?[ \t]*$").expect("re")
    });

    let without_comments = blank_html_comments_preserving_newlines(normalized);
    let mut out = Vec::new();
    let mut fence: Option<(char, usize)> = None;
    let mut criteria_heading_line: Option<usize> = None;

    for (idx, line) in without_comments.split('\n').enumerate() {
        if let Some(cap) = fence_re.captures(line) {
            let marker = &cap[1];
            let rest = &cap[2];
            let fch = marker.chars().next().unwrap_or('`');
            let flen = marker.len();
            match fence {
                None => {
                    if !(fch == '`' && rest.contains('`')) {
                        fence = Some((fch, flen));
                        out.push("");
                        continue;
                    }
                }
                Some((cur_ch, cur_len)) => {
                    if fch == cur_ch && flen >= cur_len && rest.trim().is_empty() {
                        fence = None;
                        out.push("");
                        continue;
                    }
                }
            }
        }
        if fence.is_some() {
            out.push("");
            continue;
        }
        if criteria_heading_line.is_none() && ac_re.is_match(line) {
            criteria_heading_line = Some(idx + 1);
        }
        out.push(line);
    }
    (out.join("\n"), criteria_heading_line)
}

pub fn lint_story_with_options(
    text: &str,
    path: &str,
    criteria_hygiene: bool,
    has_paired_scenario: bool,
) -> StoryLintResult {
    let normalized = normalize_line_endings(text);
    let raw_lines: Vec<&str> = normalized.split('\n').collect();
    let (cleaned, criteria_heading_line) = strip_fences_and_comments_preserving_lines(&normalized);
    let mut problems: Vec<StoryProblem> = Vec::new();

    if criteria_hygiene && has_paired_scenario {
        let criteria = extract_story_criteria(Some(&cleaned));
        if criteria.is_empty() {
            let first_idx = raw_lines.iter().position(|r| !r.trim().is_empty());
            let line_no = criteria_heading_line.unwrap_or_else(|| first_idx.map_or(1, |i| i + 1));
            let excerpt = trim_excerpt(
                raw_lines
                    .get(line_no.saturating_sub(1))
                    .copied()
                    .unwrap_or(""),
            );
            let message = if criteria_heading_line.is_none() {
                "Story paired with a scenario JSON has 0 acceptance criteria. Add \"## Acceptance criteria\" with concrete, user-observable acceptance items."
            } else {
                "\"## Acceptance criteria\" lists 0 acceptance items. Add concrete, user-observable numbered or bulleted acceptance items."
            };
            problems.push(StoryProblem {
                path: path.to_string(),
                line: line_no,
                code: "story-missing-criteria".to_string(),
                severity: "error".to_string(),
                message: message.to_string(),
                fix: format!(
                    "Add numbered acceptance criteria under \"## Acceptance criteria\" in {path}"
                ),
                excerpt,
            });
        }
    }

    problems.sort_by_key(|p| p.line);
    let ok = !problems.iter().any(|p| p.severity == "error");
    StoryLintResult {
        ok,
        path: path.to_string(),
        problems,
    }
}

pub fn lint_story(text: &str, path: &str, criteria_hygiene: bool) -> StoryLintResult {
    lint_story_with_options(text, path, criteria_hygiene, true)
}

pub fn is_candidate_scenario_json(rel_path: &str) -> bool {
    is_candidate_scenario_json_path(rel_path, true)
}

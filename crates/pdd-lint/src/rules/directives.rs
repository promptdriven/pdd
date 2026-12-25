// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Shared Markdown directive parser for `<!-- pdd-lint-disable <code> -->`.
//!
//! Tracks fenced code blocks (` ``` ` and `~~~`) — preserving blockquote depth so
//! blockquoted fences inside an outer fence (`~~~markdown\n> ~~~\n...`) cannot prematurely
//! close the outer fence — recognizes fences opened on list-marker lines, ignores directives
//! inside blockquotes/lists, ignores trailing prose comments, and respects explicit
//! split-rule overrides configured in `pdd.json`.

use crate::rules::registry::legacy_umbrella_code;
use std::collections::HashSet;

fn token_matches_code(
    tok: &str,
    code: &str,
    allow_all_wildcard: bool,
    explicit_rule_overrides: Option<&HashSet<String>>,
) -> bool {
    if (allow_all_wildcard && tok.eq_ignore_ascii_case("all")) || tok.eq_ignore_ascii_case(code) {
        return true;
    }
    if let Some(umbrella) = legacy_umbrella_code(code) {
        let split_explicitly_configured =
            explicit_rule_overrides.is_some_and(|set| set.contains(code));
        if !split_explicitly_configured && tok.eq_ignore_ascii_case(umbrella) {
            return true;
        }
    }
    false
}

/// Strip an optional single Markdown list marker (`- `, `* `, `+ `, `1. `, `1) `, or empty `-`/`1.`),
/// returning `(matched, marker_width, rest)` while leaving extra post-marker indentation intact so
/// callers can compute CommonMark list content columns and distinguish indented code blocks from fences.
fn strip_optional_list_marker(line: &str, col_before: usize) -> (bool, usize, &str) {
    let bytes = line.as_bytes();
    if !bytes.is_empty() && matches!(bytes[0], b'-' | b'*' | b'+') {
        if bytes.len() == 1 {
            return (true, 2, "");
        }
        if matches!(bytes[1], b' ' | b'\t') {
            let width = if bytes[1] == b'\t' {
                1 + (4 - ((col_before + 1) % 4))
            } else {
                2
            };
            return (true, width, &line[2..]);
        }
    }
    let digits = bytes.iter().take_while(|b| b.is_ascii_digit()).count();
    if digits > 0 && digits <= 9 && bytes.len() > digits && matches!(bytes[digits], b'.' | b')') {
        let marker_len = digits + 1;
        if bytes.len() == marker_len {
            return (true, marker_len + 1, "");
        }
        if matches!(bytes[marker_len], b' ' | b'\t') {
            let width = if bytes[marker_len] == b'\t' {
                marker_len + (4 - ((col_before + marker_len) % 4))
            } else {
                marker_len + 1
            };
            return (true, width, &line[marker_len + 1..]);
        }
    }
    (false, 0, line)
}

/// Compute CommonMark list item content column after stripping a list marker (`marker_width` already
/// includes the marker + its first separating space/tab). 1..=3 extra spaces before non-space
/// content shift the content column; 4+ extra spaces (indented code) or blank keep `base_col`.
fn list_item_content_col(base_col: usize, after_marker: &str) -> usize {
    let (extra_spaces, after_spaces, extra_tab) = measure_indent(after_marker);
    if !after_spaces.is_empty() && !extra_tab && extra_spaces <= 3 {
        base_col + extra_spaces
    } else {
        base_col
    }
}

/// Count leading indentation width (spaces = 1, tabs = 4) and return `(indent, rest, has_tab)`.
fn measure_indent(s: &str) -> (usize, &str, bool) {
    let mut cols = 0usize;
    let mut byte_idx = 0usize;
    let mut has_tab = false;
    for (i, ch) in s.char_indices() {
        match ch {
            ' ' => {
                cols += 1;
                byte_idx = i + 1;
            }
            '\t' => {
                cols += 4 - (cols % 4);
                has_tab = true;
                byte_idx = i + 1;
            }
            _ => break,
        }
    }
    (cols, &s[byte_idx..], has_tab)
}

/// Strip leading blockquote `>` markers WITHOUT consuming trailing spaces after the final `>`
/// so indentation relative to the blockquote container stays measurable.
fn strip_blockquotes_keep_indent(mut line: &str) -> (usize, &str) {
    let mut bq_depth = 0usize;
    loop {
        let (indent, rest, has_tab) = measure_indent(line);
        if indent <= 3 && !has_tab {
            if let Some(after) = rest.strip_prefix('>') {
                bq_depth += 1;
                line = after.strip_prefix(' ').unwrap_or(after);
                continue;
            }
        }
        break;
    }
    (bq_depth, line)
}

struct OpeningFence<'a> {
    ch: char,
    len: usize,
    bq_depth: usize,
    container_indent: usize,
    list_cols: Vec<usize>,
    tail: &'a str,
}

#[derive(Clone, Copy)]
struct OpenFence {
    ch: char,
    len: usize,
    bq_depth: usize,
    container_indent: usize,
    list_min_col: Option<usize>,
}

/// Detect an opening Markdown code fence (` ``` ` or `~~~`), stripping nested blockquote and
/// list markers (`- - ~~~html`) while tracking container indentation (NOT the opening fence's
/// own 0..=3 leading spaces) so closing fences follow CommonMark §4.5's 0..=3-space rule
/// relative to the enclosing container.
fn opening_fence_run(line: &str, active_list_base: usize) -> Option<OpeningFence<'_>> {
    let (bq_depth, after_bq) = strip_blockquotes_keep_indent(line);
    let mut container_indent = if bq_depth == 0 { active_list_base } else { 0 };
    let mut col = 0usize;
    let mut cur = after_bq;
    let mut list_cols = Vec::new();
    let mut first_step = true;
    loop {
        let (indent, no_indent, has_tab) = measure_indent(cur);
        let max_rel_indent = if first_step && bq_depth == 0 {
            active_list_base + 3
        } else {
            3
        };
        if indent > max_rel_indent || (has_tab && active_list_base == 0) {
            return None;
        }
        first_step = false;
        col += indent;
        let (had_list, marker_width, after_list) = strip_optional_list_marker(no_indent, col);
        if had_list {
            let base_col = col + marker_width;
            let content_col = list_item_content_col(base_col, after_list);
            list_cols.push(content_col);
            container_indent = content_col;
            col = base_col;
            cur = after_list;
            continue;
        }
        cur = no_indent;
        break;
    }
    let first = cur.chars().next()?;
    if first != '`' && first != '~' {
        return None;
    }
    let len = cur.chars().take_while(|&c| c == first).count();
    if len < 3 {
        return None;
    }
    Some(OpeningFence {
        ch: first,
        len,
        bq_depth,
        container_indent,
        list_cols,
        tail: &cur[len..],
    })
}

/// Detect a closing Markdown code fence matching the opening fence's blockquote depth AND
/// respecting CommonMark's max 3-space closing-fence indentation rule relative to the opening
/// container (`~~~markdown\n    ~~~\n` stays fence content, while `- ~~~html\n    ~~~\n` closes).
fn closes_open_fence(
    line: &str,
    fch: char,
    flen: usize,
    open_bq_depth: usize,
    open_indent: usize,
) -> bool {
    let (bq_depth, after_bq) = strip_blockquotes_keep_indent(line);
    if bq_depth != open_bq_depth {
        return false;
    }
    let (close_indent, rest, has_tab) = measure_indent(after_bq);
    if open_indent == 0 && has_tab {
        return false;
    }
    if close_indent > open_indent + 3 {
        return false;
    }
    let Some(first) = rest.chars().next() else {
        return false;
    };
    if first != fch {
        return false;
    }
    let len = rest.chars().take_while(|&c| c == first).count();
    len >= flen && rest[len..].trim().is_empty()
}

/// Extract valid rule-code tokens from a `pdd-lint-disable ...` payload, stopping before
/// prose separators (`--`, `—`, `(`, `;`) or non-code prose words. Accepts `"all"` ONLY
/// when it is the leading token (e.g., `all` or `all -- legacy reason`), never when `"all"`
/// appears later inside prose (`foo-bar because all rows vary`).
fn extract_directive_tokens(after: &str) -> (Vec<&str>, bool) {
    let head = after
        .split("--")
        .next()
        .unwrap_or(after)
        .split(['—', '(', ';'])
        .next()
        .unwrap_or(after);
    let raw_tokens: Vec<&str> = head
        .split(|c: char| c.is_whitespace() || c == ',' || c == ':')
        .filter(|t| !t.is_empty())
        .collect();
    if raw_tokens
        .first()
        .is_some_and(|t| t.eq_ignore_ascii_case("all"))
    {
        return (vec![raw_tokens[0]], true);
    }
    let mut out = Vec::new();
    for tok in raw_tokens {
        let is_kebab_code = tok.contains('-')
            && tok
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_');
        if is_kebab_code {
            out.push(tok);
        } else {
            break;
        }
    }
    (out, false)
}

/// True when `markdown_text` contains an inline HTML comment directive
/// `<!-- pdd-lint-disable <code> -->` outside fenced code blocks (and not inside blockquotes/lists).
pub(crate) fn markdown_suppresses_code(markdown_text: &str, code: &str) -> bool {
    markdown_suppresses_code_with_overrides(markdown_text, code, None)
}

/// Same as `markdown_suppresses_code`, respecting explicit split-rule overrides configured
/// in `pdd.json`.
pub(crate) fn markdown_suppresses_code_with_overrides(
    markdown_text: &str,
    code: &str,
    explicit_rule_overrides: Option<&HashSet<String>>,
) -> bool {
    let mut open_fence: Option<OpenFence> = None;
    let mut active_list_indents: Vec<usize> = Vec::new();
    for raw_line in markdown_text.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(fence) = open_fence {
            let line_bq_depth = strip_blockquotes_keep_indent(line).0;
            let (line_indent, _, line_has_tab) = measure_indent(line);
            if fence.bq_depth > 0 && line_bq_depth < fence.bq_depth {
                // In CommonMark, leaving a blockquote closes any fenced block opened inside it.
                open_fence = None;
            } else if fence.list_min_col.is_some_and(|min_col| {
                fence.bq_depth == 0
                    && !line.trim().is_empty()
                    && !line_has_tab
                    && line_indent < min_col
            }) {
                // In CommonMark, returning to a shallower indentation than the list item's
                // content column closes any unclosed fence opened inside that list item.
                open_fence = None;
            } else {
                if closes_open_fence(
                    line,
                    fence.ch,
                    fence.len,
                    fence.bq_depth,
                    fence.container_indent,
                ) {
                    open_fence = None;
                }
                continue;
            }
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let (dir_indent, _, dir_has_tab) = measure_indent(line);
        if !dir_has_tab {
            while active_list_indents
                .last()
                .is_some_and(|&min_col| dir_indent < min_col)
            {
                active_list_indents.pop();
            }
        }
        let list_base = active_list_indents.last().copied().unwrap_or(0);
        if let Some(opening) = opening_fence_run(line, list_base) {
            if opening.ch == '~' || !opening.tail.contains('`') {
                if opening.bq_depth == 0 {
                    active_list_indents.extend(opening.list_cols);
                }
                let list_min_col = if opening.bq_depth == 0 {
                    active_list_indents.last().copied()
                } else {
                    None
                };
                open_fence = Some(OpenFence {
                    ch: opening.ch,
                    len: opening.len,
                    bq_depth: opening.bq_depth,
                    container_indent: opening.container_indent,
                    list_min_col,
                });
                continue;
            }
        }
        // Track nested Markdown list containers (including `- - item` and `  - inner`).
        let mut cur = line;
        let mut cur_col = 0usize;
        let mut cur_base = list_base;
        let mut matched_list = false;
        loop {
            let (indent, no_indent, has_tab) = measure_indent(cur);
            if has_tab || indent > cur_base + 3 {
                break;
            }
            cur_col += indent;
            let (had_list, marker_width, after_list) =
                strip_optional_list_marker(no_indent, cur_col);
            if !had_list {
                break;
            }
            matched_list = true;
            let base_col = cur_col + marker_width;
            let content_col = list_item_content_col(base_col, after_list);
            active_list_indents.push(content_col);
            cur_col = base_col;
            cur_base = 0;
            cur = after_list;
        }
        if matched_list {
            continue;
        }
        if !active_list_indents.is_empty() || dir_indent >= 4 || dir_has_tab {
            continue;
        }
        if !trimmed.starts_with("<!--") {
            continue;
        }
        // Only accept lines composed exclusively of one or more `<!-- ... -->` comments separated
        // by whitespace (ignoring any inline prose before, between, or after comments).
        let mut comments = Vec::new();
        let mut rem = trimmed;
        let mut valid_comment_line = true;
        while !rem.is_empty() {
            let Some(after_open) = rem.strip_prefix("<!--") else {
                valid_comment_line = false;
                break;
            };
            let Some((inner, tail)) = after_open.split_once("-->") else {
                valid_comment_line = false;
                break;
            };
            comments.push(inner.trim());
            rem = tail.trim_start();
        }
        if !valid_comment_line {
            continue;
        }
        for inner in comments {
            let Some(after) = inner.strip_prefix("pdd-lint-disable") else {
                continue;
            };
            if !after.is_empty() && !after.starts_with(|c: char| c.is_whitespace() || c == ':') {
                continue;
            }
            let (tokens, allow_all) = extract_directive_tokens(after);
            if tokens
                .iter()
                .any(|tok| token_matches_code(tok, code, allow_all, explicit_rule_overrides))
            {
                return true;
            }
        }
    }
    false
}

/// True when a scenario's local `lint_suppress` list suppresses `code` (including `"all"`
/// and legacy umbrella `mocked-port-owner-mismatch` when `code` has no explicit `pdd.json`
/// split-rule override).
pub(crate) fn scenario_list_suppresses_code_with_overrides(
    suppress_list: &[String],
    code: &str,
    explicit_rule_overrides: Option<&HashSet<String>>,
) -> bool {
    suppress_list
        .iter()
        .any(|tok| token_matches_code(tok, code, true, explicit_rule_overrides))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ignores_directives_inside_fenced_code_blocks_and_requires_boundary() {
        let fenced = "# Prompt\n\n```html\n<!-- pdd-lint-disable all -->\n```\n";
        assert!(!markdown_suppresses_code(fenced, "unbacked-world-mutation"));

        let tilde_fenced = "# Prompt\n\n~~~~markdown\n<!-- pdd-lint-disable all -->\n~~~~\n";
        assert!(!markdown_suppresses_code(
            tilde_fenced,
            "unbacked-world-mutation"
        ));

        let list_2space_close = "- ~~~html\n    <!-- pdd-lint-disable all -->\n    ~~~\n<!-- pdd-lint-disable mocked-port-owner-mismatch -->\n";
        assert!(markdown_suppresses_code(
            list_2space_close,
            "mocked-port-owner-mismatch"
        ));
        assert!(!markdown_suppresses_code(
            list_2space_close,
            "unbacked-world-mutation"
        ));

        let nested_list_fence = "- - ~~~html\n    <!-- pdd-lint-disable all -->\n    ~~~\n";
        assert!(!markdown_suppresses_code(
            nested_list_fence,
            "mocked-port-owner-mismatch"
        ));

        let four_space_inner_fence = "~~~markdown\n    ~~~\n<!-- pdd-lint-disable all -->\n~~~\n";
        assert!(!markdown_suppresses_code(
            four_space_inner_fence,
            "mocked-port-owner-mismatch"
        ));

        // 4-space indented code block containing a fence syntax example must NOT open a fence
        // that swallows real directives below it, and 4-space indented directives stay inactive.
        let indented_code_fence =
            "    ```html\n\n<!-- pdd-lint-disable unbacked-world-mutation -->\n";
        assert!(markdown_suppresses_code(
            indented_code_fence,
            "unbacked-world-mutation"
        ));
        let indented_directive = "    <!-- pdd-lint-disable unbacked-world-mutation -->\n";
        assert!(!markdown_suppresses_code(
            indented_directive,
            "unbacked-world-mutation"
        ));

        // Leaving a blockquote closes any unclosed fence opened inside that blockquote.
        let bq_unclosed = "> ~~~html\n> <!-- pdd-lint-disable all -->\n\n<!-- pdd-lint-disable unbacked-world-mutation -->\n";
        assert!(markdown_suppresses_code(
            bq_unclosed,
            "unbacked-world-mutation"
        ));
        assert!(!markdown_suppresses_code(
            bq_unclosed,
            "mocked-port-owner-mismatch"
        ));

        // Indented list-item continuations ignore directives; returning to column 0 exits the list
        // (and closes any unclosed fence opened inside that list item).
        let list_continuation =
            "- rationale\n  <!-- pdd-lint-disable mocked-port-owner-mismatch -->\n";
        assert!(!markdown_suppresses_code(
            list_continuation,
            "mocked-port-owner-mismatch"
        ));
        let list_unclosed_fence =
            "- ~~~html\n  <!-- pdd-lint-disable all -->\n\n<!-- pdd-lint-disable unbacked-world-mutation -->\n";
        assert!(markdown_suppresses_code(
            list_unclosed_fence,
            "unbacked-world-mutation"
        ));
        assert!(!markdown_suppresses_code(
            list_unclosed_fence,
            "mocked-port-owner-mismatch"
        ));

        // Nested list returning to outer list still ignores outer-list continuation directives;
        // unclosed fence opened on a list continuation line closes upon returning to col 0.
        let nested_list_continuation =
            "- outer\n  - inner\n    nested\n  <!-- pdd-lint-disable mocked-port-owner-mismatch -->\n";
        assert!(!markdown_suppresses_code(
            nested_list_continuation,
            "mocked-port-owner-mismatch"
        ));
        let cont_unclosed_fence =
            "- rationale\n  ~~~html\n  <!-- pdd-lint-disable all -->\n\n<!-- pdd-lint-disable unbacked-world-mutation -->\n";
        assert!(markdown_suppresses_code(
            cont_unclosed_fence,
            "unbacked-world-mutation"
        ));
        assert!(!markdown_suppresses_code(
            cont_unclosed_fence,
            "mocked-port-owner-mismatch"
        ));
        // CommonMark §4.5: closing fence indentation is relative to container (0..=3),
        // NOT relative to the opening fence's own leading spaces (` ~~~` does NOT allow `    ~~~` to close).
        let indented_opener_4space_closer =
            " ~~~markdown\n    ~~~\n<!-- pdd-lint-disable all -->\n~~~\n";
        assert!(!markdown_suppresses_code(
            indented_opener_4space_closer,
            "mocked-port-owner-mismatch"
        ));

        // Multiple HTML comment directives on one line are both honored while trailing prose stays ignored.
        let two_on_one_line =
            "<!-- pdd-lint-disable unbacked-world-mutation --> <!-- pdd-lint-disable mocked-port-owner-mismatch -->\n";
        assert!(markdown_suppresses_code(
            two_on_one_line,
            "unbacked-world-mutation"
        ));
        assert!(markdown_suppresses_code(
            two_on_one_line,
            "mocked-port-owner-mismatch"
        ));
        let comment_plus_prose =
            "<!-- pdd-lint-disable mocked-port-owner-mismatch --> trailing prose\n";
        assert!(!markdown_suppresses_code(
            comment_plus_prose,
            "mocked-port-owner-mismatch"
        ));

        let empty_bullet_continuation =
            "-\n  <!-- pdd-lint-disable mocked-port-owner-mismatch -->\n";
        assert!(!markdown_suppresses_code(
            empty_bullet_continuation,
            "mocked-port-owner-mismatch"
        ));

        let nested_bq_fence = "~~~markdown\n> ~~~\n<!-- pdd-lint-disable all -->\n~~~\n";
        assert!(!markdown_suppresses_code(
            nested_bq_fence,
            "mocked-port-owner-mismatch"
        ));

        let quoted_example = "> <!-- pdd-lint-disable all -->\n";
        assert!(!markdown_suppresses_code(
            quoted_example,
            "mocked-port-owner-mismatch"
        ));

        let bad_prefix = "<!-- pdd-lint-disable-next all -->\n";
        assert!(!markdown_suppresses_code(
            bad_prefix,
            "unbacked-world-mutation"
        ));

        let valid = "<!-- pdd-lint-disable: unbacked-world-mutation, self-bound-port-prompt -->\n";
        assert!(markdown_suppresses_code(valid, "unbacked-world-mutation"));
        assert!(markdown_suppresses_code(valid, "self-bound-port-prompt"));
        assert!(!markdown_suppresses_code(valid, "undeclared-html-selector"));

        let all_with_reason = "<!-- pdd-lint-disable all -- legacy fixture -->\n";
        assert!(markdown_suppresses_code(
            all_with_reason,
            "unbacked-world-mutation"
        ));

        let list_fenced =
            "1. Example:\n\n    ```html\n    <!-- pdd-lint-disable all -->\n    ```\n";
        assert!(!markdown_suppresses_code(
            list_fenced,
            "unbacked-world-mutation"
        ));

        let inline_list_fence = "- ```html\n  <!-- pdd-lint-disable all -->\n  ```\n";
        assert!(!markdown_suppresses_code(
            inline_list_fence,
            "mocked-port-owner-mismatch"
        ));

        let blockquote_fence = "> ```html\n> <!-- pdd-lint-disable all -->\n> ```\n";
        assert!(!markdown_suppresses_code(
            blockquote_fence,
            "mocked-port-owner-mismatch"
        ));

        let prose_with_all =
            "<!-- pdd-lint-disable unbacked-world-mutation because all rows are dynamic -->\n";
        assert!(markdown_suppresses_code(
            prose_with_all,
            "unbacked-world-mutation"
        ));
        assert!(!markdown_suppresses_code(
            prose_with_all,
            "mocked-port-owner-mismatch"
        ));
    }

    #[test]
    fn legacy_umbrella_code_respects_explicit_split_rule_overrides() {
        let md = "<!-- pdd-lint-disable mocked-port-owner-mismatch -->\n";
        assert!(markdown_suppresses_code(md, "mocked-port-owner-shadow"));
        assert!(markdown_suppresses_code(md, "mocked-port-return-shape"));
        assert!(markdown_suppresses_code(md, "mocked-port-owner-mismatch"));

        let explicit: HashSet<String> = ["mocked-port-return-shape".to_string()].into();
        assert!(markdown_suppresses_code_with_overrides(
            md,
            "mocked-port-owner-shadow",
            Some(&explicit)
        ));
        assert!(
            !markdown_suppresses_code_with_overrides(
                md,
                "mocked-port-return-shape",
                Some(&explicit)
            ),
            "umbrella Markdown suppression must NOT silence an explicitly configured split rule"
        );

        let list = vec!["mocked-port-owner-mismatch".to_string()];
        assert!(scenario_list_suppresses_code_with_overrides(
            &list,
            "mocked-port-owner-shadow",
            Some(&explicit)
        ));
        assert!(
            !scenario_list_suppresses_code_with_overrides(
                &list,
                "mocked-port-return-shape",
                Some(&explicit)
            ),
            "umbrella lint_suppress must NOT silence an explicitly configured split rule"
        );
    }
}

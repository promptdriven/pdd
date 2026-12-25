// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Shared Markdown directive parser for `<!-- pdd-lint-disable <code> -->`.
//!
//! Tracks fenced code blocks (` ``` ` and `~~~`) — including fences nested under
//! list markers (`- ``` `, `1. ``` `) and blockquotes (`> ``` `) — so documentation
//! examples inside code fences never suppress real lint diagnostics, requires an
//! explicit delimiter after `pdd-lint-disable`, ignores trailing prose comments, and
//! respects explicit split-rule overrides configured in `pdd.json`.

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

/// Strip leading indentation, blockquote markers (`>`), and a single Markdown list
/// marker (`- `, `* `, `+ `, `1. `, `1) `) so fenced code blocks opened on list or
/// blockquote lines are recognized cleanly.
fn strip_container_prefixes(mut line: &str) -> &str {
    loop {
        line = line.trim_start_matches([' ', '\t']);
        if let Some(rest) = line.strip_prefix('>') {
            line = rest;
            continue;
        }
        break;
    }
    let bytes = line.as_bytes();
    if bytes.len() >= 2
        && matches!(bytes[0], b'-' | b'*' | b'+')
        && matches!(bytes[1], b' ' | b'\t')
    {
        return line[2..].trim_start_matches([' ', '\t']);
    }
    let digits = bytes.iter().take_while(|b| b.is_ascii_digit()).count();
    if digits > 0
        && digits <= 9
        && bytes.len() > digits + 1
        && matches!(bytes[digits], b'.' | b')')
        && matches!(bytes[digits + 1], b' ' | b'\t')
    {
        return line[digits + 2..].trim_start_matches([' ', '\t']);
    }
    line
}

/// Detect an opening or closing Markdown code fence (` ``` ` or `~~~`), including
/// fences indented 4+ spaces or opened on list-marker / blockquote lines.
fn fence_run(line: &str) -> Option<(char, usize, &str)> {
    let rest = strip_container_prefixes(line);
    let first = rest.chars().next()?;
    if first != '`' && first != '~' {
        return None;
    }
    let len = rest.chars().take_while(|&c| c == first).count();
    if len < 3 {
        return None;
    }
    Some((first, len, &rest[len..]))
}

/// Extract valid rule-code tokens from a `pdd-lint-disable ...` payload, stopping before
/// prose separators (`--`, `—`, `(`, `;`) and accepting `"all"` ONLY when it is the sole
/// token so prose comments like `<!-- pdd-lint-disable foo-bar because all rows vary -->`
/// can never accidentally activate `"all"`.
fn extract_directive_tokens(after: &str) -> Vec<&str> {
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
    if raw_tokens.len() == 1 && raw_tokens[0].eq_ignore_ascii_case("all") {
        return raw_tokens;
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
    out
}

/// True when `markdown_text` contains an inline HTML comment directive
/// `<!-- pdd-lint-disable <code> -->` outside fenced code blocks.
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
    let mut open_fence: Option<(char, usize)> = None;
    for raw_line in markdown_text.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some((fch, flen)) = open_fence {
            if let Some((c, l, tail)) = fence_run(line) {
                if c == fch && l >= flen && tail.trim().is_empty() {
                    open_fence = None;
                }
            }
            continue;
        }
        if let Some((c, l, tail)) = fence_run(line) {
            if c == '~' || !tail.contains('`') {
                open_fence = Some((c, l));
                continue;
            }
        }
        let trimmed = strip_container_prefixes(line).trim();
        let Some(rest) = trimmed.strip_prefix("<!--") else {
            continue;
        };
        let Some(inner) = rest.strip_suffix("-->") else {
            continue;
        };
        let inner = inner.trim();
        let Some(after) = inner.strip_prefix("pdd-lint-disable") else {
            continue;
        };
        if !after.is_empty() && !after.starts_with(|c: char| c.is_whitespace() || c == ':') {
            continue;
        }
        let tokens = extract_directive_tokens(after);
        let allow_all = tokens.len() == 1 && tokens[0].eq_ignore_ascii_case("all");
        if tokens
            .iter()
            .any(|tok| token_matches_code(tok, code, allow_all, explicit_rule_overrides))
        {
            return true;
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

        let bad_prefix = "<!-- pdd-lint-disable-next all -->\n";
        assert!(!markdown_suppresses_code(
            bad_prefix,
            "unbacked-world-mutation"
        ));

        let valid = "<!-- pdd-lint-disable: unbacked-world-mutation, self-bound-port-prompt -->\n";
        assert!(markdown_suppresses_code(valid, "unbacked-world-mutation"));
        assert!(markdown_suppresses_code(valid, "self-bound-port-prompt"));
        assert!(!markdown_suppresses_code(valid, "undeclared-html-selector"));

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

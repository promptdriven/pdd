// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Shared Markdown directive parser for `<!-- pdd-lint-disable <code> -->`.
//!
//! Tracks fenced code blocks (` ``` ` and `~~~`) so documentation examples inside
//! code fences never suppress real lint diagnostics, and requires an explicit
//! delimiter after `pdd-lint-disable`.

use crate::rules::registry::legacy_umbrella_code;

fn token_matches_code(tok: &str, code: &str) -> bool {
    if tok.eq_ignore_ascii_case("all") || tok.eq_ignore_ascii_case(code) {
        return true;
    }
    if let Some(umbrella) = legacy_umbrella_code(code) {
        if tok.eq_ignore_ascii_case(umbrella) {
            return true;
        }
    }
    false
}

/// Detect an opening or closing Markdown code fence (` ``` ` or `~~~`), including
/// fences indented 4+ spaces inside nested list items.
fn fence_run(line: &str) -> Option<(char, usize, &str)> {
    let rest = line.trim_start_matches([' ', '\t']);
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

/// True when `markdown_text` contains an inline HTML comment directive
/// `<!-- pdd-lint-disable <code> -->` outside fenced code blocks.
pub(crate) fn markdown_suppresses_code(markdown_text: &str, code: &str) -> bool {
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
            // CommonMark: backtick info strings cannot contain backticks.
            if c == '~' || !tail.contains('`') {
                open_fence = Some((c, l));
                continue;
            }
        }
        let trimmed = line.trim();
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
        // Require explicit directive boundary (whitespace or `:`), rejecting `pdd-lint-disable-foo`.
        if !after.is_empty() && !after.starts_with(|c: char| c.is_whitespace() || c == ':') {
            continue;
        }
        for tok in after.split(|c: char| c.is_whitespace() || c == ',' || c == ':') {
            if !tok.is_empty() && token_matches_code(tok, code) {
                return true;
            }
        }
    }
    false
}

/// True when a scenario's local `lint_suppress` list suppresses `code` (including `"all"`
/// and legacy umbrella `mocked-port-owner-mismatch` for split Guard 4 rules).
pub(crate) fn scenario_list_suppresses_code(suppress_list: &[String], code: &str) -> bool {
    suppress_list
        .iter()
        .any(|tok| token_matches_code(tok, code))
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
    }

    #[test]
    fn legacy_umbrella_code_suppresses_split_mock_rules() {
        let md = "<!-- pdd-lint-disable mocked-port-owner-mismatch -->\n";
        assert!(markdown_suppresses_code(md, "mocked-port-owner-shadow"));
        assert!(markdown_suppresses_code(md, "mocked-port-return-shape"));
        assert!(markdown_suppresses_code(md, "mocked-port-owner-mismatch"));

        let list = vec!["mocked-port-owner-mismatch".to_string()];
        assert!(scenario_list_suppresses_code(
            &list,
            "mocked-port-owner-shadow"
        ));
        assert!(scenario_list_suppresses_code(
            &list,
            "mocked-port-return-shape"
        ));
    }
}

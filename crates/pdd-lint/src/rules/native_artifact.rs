// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Native-only artifact-path lint: a `kind: native-only` prompt is never
//! executed by the interpreter, so stale repository-relative artifact
//! declarations can drift without an execution failure.
//!
//! This rule checks ONLY exact repository-artifact declarations in
//! `kind: native-only` prompts — zero prose scraping and zero word/extension lists:
//! 1. Frontmatter `owns:` entries (`owns:\n  - docs/source.md` or `owns: [...]`).
//! 2. Non-dependency relative Markdown links (`[label](path)`) to repository
//!    files not already checked by `broken-dependency-link`,
//!    `broken-relative-link`, or `prompt-card-missing` (skipping external URLs,
//!    fragment/root-relative URLs, and `lint.allowed_external_link_prefixes`).

use crate::rules::prompt_rules::{find_exact_case_on_disk, matches_external_link_prefix};
use crate::rules::scope::is_contract_doc_path;
use crate::rules::RawFinding;
use crate::story::is_lintable_story_path;
use pdd_core::discovery::markdown_refs::parse_prompt_frontmatter;
use pdd_core::prompt_meta::{extract_relative_markdown_links, is_native_only_prompt};
use pdd_infra::path::join_posix;
use pdd_infra::redact::format_teaching_detail;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

pub(crate) const NATIVE_ONLY_STALE_PATH: &str = "native-only-stale-path";
const CATEGORY: &str = "prompt artifact";
const SEVERITY: &str = "warn";

fn resolve_repo_path(raw: &str) -> Option<String> {
    let trimmed = raw.trim().trim_end_matches('/');
    if trimmed.is_empty() || trimmed.len() > 1000 || trimmed.starts_with('/') {
        return None;
    }
    let clean = trimmed.strip_prefix("./").unwrap_or(trimmed);
    let resolved = join_posix(".", clean);
    if resolved.is_empty() || resolved == "." || resolved == ".." || resolved.starts_with("../") {
        return None;
    }
    if resolved.starts_with('/') || !pdd_infra::path::is_canonical_repo_path(&resolved) {
        return None;
    }
    Some(resolved)
}

fn is_link_owned_by_prompt_rules(
    prompt_path: &str,
    target_clean: &str,
    target_lower: &str,
    is_canonical: bool,
    is_image: bool,
    in_dependencies: bool,
) -> bool {
    if in_dependencies {
        return true;
    }
    let generated_card = is_canonical
        && is_image
        && target_clean.ends_with(".prompt.svg")
        && (target_clean.starts_with(".pdd/cards/")
            || prompt_path.strip_suffix(".prompt.md") == target_clean.strip_suffix(".prompt.svg"));
    generated_card
        || target_lower.ends_with(".prompt.md")
        || target_lower.ends_with(".ui.svg")
        || is_contract_doc_path(target_lower)
        || is_lintable_story_path(target_lower)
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

/// Unicode case-equivalence key matching Unicode CaseFolding.txt C+F equivalence
/// classes across all 1,114,112 code points (including `ß`/`ẞ`/`ss`, `É`/`é`,
/// `Σ`/`σ`/`ς`, Cherokee, and keeping dotless `ı` U+0131 distinct from `i`)
/// without external crates.
fn case_fold_key(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    for ch in path.chars() {
        if ch == '\u{0131}' {
            out.push('\u{0131}');
        } else {
            for lower in ch.to_lowercase() {
                for upper in lower.to_uppercase() {
                    for folded in upper.to_lowercase() {
                        out.push(folded);
                    }
                }
            }
        }
    }
    out
}

struct RepoIndex<'a> {
    file_set: HashSet<&'a str>,
    lower_file_map: HashMap<String, String>,
    dir_set: HashSet<String>,
    lower_dir_map: HashMap<String, String>,
}

impl<'a> RepoIndex<'a> {
    fn build(all_visible_files: &'a [String]) -> Self {
        let file_set: HashSet<&str> = all_visible_files.iter().map(String::as_str).collect();
        let mut lower_file_map: HashMap<String, String> = HashMap::new();
        let mut dir_set: HashSet<String> = HashSet::new();
        let mut lower_dir_map: HashMap<String, String> = HashMap::new();
        for file in all_visible_files {
            lower_file_map
                .entry(case_fold_key(file))
                .or_insert_with(|| file.clone());
            let mut index = file.find('/');
            while let Some(pos) = index {
                let dir = &file[..pos];
                if dir_set.insert(dir.to_string()) {
                    lower_dir_map
                        .entry(case_fold_key(dir))
                        .or_insert_with(|| dir.to_string());
                }
                index = file[pos + 1..].find('/').map(|next| pos + 1 + next);
            }
        }
        Self {
            file_set,
            lower_file_map,
            dir_set,
            lower_dir_map,
        }
    }

    fn contains(&self, path: &str) -> bool {
        self.file_set.contains(path) || self.dir_set.contains(path)
    }

    fn ci_match(&self, path: &str) -> Option<&str> {
        let lower = case_fold_key(path);
        self.lower_file_map
            .get(&lower)
            .or_else(|| self.lower_dir_map.get(&lower))
            .map(String::as_str)
    }
}

#[allow(clippy::too_many_arguments)]
fn check_declared_path<G>(
    prompt_path: &str,
    line: usize,
    resolved: String,
    canonical: bool,
    index: &RepoIndex<'_>,
    real_root: &Path,
    is_excluded: &G,
    dir_cache: &mut HashMap<PathBuf, Vec<String>>,
    seen: &mut HashSet<(usize, String)>,
    findings: &mut Vec<RawFinding>,
) where
    G: Fn(&str) -> bool,
{
    if resolved.is_empty() || is_excluded(&resolved) || !seen.insert((line, resolved.clone())) {
        return;
    }
    let in_index = canonical && index.contains(&resolved);
    let (exact_on_disk, actual_on_disk) = if canonical {
        find_exact_case_on_disk(real_root, &resolved, dir_cache)
    } else {
        (false, None)
    };
    if in_index && exact_on_disk {
        return;
    }
    let actual_case = actual_on_disk
        .as_deref()
        .filter(|actual| *actual != resolved)
        .or_else(|| {
            canonical
                .then(|| index.ci_match(&resolved))
                .flatten()
                .filter(|actual| *actual != resolved)
        });
    findings.push(stale_path_finding(
        prompt_path,
        line,
        findings.len(),
        &resolved,
        actual_case,
    ));
}

/// Report explicit repository-relative artifact declarations (`owns:` frontmatter
/// entries and relative Markdown links) that no longer resolve in a
/// `kind: native-only` prompt.
///
/// `is_excluded` receives the normalized repository path and covers workspace
/// policy, secret paths and lint ignore patterns.
pub(crate) fn collect_native_only_stale_path_findings<F, G>(
    target_prompts: &[String],
    all_visible_files: &[String],
    real_root: &Path,
    allowed_external_link_prefixes: &[String],
    is_excluded: G,
    mut get_prompt_text: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
    G: Fn(&str) -> bool,
{
    let index = RepoIndex::build(all_visible_files);
    let mut findings = Vec::new();
    let mut dir_cache: HashMap<PathBuf, Vec<String>> = HashMap::new();

    for prompt_path in target_prompts {
        let Some(text) = get_prompt_text(prompt_path) else {
            continue;
        };
        if !is_native_only_prompt(&text) {
            continue;
        }
        let mut seen: HashSet<(usize, String)> = HashSet::new();

        // 1. Frontmatter `owns:` declarations.
        let frontmatter = parse_prompt_frontmatter(&text);
        if frontmatter.error.is_none() {
            for owned in frontmatter.owns {
                let raw = owned.path.trim();
                if raw.is_empty() {
                    continue;
                }
                match resolve_repo_path(raw) {
                    Some(resolved) => check_declared_path(
                        prompt_path,
                        owned.line,
                        resolved,
                        true,
                        &index,
                        real_root,
                        &is_excluded,
                        &mut dir_cache,
                        &mut seen,
                        &mut findings,
                    ),
                    None => check_declared_path(
                        prompt_path,
                        owned.line,
                        raw.to_string(),
                        false,
                        &index,
                        real_root,
                        &is_excluded,
                        &mut dir_cache,
                        &mut seen,
                        &mut findings,
                    ),
                }
            }
        }

        // 2. Non-dependency relative Markdown links to repository files.
        for link in extract_relative_markdown_links(&text, prompt_path) {
            let target_clean = link.target().trim_end_matches('/');
            let target_lower = target_clean.to_ascii_lowercase();
            if is_link_owned_by_prompt_rules(
                prompt_path,
                target_clean,
                &target_lower,
                link.is_canonical(),
                link.is_image(),
                link.in_dependencies(),
            ) {
                continue;
            }
            if matches_external_link_prefix(
                link.raw_target(),
                target_clean,
                allowed_external_link_prefixes,
            ) {
                continue;
            }
            check_declared_path(
                prompt_path,
                link.line(),
                target_clean.to_string(),
                link.is_canonical(),
                &index,
                real_root,
                &is_excluded,
                &mut dir_cache,
                &mut seen,
                &mut findings,
            );
        }
    }

    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_frontmatter_owns_and_markdown_links_but_ignores_own_prose() {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(root.path().join("src")).unwrap();
        std::fs::write(root.path().join("src/provider.py"), "").unwrap();
        let prompt = "prompts/provider.prompt.md".to_string();
        let files = vec!["src/provider.py".to_string(), prompt.clone()];
        let text = "\
---
kind: native-only
reason: Calls a configured HTTPS provider.
owns:
  - src/provider.py
  - src/Provider.py
  - ../outside.rs
---
# Provider adapter

Own `src/gone.rs`, `gone.rs`, and `src/Provider.py` in plain prose.

See [ok](../src/provider.py), [wrong case](../src/Provider.py), and [missing](../src/missing.rs).
";
        let findings = collect_native_only_stale_path_findings(
            &[prompt],
            &files,
            root.path(),
            &[],
            |_| false,
            |_| Some(text.into()),
        );
        let lines: Vec<_> = findings.iter().map(|f| f.line).collect();
        assert_eq!(lines, [6, 7, 13, 13], "{findings:#?}");
        assert!(findings[0].detail.contains("src/provider.py"));
        assert!(findings[1].detail.contains("../outside.rs"));
        assert!(findings[2].detail.contains("src/provider.py"));
        assert!(findings[3].detail.contains("src/missing.rs"));
    }

    #[test]
    fn case_fold_key_handles_full_unicode_equivalents() {
        assert_eq!(
            case_fold_key("Straße.custom"),
            case_fold_key("STRASSE.custom")
        );
        assert_eq!(
            case_fold_key("Straße.custom"),
            case_fold_key("STRAẞE.custom")
        );
        assert_eq!(
            case_fold_key("Équipe.custom"),
            case_fold_key("équipe.custom")
        );
        assert_eq!(case_fold_key("ΟΔΌΣ.custom"), case_fold_key("οδός.custom"));
        assert_eq!(case_fold_key("ΟΔΌΣ.custom"), case_fold_key("οδόσ.custom"));
        assert_ne!(case_fold_key("ı.custom"), case_fold_key("i.custom"));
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
        assert_eq!(resolve_repo_path("docs/"), Some("docs".to_string()));
        assert_eq!(resolve_repo_path("../../etc/passwd"), None);
        assert_eq!(resolve_repo_path("test/../../etc/passwd"), None);
        assert_eq!(resolve_repo_path("/etc/passwd"), None);
        assert_eq!(resolve_repo_path(".git/config"), None);
    }
}

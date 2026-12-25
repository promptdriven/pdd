// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Native-only artifact-path lint: a `kind: native-only` prompt is never
//! executed by the interpreter, so stale repository-relative artifact
//! declarations can drift without an execution failure.
//!
//! This rule checks ONLY explicit, unambiguous repository-artifact declarations
//! in `kind: native-only` prompts — zero prose backtick-scraping and zero
//! English word-list heuristics:
//! 1. Frontmatter `owns:` entries (`owns:\n  - docs/source.md` or `owns: [...]`).
//! 2. Explicit ``Own `path` `` lines outside fenced code blocks and HTML comments.
//! 3. Non-dependency relative Markdown links (`[label](path)`) to repository
//!    files not already checked by `broken-dependency-link`,
//!    `broken-relative-link`, or `prompt-card-missing` (skipping external URLs,
//!    fragment/root-relative URLs, and `lint.allowed_external_link_prefixes`).

use crate::rules::prompt_rules::{find_exact_case_on_disk, matches_external_link_prefix};
use crate::rules::scope::is_contract_doc_path;
use crate::rules::RawFinding;
use crate::story::is_lintable_story_path;
use pdd_core::discovery::markdown_refs::parse_prompt_frontmatter;
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, is_native_only_prompt, scan_markdown_lines_and_fences,
    strip_prompt_metadata_preserving_lines,
};
use pdd_infra::path::join_posix;
use pdd_infra::redact::format_teaching_detail;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

pub(crate) const NATIVE_ONLY_STALE_PATH: &str = "native-only-stale-path";
const CATEGORY: &str = "prompt artifact";
const SEVERITY: &str = "warn";

/// All ASCII shell, glob, and RFC 3986 reserved URL punctuation (every ASCII
/// punctuation character except `-`, `.`, `_`, `/`, and stripped `#`) that
/// rejects non-indexed `Own`-line path candidates (indexed visible artifacts
/// are checked before this filter).
const NON_PATH_CHARS: &[char] = &[
    '*', '?', '!', '[', ']', '{', '}', '<', '>', '|', '\'', '"', '`', '$', '%', '~', '\\', '=',
    '&', ';', '^', '(', ')', ':', '@', ',', '+',
];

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

fn is_own_declaration_line(trimmed: &str) -> bool {
    let subject = trimmed.trim_start_matches(['-', '*', '+']).trim_start();
    subject.starts_with("Own ") || subject.starts_with("Own:")
}

fn is_clean_path_segment(seg: &str) -> bool {
    !seg.chars()
        .any(|c| c.is_whitespace() || NON_PATH_CHARS.contains(&c))
}

fn is_indexed_child_path_segment(seg: &str) -> bool {
    !seg.chars()
        .any(|c| c.is_whitespace() || (NON_PATH_CHARS.contains(&c) && !matches!(c, '+' | '@')))
}

fn has_uri_scheme(raw: &str) -> bool {
    let Some((scheme, _rest)) = raw.split_once(':') else {
        return false;
    };
    let mut chars = scheme.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
}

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

    fn ci_has_dir(&self, path: &str) -> bool {
        self.lower_dir_map.contains_key(&case_fold_key(path))
    }

    /// Resolve an `Own`-line inline-code span to a canonical repo-relative path,
    /// skipping RFC 3986 URI schemes (`https://...`, `file:/...`, `mailto:...`)
    /// and `..` traversals that would cancel a non-indexed segment containing
    /// whitespace or shell/URL/glob punctuation (`date;tools/../src/Provider.py`,
    /// `127.0.0.1:8080/../src/Provider.py`), while preserving legitimate `..`
    /// traversals through indexed punctuated directories (`src/R&D/../Provider.py`).
    fn resolve_own_span_path(&self, raw: &str) -> Option<String> {
        let trimmed = raw.trim().trim_end_matches('/');
        if trimmed.is_empty()
            || trimmed.len() > 1000
            || trimmed.starts_with('/')
            || has_uri_scheme(trimmed)
        {
            return None;
        }
        let mut stack: Vec<&str> = Vec::new();
        for seg in trimmed.split('/') {
            match seg {
                "" | "." => {}
                ".." => {
                    let needs_dir_check = !is_clean_path_segment(stack.last()?);
                    if needs_dir_check && !self.ci_has_dir(&stack.join("/")) {
                        return None;
                    }
                    stack.pop();
                }
                other => stack.push(other),
            }
        }
        resolve_repo_path(trimmed)
    }

    /// True when every segment of `resolved` is clean, except directory
    /// segments whose prefix matches an indexed visible directory (so deleted
    /// ordinary files inside `app/@modal/` or `src/R&D/` still warn) or
    /// segments whose only extra punctuation is `+`/`@` beneath any existing
    /// indexed ancestor directory (preserving deleted files and removed
    /// subfolders such as `src/routes/about/+page.svelte`,
    /// `app/dashboard/@team/page.tsx`, `assets/icons/logo@2x.png`, and
    /// `src/@types/global.d.ts` while keeping unindexed `@scope/provider`,
    /// `image/svg+xml`, and `app/@modal/foo?bar=1` skipped).
    fn has_valid_own_path_segments(&self, resolved: &str) -> bool {
        let mut prefix = String::with_capacity(resolved.len());
        let mut has_indexed_ancestor = false;
        let mut parts = resolved.split('/').peekable();
        while let Some(seg) = parts.next() {
            if !prefix.is_empty() {
                prefix.push('/');
            }
            prefix.push_str(seg);
            let is_dir = parts.peek().is_some();
            let indexed_dir = is_dir && self.ci_has_dir(&prefix);
            if !is_clean_path_segment(seg) {
                let indexed_descendant = has_indexed_ancestor && is_indexed_child_path_segment(seg);
                if !indexed_dir && !indexed_descendant {
                    return false;
                }
            }
            if indexed_dir {
                has_indexed_ancestor = true;
            }
        }
        true
    }

    fn is_own_span_path_candidate(&self, raw_path: &str, resolved: &str) -> bool {
        // Check normalized visible workspace artifacts first regardless of case or
        // punctuation (such as `R&D.custom` cited as `r&d.custom` or `./r&d.custom`).
        if self.ci_match(resolved).is_some() {
            return true;
        }
        if !self.has_valid_own_path_segments(resolved) {
            return false;
        }
        // A bare dot also occurs in versions, hostnames and qualified names.
        // Keep arbitrary suffixes for explicit relative paths (check `raw_path`
        // so `./gone.custom` keeps its leading slash marker after normalization).
        if raw_path.contains('/') {
            return true;
        }
        // Bare leading-dot tokens not in the workspace index (such as `.app`,
        // `.prompt.md`, `.ui.svg`, `.d.ts`) are extension literals, not repo files.
        if raw_path.starts_with('.') {
            return false;
        }
        const MANIFEST_PREFIXES: &[&str] =
            &["Dockerfile.", "Caddyfile.", "Containerfile.", "Makefile."];
        if MANIFEST_PREFIXES.iter().any(|prefix| {
            raw_path
                .strip_prefix(prefix)
                .is_some_and(|rest| !rest.is_empty())
        }) {
            return true;
        }
        let Some(ext) = Path::new(raw_path).extension().and_then(|e| e.to_str()) else {
            return false;
        };
        // Match recognized lowercase file extensions exactly so uppercase or
        // mixed-case dotted symbols (`threading.Lock`, `pkg.JSON`) are skipped
        // while existing mixed-case repo files are still caught via `ci_match`.
        const FILE_EXTENSIONS: &[&str] = &[
            "astro",
            "bash",
            "bat",
            "c",
            "cabal",
            "cc",
            "cfg",
            "cjs",
            "cmake",
            "cmd",
            "conf",
            "cpp",
            "cs",
            "csproj",
            "css",
            "csv",
            "cts",
            "cxx",
            "dart",
            "erl",
            "ex",
            "exs",
            "fish",
            "fsproj",
            "gemspec",
            "gif",
            "go",
            "gql",
            "gradle",
            "graphql",
            "h",
            "hcl",
            "hh",
            "hpp",
            "htm",
            "html",
            "hxx",
            "ico",
            "ini",
            "java",
            "jpeg",
            "jpg",
            "js",
            "json",
            "jsonc",
            "jsx",
            "kt",
            "kts",
            "less",
            "lock",
            "lua",
            "markdown",
            "md",
            "mdx",
            "mjs",
            "mk",
            "mod",
            "mts",
            "nix",
            "pdf",
            "php",
            "plist",
            "png",
            "podspec",
            "prisma",
            "properties",
            "proto",
            "ps1",
            "py",
            "pyi",
            "pyw",
            "rb",
            "rs",
            "sass",
            "sbt",
            "scala",
            "scss",
            "service",
            "sh",
            "sln",
            "sql",
            "sum",
            "svelte",
            "svg",
            "swift",
            "tex",
            "tf",
            "timer",
            "toml",
            "ts",
            "tsx",
            "txt",
            "vue",
            "wasm",
            "webp",
            "xml",
            "yaml",
            "yml",
            "zig",
            "zsh",
        ];
        FILE_EXTENSIONS.contains(&ext)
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

/// Report explicit repository-relative artifact declarations that no longer
/// resolve in a `kind: native-only` prompt.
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

        // 2. Explicit `Own <path>` lines outside fenced code blocks and comments.
        let cleaned = strip_prompt_metadata_preserving_lines(&text);
        let scan = scan_markdown_lines_and_fences(&cleaned);
        for item in scan.prose_lines() {
            let raw = item.text();
            if !raw.contains('`') || !is_own_declaration_line(raw.trim_start()) {
                continue;
            }
            for (start, end) in inline_code_spans(raw) {
                let span = raw[start..end].trim();
                let (path, has_fragment) = match span.split_once('#') {
                    Some((prefix, _)) => (prefix.trim(), true),
                    None => (span, false),
                };
                if has_fragment && !path.contains('/') && !path.contains('.') {
                    continue;
                }
                let Some(resolved) = index.resolve_own_span_path(path) else {
                    continue;
                };
                if !index.is_own_span_path_candidate(path, &resolved) {
                    continue;
                }
                check_declared_path(
                    prompt_path,
                    item.line_no(),
                    resolved,
                    true,
                    &index,
                    real_root,
                    &is_excluded,
                    &mut dir_cache,
                    &mut seen,
                    &mut findings,
                );
            }
        }

        // 3. Non-dependency relative Markdown links to repository files.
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
    fn own_declaration_line_matches_plain_and_bulleted_forms() {
        assert!(is_own_declaration_line("Own `src/host.rs`."));
        assert!(is_own_declaration_line("- Own `src/host.rs`."));
        assert!(is_own_declaration_line("* Own only `src/host.rs`."));
        assert!(is_own_declaration_line("Own: `src/host.rs`."));
        assert!(!is_own_declaration_line("- Missing: `src/gone.rs`."));
        assert!(!is_own_declaration_line(
            "| `docs/source.md` | `./docs/page.html` |"
        ));
    }

    #[test]
    fn own_prose_checks_repository_references_and_keeps_frontmatter_strict() {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(root.path().join("src/R&D")).unwrap();
        std::fs::create_dir_all(root.path().join("app/@modal")).unwrap();
        std::fs::create_dir_all(root.path().join("server")).unwrap();
        std::fs::create_dir_all(root.path().join("src/routes")).unwrap();
        std::fs::create_dir_all(root.path().join("assets")).unwrap();
        std::fs::write(root.path().join("src/provider.py"), "").unwrap();
        std::fs::write(root.path().join("src/R&D/README.md"), "").unwrap();
        std::fs::write(root.path().join("app/@modal/page.tsx"), "").unwrap();
        std::fs::write(root.path().join("app/@modal/other.tsx"), "").unwrap();
        std::fs::write(root.path().join("server/app.rs"), "").unwrap();
        std::fs::write(root.path().join("src/routes/+layout.svelte"), "").unwrap();
        std::fs::write(root.path().join("assets/logo.png"), "").unwrap();
        std::fs::write(root.path().join("Manifest.custom"), "").unwrap();
        std::fs::write(root.path().join(".eslintrc.json"), "{}").unwrap();
        std::fs::write(root.path().join("Équipe.custom"), "").unwrap();
        std::fs::write(root.path().join("Straße.custom"), "").unwrap();
        std::fs::write(root.path().join("R&D.custom"), "").unwrap();
        let prompt = "prompts/provider.prompt.md".to_string();
        let files = [
            prompt.clone(),
            "src/provider.py".into(),
            "src/R&D/README.md".into(),
            "app/@modal/page.tsx".into(),
            "app/@modal/other.tsx".into(),
            "server/app.rs".into(),
            "src/routes/+layout.svelte".into(),
            "assets/logo.png".into(),
            "Manifest.custom".into(),
            ".eslintrc.json".into(),
            "Équipe.custom".into(),
            "Straße.custom".into(),
            "R&D.custom".into(),
        ];
        let text = r#"---
kind: native-only
reason: Calls a configured HTTPS provider.
owns: ../outside.rs
---
# Provider
Own the adapter (`src/provider.py`, `.eslintrc.json`) calling `api.openai.com`, `api.anthropic.com`, `generativelanguage.googleapis.com`, and `https://docs.rs`, `https://docs.rs/../../src/Provider.py`, `file:/tmp/../../src/Provider.py`, `mailto:ops@example.com`, `date;tools/../run.sh`, `date;tools/../src/Provider.py`, `127.0.0.1:8080/../src/Provider.py`, `echo x/../src/Provider.py`, `!src/provider.py`, `!src/../src/Provider.py`, `@scope/provider`, `@scope/../src/Provider.py`, `image/svg+xml`, `src/a.rs,src/b.rs`, `app/@modal/foo?bar=1`, `src/R&D/*.rs`, `Server#start()` with CLI `0.164.0`, `/etc/service/Caddyfile.mcp`, `../outside.rs`, `.app`, `.prompt.md`, `.ui.svg`, `.d.ts`, `pkg.AdapterRequest`, `pkg.provider_bridge`, `threading.Lock`, `pkg.JSON`, and `socket.socket`.
- Own `src/gone.rs` with `transport.AdapterRequest`.
Own: `gone.rs`, `manifest.custom`, `équipe.custom`, `STRASSE.custom`, `STRAẞE.custom`, `r&d.custom`, `.ESLINTRC.JSON`, `./gone.custom`, `go.mod`, `queue.service`, `logo.png`, `main.tf`, `schema.proto`, `favicon.ico`, and `Dockerfile.prod`.
Own `./r&d.custom` and `docs/../src/Provider.py`.
Own `src/R&D/../Provider.py`, `app/@modal/Page.tsx`, `app/@modal/deleted.tsx`, `src/R&D/gone.rs`, `src/routes/about/+page.svelte`, `app/dashboard/@team/page.tsx`, `assets/icons/logo@2x.png`, and `src/@types/global.d.ts`.
"#;
        let findings = collect_native_only_stale_path_findings(
            &[prompt],
            &files,
            root.path(),
            &[],
            |_| false,
            |_| Some(text.into()),
        );
        let lines: Vec<_> = findings.iter().map(|f| f.line).collect();
        assert_eq!(
            lines,
            [
                4, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11,
                11, 11
            ]
        );
        for (finding, expected) in findings.iter().zip([
            "../outside.rs",
            "src/gone.rs",
            "gone.rs",
            "Manifest.custom",
            "Équipe.custom",
            "Straße.custom",
            "Straße.custom",
            "R&D.custom",
            ".eslintrc.json",
            "gone.custom",
            "go.mod",
            "queue.service",
            "logo.png",
            "main.tf",
            "schema.proto",
            "favicon.ico",
            "Dockerfile.prod",
            "R&D.custom",
            "src/provider.py",
            "src/provider.py",
            "app/@modal/page.tsx",
            "app/@modal/deleted.tsx",
            "src/R&D/gone.rs",
            "src/routes/about/+page.svelte",
            "app/dashboard/@team/page.tsx",
            "assets/icons/logo@2x.png",
            "src/@types/global.d.ts",
        ]) {
            assert!(finding.detail.contains(expected), "{}", finding.detail);
        }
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
        let indexed = [
            "src/provider.py".to_string(),
            "src/R&D/README.md".to_string(),
        ];
        let index = RepoIndex::build(&indexed);
        assert_eq!(
            index.resolve_own_span_path("https://docs.rs/../../src/Provider.py"),
            None
        );
        assert_eq!(
            index.resolve_own_span_path("file:/tmp/../../src/Provider.py"),
            None
        );
        assert_eq!(index.resolve_own_span_path("mailto:ops@example.com"), None);
        assert_eq!(
            index.resolve_own_span_path("date;tools/../src/Provider.py"),
            None
        );
        assert_eq!(
            index.resolve_own_span_path("127.0.0.1:8080/../src/Provider.py"),
            None
        );
        assert_eq!(
            index.resolve_own_span_path("echo x/../src/Provider.py"),
            None
        );
        assert_eq!(index.resolve_own_span_path("!src/../src/Provider.py"), None);
        assert_eq!(
            index.resolve_own_span_path("@scope/../src/Provider.py"),
            None
        );
        assert_eq!(
            index.resolve_own_span_path("docs/../r&d.custom"),
            Some("r&d.custom".to_string())
        );
        assert_eq!(
            index.resolve_own_span_path("docs/../src/Provider.py"),
            Some("src/Provider.py".to_string())
        );
        assert_eq!(
            index.resolve_own_span_path("src/R&D/../Provider.py"),
            Some("src/Provider.py".to_string())
        );
        assert_eq!(
            index.resolve_own_span_path("src/r&d/../Provider.py"),
            Some("src/Provider.py".to_string())
        );
        let oversized = format!("{}/Provider.py", "a/..".repeat(300));
        assert_eq!(index.resolve_own_span_path(&oversized), None);
    }
}

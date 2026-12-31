// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

//! Safe, deterministic mechanical auto-fixes for offline `pdd lint` and `pdd lint --fix`.
//!
//! Strictly fail-closed: default local `pdd lint` (`explicit_fix: false`) applies only
//! zero-semantic-risk fixes (missing/stale prompt cards via `pdd-draw` honoring
//! `SparseCardFilter`, trailing newlines preserving LF/CRLF, and unambiguous relative
//! link path/case normalization when `unique_case_match` finds a single exact file).
//! Explicit `--fix` (`explicit_fix: true`) additionally inserts missing `product/design.md`
//! dependency links on UI screen prompts, rewrites unambiguous repo-root links, and applies
//! strictly deterministic formatting-preserving JSON repairs on targeted scenario files
//! (missing leading `/` on unambiguous `initial_world.set` seed pointers, bare timestamp/epoch
//! `initial_world.clock` wrapping into `{"now": value}`, and unambiguous `selector-tag-conflict`
//! tag substitution when the step's entry screen prompt declares exactly one tag for `#id`).
//! Never weakens lint rules or touches Stories, contracts, `pdd.json`, or source code.

use crate::rules::config::LintPolicy;
use crate::rules::diff_spotlight::find_conflict_markers;
use crate::rules::prompt_rules::{find_exact_case_on_disk, relative_posix_path};
use crate::rules::scenario_compile_lint::{
    extract_declared_html_id_tags, extract_simple_html_tag_and_id, resolve_initial_world,
    DeclaredHtmlIdTags,
};
use crate::rules::scope::is_fixture_dir;
use crate::rules::SparseCardFilter;
use crate::story::is_candidate_scenario_json;
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, scan_markdown_lines_and_fences,
    strip_frontmatter_preserving_lines,
};
use pdd_core::scenario::{is_valid_clock_instant, is_valid_rfc6901_pointer};
use pdd_core::workspace::WorkspacePolicy;
use pdd_draw::{draw_paths_in, CardStatus, DrawOptions};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::{is_canonical_repo_path, is_secret_path, join_posix, posix_dirname};
use regex::Regex;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

static TMP_FIX_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct LintFixApplied {
    pub path: String,
    pub code: String,
    pub description: String,
}

impl LintFixApplied {
    pub fn new(
        path: impl Into<String>,
        code: impl Into<String>,
        description: impl Into<String>,
    ) -> Self {
        Self {
            path: path.into(),
            code: code.into(),
            description: description.into(),
        }
    }
}

struct RepoIndex<'a> {
    root: &'a Path,
    file_set: HashSet<&'a str>,
    dir_set: HashSet<String>,
    /// Maps lowercase repo path to `Some(exact)` when unique, `None` when ambiguous.
    unique_lower_files: HashMap<String, Option<String>>,
    dir_cache: HashMap<PathBuf, Vec<String>>,
    design_doc_available: bool,
}

impl<'a> RepoIndex<'a> {
    fn build(
        root: &'a Path,
        visible_files: &'a [String],
        workspace_policy: &WorkspacePolicy,
    ) -> Self {
        let mut file_set: HashSet<&'a str> = HashSet::new();
        let mut dir_set: HashSet<String> = HashSet::new();
        let mut unique_lower_files: HashMap<String, Option<String>> = HashMap::new();

        for file in visible_files {
            if !is_canonical_repo_path(file)
                || is_secret_path(file)
                || !workspace_policy.allows(file)
            {
                continue;
            }
            file_set.insert(file.as_str());
            let lower = file.to_ascii_lowercase();
            unique_lower_files
                .entry(lower)
                .and_modify(|slot| {
                    if slot.as_deref() != Some(file.as_str()) {
                        *slot = None;
                    }
                })
                .or_insert_with(|| Some(file.clone()));

            let bytes = file.as_bytes();
            for (i, &b) in bytes.iter().enumerate() {
                if b == b'/' && i > 0 {
                    dir_set.insert(file[..i].to_string());
                }
            }
        }

        let design_doc_available = file_set.contains("product/design.md")
            && workspace_policy.allows("product/design.md")
            && is_regular_non_symlink(root, "product/design.md");

        Self {
            root,
            file_set,
            dir_set,
            unique_lower_files,
            dir_cache: HashMap::new(),
            design_doc_available,
        }
    }

    fn exact_on_disk(&mut self, rel: &str) -> bool {
        find_exact_case_on_disk(self.root, rel, &mut self.dir_cache).0
    }

    fn unique_case_match(&mut self, target_clean: &str) -> Option<String> {
        let lower = target_clean.to_ascii_lowercase();
        if let Some(Some(candidate)) = self.unique_lower_files.get(&lower).cloned() {
            if candidate != target_clean && self.exact_on_disk(&candidate) {
                return Some(candidate);
            }
        }
        // On case-insensitive filesystems, Git index may still carry the old case while disk has actual case.
        let (exact, disk_actual) =
            find_exact_case_on_disk(self.root, target_clean, &mut self.dir_cache);
        if !exact {
            if let Some(actual) = disk_actual {
                if actual != target_clean
                    && self
                        .unique_lower_files
                        .get(&lower)
                        .is_some_and(Option::is_some)
                {
                    return Some(actual);
                }
            }
        }
        None
    }

    fn has_design_doc(&self) -> bool {
        self.design_doc_available
    }

    fn resolve_safe_link_fix(
        &mut self,
        prompt_path: &str,
        prompt_dir: &str,
        raw_path: &str,
        explicit_fix: bool,
    ) -> Option<(String, &'static str, String)> {
        let slashed = raw_path.replace('\\', "/");
        let resolved = join_posix(prompt_dir, &slashed);
        let resolved_clean = resolved.trim_end_matches('/');
        if resolved_clean.is_empty() || resolved_clean == prompt_path {
            return None;
        }

        // 1. Existing exact-case target with redundant `./`, `/./`, `/.`, or `\` syntax.
        if is_canonical_repo_path(resolved_clean)
            && self.file_set.contains(resolved_clean)
            && self.exact_on_disk(resolved_clean)
        {
            let needs_norm = raw_path.starts_with("./")
                || raw_path.contains("/./")
                || raw_path.ends_with("/.")
                || raw_path.contains('\\');
            if needs_norm {
                let new_rel = relative_posix_path(prompt_path, resolved_clean);
                if new_rel != raw_path && join_posix(prompt_dir, &new_rel) == resolved_clean {
                    return Some((
                        new_rel.clone(),
                        "link-path-normalize",
                        format!("Normalized relative link \"{raw_path}\" to \"{new_rel}\""),
                    ));
                }
            }
            return None;
        }

        // 2. Unambiguous exact-case mismatch for a relative path pointing to an existing repo file.
        if is_canonical_repo_path(resolved_clean) && !self.dir_set.contains(resolved_clean) {
            if let Some(actual) = self.unique_case_match(resolved_clean) {
                let new_rel = relative_posix_path(prompt_path, &actual);
                if new_rel != raw_path && join_posix(prompt_dir, &new_rel) == actual {
                    return Some((
                        new_rel.clone(),
                        "link-case-fix",
                        format!("Fixed link letter case \"{raw_path}\" to \"{new_rel}\""),
                    ));
                }
            }
        }

        // 3. Unambiguous repo-root-relative link (e.g., `contracts/orders.md` from inside `prompts/`).
        // Kept behind explicit `--fix` only so default local `pdd lint` stays zero-semantic-risk.
        if explicit_fix
            && !self.file_set.contains(resolved_clean)
            && !self.dir_set.contains(resolved_clean)
        {
            let root_candidate = slashed
                .strip_prefix("./")
                .unwrap_or(&slashed)
                .trim_end_matches('/');
            if root_candidate.contains('/')
                && is_canonical_repo_path(root_candidate)
                && root_candidate != prompt_path
            {
                let actual_root_file = if self.file_set.contains(root_candidate)
                    && self.exact_on_disk(root_candidate)
                {
                    Some(root_candidate.to_string())
                } else {
                    self.unique_case_match(root_candidate)
                };
                if let Some(actual) = actual_root_file {
                    let new_rel = relative_posix_path(prompt_path, &actual);
                    if new_rel != raw_path && join_posix(prompt_dir, &new_rel) == actual {
                        return Some((
                            new_rel.clone(),
                            "relative-link-fix",
                            format!("Rewrote repo-root link \"{raw_path}\" to \"{new_rel}\""),
                        ));
                    }
                }
            }
        }

        None
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_safe_lint_fixes(
    root: &Path,
    target_prompts: &[String],
    all_visible_files: &[String],
    lint_policy: &LintPolicy,
    workspace_policy: &WorkspacePolicy,
    sync_prompt_cards: bool,
    sparse_card_filter: &SparseCardFilter,
    explicit_fix: bool,
) -> Result<Vec<LintFixApplied>, String> {
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let mut index = RepoIndex::build(&real_root, all_visible_files, workspace_policy);
    let mut applied: Vec<LintFixApplied> = Vec::new();
    let mut draw_targets: Vec<PathBuf> = Vec::new();

    let sorted_prompts: BTreeSet<&str> = target_prompts.iter().map(String::as_str).collect();
    for prompt_path in sorted_prompts {
        if !prompt_path.ends_with(".prompt.md")
            || !is_canonical_repo_path(prompt_path)
            || is_secret_path(prompt_path)
            || lint_policy.ignores(prompt_path)
            || !workspace_policy.allows(prompt_path)
            || !is_regular_non_symlink(&real_root, prompt_path)
        {
            continue;
        }
        let Some(original) = read_safe_utf8(&real_root, prompt_path, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        if !is_safe_to_edit_markdown(&original, prompt_path) {
            continue;
        }

        let mut working = original.clone();
        let mut prompt_fixes: Vec<LintFixApplied> = Vec::new();

        // 1. Safe deterministic relative link normalization & exact-case fixes
        // (repo-root link rewrites only under explicit `--fix`).
        working = normalize_prompt_links(
            &working,
            prompt_path,
            &mut index,
            explicit_fix,
            &mut prompt_fixes,
        );

        // 2. Missing product/design.md dependency link on UI screen prompts (explicit `--fix` only).
        if explicit_fix && index.has_design_doc() && prompt_path.starts_with("prompts/") {
            if let Some((updated, rel_design)) =
                ensure_ui_design_dependency_link(&working, prompt_path)
            {
                working = updated;
                prompt_fixes.push(LintFixApplied::new(
                    prompt_path,
                    "ui-design-link",
                    format!("Added product/design.md link ({rel_design}) to ## Dependencies"),
                ));
            }
        }

        // 3. Trailing newline normalization on non-empty prompts.
        if !working.is_empty() && !working.ends_with('\n') {
            if working.contains("\r\n") {
                working.push_str("\r\n");
            } else {
                working.push('\n');
            }
            prompt_fixes.push(LintFixApplied::new(
                prompt_path,
                "trailing-newline",
                "Added missing trailing newline",
            ));
        }

        if working != original {
            atomic_write_regular_file(&real_root, prompt_path, &working)?;
            applied.extend(prompt_fixes);
        }

        draw_targets.push(PathBuf::from(prompt_path));
    }

    // 4. Sync missing or stale .pdd/cards/*.prompt.svg cards via pdd-draw AFTER prompt edits.
    // Single-writer rule: scoped slice workers and sparse checkouts excluding `.pdd/cards` never write cards.
    if sync_prompt_cards && !draw_targets.is_empty() {
        let missing_disabled = !explicit_fix
            && (lint_policy.disabled.contains("prompt-card-missing")
                || lint_policy
                    .severities
                    .get("prompt-card-missing")
                    .map(String::as_str)
                    == Some("off"));
        let stale_disabled = !explicit_fix
            && (lint_policy.disabled.contains("prompt-card-stale")
                || lint_policy
                    .severities
                    .get("prompt-card-stale")
                    .map(String::as_str)
                    == Some("off"));
        if !(missing_disabled && stale_disabled) {
            // In default auto-fix mode (`!explicit_fix`), always preview read-only first so clean
            // repos do zero write passes and each pending card is written individually without
            // losing earlier `CardStatus::Written` records if a later target fails to write.
            let needs_preview_filter = !explicit_fix
                || !sparse_card_filter.is_empty()
                || missing_disabled
                || stale_disabled;
            let filtered_targets: Vec<PathBuf> = if !needs_preview_filter {
                draw_targets
            } else {
                let check_opts = DrawOptions {
                    check: true,
                    ..DrawOptions::default()
                };
                let filter_preview = |preview: pdd_draw::DrawReport| -> Vec<PathBuf> {
                    preview
                        .cards
                        .into_iter()
                        .filter_map(|card| {
                            let wants_sync = match card.status {
                                CardStatus::Missing => !missing_disabled,
                                CardStatus::Stale => !stale_disabled,
                                _ => false,
                            };
                            if !wants_sync {
                                return None;
                            }
                            let svg_rel = repo_rel_posix(&real_root, &card.svg_path);
                            if sparse_card_filter.excludes_card(&svg_rel) {
                                None
                            } else {
                                Some(PathBuf::from(repo_rel_posix(&real_root, &card.prompt_path)))
                            }
                        })
                        .collect()
                };
                match draw_paths_in(&real_root, &draw_targets, &check_opts) {
                    Ok(preview) => filter_preview(preview),
                    Err(_) => {
                        // Fail closed on preview errors: retry individually and only write targets
                        // whose card destination is proven eligible and non-excluded.
                        let mut safe_targets = Vec::new();
                        for target in &draw_targets {
                            if let Ok(preview) =
                                draw_paths_in(&real_root, std::slice::from_ref(target), &check_opts)
                            {
                                safe_targets.extend(filter_preview(preview));
                            }
                        }
                        safe_targets
                    }
                }
            };
            if !filtered_targets.is_empty() {
                let record_written =
                    |cards: Vec<pdd_draw::CardReport>, applied: &mut Vec<LintFixApplied>| {
                        for card in cards {
                            if card.status == CardStatus::Written {
                                let svg_rel = repo_rel_posix(&real_root, &card.svg_path);
                                let prompt_rel = repo_rel_posix(&real_root, &card.prompt_path);
                                applied.push(LintFixApplied::new(
                                    svg_rel,
                                    "prompt-card-sync",
                                    format!("Synced prompt card for {prompt_rel}"),
                                ));
                            }
                        }
                    };
                if explicit_fix {
                    let report =
                        draw_paths_in(&real_root, &filtered_targets, &DrawOptions::default())
                            .map_err(|e| e.message)?;
                    record_written(report.cards, &mut applied);
                } else {
                    for target in &filtered_targets {
                        if let Ok(report) = draw_paths_in(
                            &real_root,
                            std::slice::from_ref(target),
                            &DrawOptions::default(),
                        ) {
                            record_written(report.cards, &mut applied);
                        }
                    }
                }
            }
        }
    }

    // 5. Strictly scoped, formatting-preserving scenario JSON repairs (explicit `--fix` only).
    if explicit_fix {
        let sorted_scenarios: BTreeSet<&str> = target_prompts
            .iter()
            .map(String::as_str)
            .filter(|p| is_candidate_scenario_json(p))
            .collect();
        let mut prompt_controls_cache: HashMap<String, Option<DeclaredHtmlIdTags>> = HashMap::new();
        for scenario_path in sorted_scenarios {
            if !is_canonical_repo_path(scenario_path)
                || is_secret_path(scenario_path)
                || lint_policy.ignores(scenario_path)
                || !workspace_policy.allows(scenario_path)
                || !is_regular_non_symlink(&real_root, scenario_path)
            {
                continue;
            }
            let Some(original) = read_safe_utf8(&real_root, scenario_path, DEFAULT_MAX_FILE_BYTES)
            else {
                continue;
            };
            if !find_conflict_markers(&original, scenario_path).is_empty() {
                continue;
            }
            if let Some((updated, scenario_fixes)) = apply_safe_scenario_json_fixes(
                &real_root,
                scenario_path,
                &original,
                &index,
                workspace_policy,
                &mut prompt_controls_cache,
            ) {
                if updated != original && serde_json::from_str::<Value>(&updated).is_ok() {
                    atomic_write_regular_file(&real_root, scenario_path, &updated)?;
                    applied.extend(scenario_fixes);
                }
            }
        }
    }

    applied.sort();
    applied.dedup();
    Ok(applied)
}

#[derive(Debug, Clone)]
struct JsonObjEntry {
    key: String,
    key_span: (usize, usize),
    value: JsonSpanNode,
}

#[derive(Debug, Clone)]
enum JsonSpanNode {
    Object {
        span: (usize, usize),
        entries: Vec<JsonObjEntry>,
    },
    Array {
        span: (usize, usize),
        items: Vec<JsonSpanNode>,
    },
    Str {
        span: (usize, usize),
        decoded: String,
    },
    Scalar {
        span: (usize, usize),
    },
}

impl JsonSpanNode {
    fn span(&self) -> (usize, usize) {
        match self {
            Self::Object { span, .. }
            | Self::Array { span, .. }
            | Self::Str { span, .. }
            | Self::Scalar { span } => *span,
        }
    }

    fn as_object(&self) -> Option<&[JsonObjEntry]> {
        match self {
            Self::Object { entries, .. } => Some(entries),
            _ => None,
        }
    }

    fn as_array(&self) -> Option<&[JsonSpanNode]> {
        match self {
            Self::Array { items, .. } => Some(items),
            _ => None,
        }
    }

    fn get_entry(&self, key: &str) -> Option<&JsonObjEntry> {
        self.as_object()?.iter().find(|e| e.key == key)
    }
}

struct JsonSpanParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonSpanParser<'a> {
    fn new(src: &'a str) -> Self {
        let pos = if src.starts_with('\u{feff}') { 3 } else { 0 };
        Self {
            src,
            bytes: src.as_bytes(),
            pos,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn parse_root(mut self) -> Option<JsonSpanNode> {
        self.skip_ws();
        let node = self.parse_value(0)?;
        self.skip_ws();
        (self.pos == self.bytes.len()).then_some(node)
    }

    fn parse_value(&mut self, depth: usize) -> Option<JsonSpanNode> {
        if depth > 128 {
            return None;
        }
        self.skip_ws();
        let &b = self.bytes.get(self.pos)?;
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => {
                let (span, decoded) = self.parse_string()?;
                Some(JsonSpanNode::Str { span, decoded })
            }
            b't' => self.parse_literal(b"true"),
            b'f' => self.parse_literal(b"false"),
            b'n' => self.parse_literal(b"null"),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => None,
        }
    }

    fn parse_object(&mut self, depth: usize) -> Option<JsonSpanNode> {
        let start = self.pos;
        if self.bytes.get(self.pos) != Some(&b'{') {
            return None;
        }
        self.pos += 1;
        self.skip_ws();
        let mut entries = Vec::new();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Some(JsonSpanNode::Object {
                span: (start, self.pos),
                entries,
            });
        }
        loop {
            self.skip_ws();
            let (key_span, key) = self.parse_string()?;
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return None;
            }
            self.pos += 1;
            let value = self.parse_value(depth)?;
            entries.push(JsonObjEntry {
                key,
                key_span,
                value,
            });
            self.skip_ws();
            match self.bytes.get(self.pos)? {
                b',' => {
                    self.pos += 1;
                }
                b'}' => {
                    self.pos += 1;
                    return Some(JsonSpanNode::Object {
                        span: (start, self.pos),
                        entries,
                    });
                }
                _ => return None,
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Option<JsonSpanNode> {
        let start = self.pos;
        if self.bytes.get(self.pos) != Some(&b'[') {
            return None;
        }
        self.pos += 1;
        self.skip_ws();
        let mut items = Vec::new();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Some(JsonSpanNode::Array {
                span: (start, self.pos),
                items,
            });
        }
        loop {
            let item = self.parse_value(depth)?;
            items.push(item);
            self.skip_ws();
            match self.bytes.get(self.pos)? {
                b',' => {
                    self.pos += 1;
                }
                b']' => {
                    self.pos += 1;
                    return Some(JsonSpanNode::Array {
                        span: (start, self.pos),
                        items,
                    });
                }
                _ => return None,
            }
        }
    }

    fn parse_string(&mut self) -> Option<((usize, usize), String)> {
        let start = self.pos;
        if self.bytes.get(self.pos) != Some(&b'"') {
            return None;
        }
        self.pos += 1;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'"' => {
                    self.pos += 1;
                    let raw = &self.src[start..self.pos];
                    let decoded: String = serde_json::from_str(raw).ok()?;
                    return Some(((start, self.pos), decoded));
                }
                b'\\' => {
                    self.pos += 1;
                    if self.pos >= self.bytes.len() {
                        return None;
                    }
                    self.pos += 1;
                }
                0x00..=0x1f => return None,
                _ => self.pos += 1,
            }
        }
        None
    }

    fn parse_literal(&mut self, lit: &[u8]) -> Option<JsonSpanNode> {
        let start = self.pos;
        if self.bytes.get(start..start + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Some(JsonSpanNode::Scalar {
                span: (start, self.pos),
            })
        } else {
            None
        }
    }

    fn parse_number(&mut self) -> Option<JsonSpanNode> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        match self.bytes.get(self.pos)? {
            b'0' => self.pos += 1,
            b'1'..=b'9' => {
                self.pos += 1;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
            }
            _ => return None,
        }
        if self.bytes.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            if !self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                return None;
            }
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
                return None;
            }
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        Some(JsonSpanNode::Scalar {
            span: (start, self.pos),
        })
    }
}

fn parse_json_spans(src: &str) -> Option<JsonSpanNode> {
    JsonSpanParser::new(src).parse_root()
}

struct JsonSpanEdit {
    start: usize,
    end: usize,
    replacement: String,
    code: &'static str,
    description: String,
}

fn collect_selector_fix_for_node(
    sel_node: &JsonSpanNode,
    src: &str,
    entry_path: &str,
    declared: &DeclaredHtmlIdTags,
    edits: &mut Vec<JsonSpanEdit>,
) {
    let raw_sel = &src[sel_node.span().0..sel_node.span().1];
    let Ok(sel_val) = serde_json::from_str::<Value>(raw_sel) else {
        return;
    };
    let Some((checked_tag, checked_id)) = extract_simple_html_tag_and_id(&sel_val) else {
        return;
    };
    let Some((declared_tags, _)) = declared.get(&checked_id) else {
        return;
    };
    if declared_tags.len() != 1 || declared_tags.contains(&checked_tag) {
        return;
    }
    let decl_tag = declared_tags.iter().next().expect("single declared tag");

    match sel_node {
        JsonSpanNode::Str { span, decoded } => {
            let lead_ws = decoded.len() - decoded.trim_start().len();
            let trimmed = &decoded[lead_ws..];
            if trimmed.len() >= checked_tag.len()
                && trimmed[..checked_tag.len()].eq_ignore_ascii_case(&checked_tag)
            {
                let mut rewritten = String::with_capacity(decoded.len() + decl_tag.len());
                rewritten.push_str(&decoded[..lead_ws]);
                rewritten.push_str(decl_tag);
                rewritten.push_str(&trimmed[checked_tag.len()..]);
                if let Ok(encoded) = serde_json::to_string(&rewritten) {
                    edits.push(JsonSpanEdit {
                        start: span.0,
                        end: span.1,
                        replacement: encoded,
                        code: "selector-tag-conflict",
                        description: format!(
                            "Rewrote selector \"{checked_tag}#{checked_id}\" to \"{decl_tag}#{checked_id}\" matching {entry_path}"
                        ),
                    });
                }
            }
        }
        JsonSpanNode::Object { .. } => {
            if let Some(tag_entry) = sel_node.get_entry("tag") {
                if let JsonSpanNode::Str { span, .. } = &tag_entry.value {
                    if let Ok(encoded) = serde_json::to_string(decl_tag) {
                        edits.push(JsonSpanEdit {
                            start: span.0,
                            end: span.1,
                            replacement: encoded,
                            code: "selector-tag-conflict",
                            description: format!(
                                "Rewrote selector tag \"{checked_tag}\" to \"{decl_tag}\" for \"#{checked_id}\" matching {entry_path}"
                            ),
                        });
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_step_selector_fixes(
    step_node: &JsonSpanNode,
    src: &str,
    entry_path: &str,
    declared: &DeclaredHtmlIdTags,
    edits: &mut Vec<JsonSpanEdit>,
) {
    let Some(checks_entry) = step_node.get_entry("checks") else {
        return;
    };
    let handle_tuple = |tuple_items: &[JsonSpanNode], edits: &mut Vec<JsonSpanEdit>| {
        let Some(JsonSpanNode::Str { decoded: head, .. }) = tuple_items.first() else {
            return;
        };
        if matches!(
            head.as_str(),
            "html_exists" | "html_text" | "html_attr" | "html_count"
        ) {
            if let Some(sel_node) = tuple_items.get(1) {
                collect_selector_fix_for_node(sel_node, src, entry_path, declared, edits);
            }
        }
    };
    match &checks_entry.value {
        JsonSpanNode::Object { entries, .. } => {
            for crit_entry in entries {
                if let Some(tuples) = crit_entry.value.as_array() {
                    for tuple in tuples {
                        if let Some(items) = tuple.as_array() {
                            handle_tuple(items, edits);
                        }
                    }
                }
            }
        }
        JsonSpanNode::Array { items, .. } => {
            for chk in items {
                match chk {
                    JsonSpanNode::Array {
                        items: tuple_items, ..
                    } => handle_tuple(tuple_items, edits),
                    JsonSpanNode::Object { .. } => {
                        if let Some(html_entry) = chk.get_entry("html") {
                            if let Some(sel_entry) = html_entry.value.get_entry("selector") {
                                collect_selector_fix_for_node(
                                    &sel_entry.value,
                                    src,
                                    entry_path,
                                    declared,
                                    edits,
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_safe_scenario_json_fixes(
    real_root: &Path,
    scenario_path: &str,
    original: &str,
    index: &RepoIndex<'_>,
    workspace_policy: &WorkspacePolicy,
    prompt_controls_cache: &mut HashMap<String, Option<DeclaredHtmlIdTags>>,
) -> Option<(String, Vec<LintFixApplied>)> {
    let doc_val: Value = serde_json::from_str(original).ok()?;
    let doc_obj = doc_val.as_object()?;
    let ast = parse_json_spans(original)?;
    let _root_entries = ast.as_object()?;

    let mut edits: Vec<JsonSpanEdit> = Vec::new();
    let is_short_json = !doc_obj.contains_key("schema_version");

    // 1 & 2. M4 (missing leading `/` in `initial_world.set`) and M5 (bare `initial_world.clock` / `set["/clock"]`).
    if let (Some(world_val), Some(world_entry)) = (
        doc_obj.get("initial_world").and_then(Value::as_object),
        ast.get_entry("initial_world"),
    ) {
        if let Some(seed_path) = world_val.get("$seed").and_then(Value::as_str) {
            let wrapper_keys_valid = world_val.keys().all(|k| k == "$seed" || k == "set");
            let mut clock_key_fixed = false;

            // M4: Short JSON `initial_world.set` missing leading `/` pointer repair.
            if is_short_json && wrapper_keys_valid {
                if let (Some(set_val), Some(set_entry)) = (
                    world_val.get("set").and_then(Value::as_object),
                    world_entry.value.get_entry("set"),
                ) {
                    if let Some(set_ast_entries) = set_entry.value.as_object() {
                        // Ensure no duplicate raw keys inside `set` before mutating.
                        let unique_keys: HashSet<&str> =
                            set_ast_entries.iter().map(|e| e.key.as_str()).collect();
                        if unique_keys.len() == set_ast_entries.len() {
                            let resolved_seed =
                                resolve_initial_world(json!({ "$seed": seed_path }), |raw| {
                                    if !is_canonical_repo_path(raw)
                                        || is_secret_path(raw)
                                        || !workspace_policy.allows(raw)
                                        || !is_regular_non_symlink(real_root, raw)
                                    {
                                        return None;
                                    }
                                    if !index.file_set.is_empty()
                                        && !is_fixture_dir(raw)
                                        && !index.file_set.contains(raw)
                                    {
                                        return None;
                                    }
                                    read_safe_utf8(real_root, raw, DEFAULT_MAX_FILE_BYTES)
                                });
                            if let Ok(seed_base) = resolved_seed {
                                if seed_base.pointer("").is_some_and(Value::is_object) {
                                    for entry in set_ast_entries {
                                        let k = entry.key.as_str();
                                        if !k.is_empty()
                                            && !k.starts_with('/')
                                            && !k.contains('/')
                                            && !k.contains('~')
                                        {
                                            let fixed = format!("/{k}");
                                            if is_valid_rfc6901_pointer(&fixed)
                                                && !set_val.contains_key(&fixed)
                                            {
                                                if let Ok(encoded) = serde_json::to_string(&fixed) {
                                                    if k == "clock" {
                                                        clock_key_fixed = true;
                                                    }
                                                    edits.push(JsonSpanEdit {
                                                        start: entry.key_span.0,
                                                        end: entry.key_span.1,
                                                        replacement: encoded,
                                                        code: "invalid-pointer",
                                                        description: format!(
                                                            "Prefixed initial_world.set key \"{k}\" to \"{fixed}\""
                                                        ),
                                                    });
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // M5 (seed variant): wrap bare ISO-8601 string or finite epoch number at `initial_world.set["/clock"]`
            // (or at `initial_world.set["clock"]` when M4 is simultaneously prefixing it to `"/clock"`).
            if let (Some(set_val), Some(set_entry)) = (
                world_val.get("set").and_then(Value::as_object),
                world_entry.value.get_entry("set"),
            ) {
                let clock_key = if set_val.contains_key("/clock") {
                    Some("/clock")
                } else if clock_key_fixed && set_val.contains_key("clock") {
                    Some("clock")
                } else {
                    None
                };
                if let Some(key_name) = clock_key {
                    if let (Some(val), Some(ast_entry)) =
                        (set_val.get(key_name), set_entry.value.get_entry(key_name))
                    {
                        if is_valid_clock_instant(val) {
                            let (v_start, v_end) = ast_entry.value.span();
                            let raw_val = &original[v_start..v_end];
                            edits.push(JsonSpanEdit {
                                start: v_start,
                                end: v_end,
                                replacement: format!("{{\"now\": {raw_val}}}"),
                                code: "invalid-simulation-binding",
                                description:
                                    "Wrapped initial_world.set[\"/clock\"] into {\"now\": ...}"
                                        .to_string(),
                            });
                        }
                    }
                }
            }
        } else if let (Some(clock_val), Some(clock_entry)) =
            (world_val.get("clock"), world_entry.value.get_entry("clock"))
        {
            // M5 (direct variant): wrap bare ISO-8601 string or finite epoch number at `initial_world.clock`.
            if is_valid_clock_instant(clock_val) {
                let (v_start, v_end) = clock_entry.value.span();
                let raw_val = &original[v_start..v_end];
                edits.push(JsonSpanEdit {
                    start: v_start,
                    end: v_end,
                    replacement: format!("{{\"now\": {raw_val}}}"),
                    code: "invalid-simulation-binding",
                    description: "Wrapped initial_world.clock into {\"now\": ...}".to_string(),
                });
            }
        }
    }

    // 3. M6: unambiguous `selector-tag-conflict` tag substitution for `html_*` checks.
    if let (Some(steps_val), Some(steps_ast)) = (
        doc_obj.get("steps").and_then(Value::as_array),
        ast.get_entry("steps").and_then(|e| e.value.as_array()),
    ) {
        let top_entry = doc_obj.get("entry_path").and_then(Value::as_str);
        let entry_paths_map = doc_obj.get("entry_paths").and_then(Value::as_object);
        for (step_val, step_ast) in steps_val.iter().zip(steps_ast.iter()) {
            let entry_path = step_val
                .get("entry_path")
                .and_then(Value::as_str)
                .or_else(|| {
                    let alias = step_val.get("entry").and_then(Value::as_str)?;
                    entry_paths_map?.get(alias)?.as_str()
                })
                .or(top_entry)
                .filter(|p| !p.trim().is_empty());
            let Some(entry_path) = entry_path else {
                continue;
            };
            let declared_opt = prompt_controls_cache
                .entry(entry_path.to_string())
                .or_insert_with(|| {
                    if !is_canonical_repo_path(entry_path)
                        || is_secret_path(entry_path)
                        || !workspace_policy.allows(entry_path)
                        || !is_regular_non_symlink(real_root, entry_path)
                    {
                        return None;
                    }
                    if !index.file_set.is_empty() && !index.file_set.contains(entry_path) {
                        return None;
                    }
                    let text = read_safe_utf8(real_root, entry_path, DEFAULT_MAX_FILE_BYTES)?;
                    Some(extract_declared_html_id_tags(&text))
                });
            if let Some(declared) = declared_opt.as_ref() {
                collect_step_selector_fixes(step_ast, original, entry_path, declared, &mut edits);
            }
        }
    }

    if edits.is_empty() {
        return None;
    }

    // Sort by byte offset and apply strictly disjoint edits in reverse order.
    edits.sort_by_key(|e| (e.start, e.end));
    let mut disjoint: Vec<JsonSpanEdit> = Vec::with_capacity(edits.len());
    let mut last_end = 0usize;
    for edit in edits {
        if edit.start < edit.end && edit.start >= last_end && edit.end <= original.len() {
            last_end = edit.end;
            disjoint.push(edit);
        }
    }
    if disjoint.is_empty() {
        return None;
    }

    let mut updated = original.to_string();
    let mut fixes = Vec::with_capacity(disjoint.len());
    for edit in disjoint.into_iter().rev() {
        updated.replace_range(edit.start..edit.end, &edit.replacement);
        fixes.push(LintFixApplied::new(
            scenario_path,
            edit.code,
            edit.description,
        ));
    }
    fixes.reverse();
    Some((updated, fixes))
}

fn is_safe_to_edit_markdown(content: &str, path: &str) -> bool {
    if !find_conflict_markers(content, path).is_empty() {
        return false;
    }
    let cleaned = strip_frontmatter_preserving_lines(content);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    !scan.fences().iter().any(|f| !f.is_closed())
}

fn is_regular_non_symlink(root: &Path, rel: &str) -> bool {
    if !is_canonical_repo_path(rel) {
        return false;
    }
    let mut cur = root.to_path_buf();
    let parts: Vec<&str> = rel.split('/').filter(|s| !s.is_empty()).collect();
    if parts.is_empty() {
        return false;
    }
    for (idx, part) in parts.iter().enumerate() {
        cur.push(part);
        let Ok(meta) = fs::symlink_metadata(&cur) else {
            return false;
        };
        if meta.file_type().is_symlink() {
            return false;
        }
        let is_last = idx + 1 == parts.len();
        if is_last {
            if !meta.file_type().is_file() {
                return false;
            }
        } else if !meta.file_type().is_dir() {
            return false;
        }
    }
    true
}

fn atomic_write_regular_file(root: &Path, rel: &str, content: &str) -> Result<(), String> {
    if !is_regular_non_symlink(root, rel) {
        return Err(format!("refusing to write unsafe or symlink path: {rel}"));
    }
    let target = root.join(rel);
    let parent = target
        .parent()
        .ok_or_else(|| format!("cannot determine parent directory for {rel}"))?;
    let orig_perms = fs::symlink_metadata(&target)
        .map_err(|e| format!("cannot inspect {rel}: {e}"))?
        .permissions();

    let seq = TMP_FIX_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let file_name = target
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("prompt.md");
    let tmp_path = parent.join(format!(".{file_name}.pdd-fix-{pid}-{seq}.tmp"));

    let result = (|| -> Result<(), String> {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .map_err(|e| format!("cannot create temp file for {rel}: {e}"))?;
        file.set_permissions(orig_perms)
            .map_err(|e| format!("cannot preserve permissions for {rel}: {e}"))?;
        file.write_all(content.as_bytes())
            .map_err(|e| format!("cannot write {rel}: {e}"))?;
        file.flush()
            .map_err(|e| format!("cannot flush {rel}: {e}"))?;
        drop(file);
        if !is_regular_non_symlink(root, rel) {
            return Err(format!("refusing to replace symlink path: {rel}"));
        }
        fs::rename(&tmp_path, &target).map_err(|e| format!("cannot replace {rel}: {e}"))?;
        Ok(())
    })();

    if result.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    result
}

fn repo_rel_posix(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    rel.to_string_lossy().replace('\\', "/")
}

/// Split text into `(line_without_ending, line_ending)` pairs preserving exact CRLF/LF/EOF.
fn split_lines_preserving_endings(text: &str) -> Vec<(&str, &str)> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\n' {
            if i > start && bytes[i - 1] == b'\r' {
                out.push((&text[start..i - 1], "\r\n"));
            } else {
                out.push((&text[start..i], "\n"));
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < bytes.len() {
        out.push((&text[start..], ""));
    }
    out
}

/// Return byte ranges of inline backtick code spans on a single line.
fn inline_code_ranges(line: &str) -> Vec<(usize, usize)> {
    let bytes = line.as_bytes();
    let mut ranges = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'`' {
            let start = i;
            while i < bytes.len() && bytes[i] == b'`' {
                i += 1;
            }
            let ticks = i - start;
            let mut j = i;
            let mut closed = None;
            while j < bytes.len() {
                if bytes[j] == b'`' {
                    let close_start = j;
                    while j < bytes.len() && bytes[j] == b'`' {
                        j += 1;
                    }
                    if j - close_start == ticks {
                        closed = Some(j);
                        break;
                    }
                } else {
                    j += 1;
                }
            }
            if let Some(end) = closed {
                ranges.push((start, end));
                i = end;
            }
        } else {
            i += 1;
        }
    }
    ranges
}

fn overlaps_ranges(start: usize, end: usize, ranges: &[(usize, usize)]) -> bool {
    ranges.iter().any(|&(rs, re)| start < re && end > rs)
}

fn prose_line_numbers(content: &str) -> HashSet<usize> {
    let cleaned = strip_frontmatter_preserving_lines(content);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let orig_lines: Vec<&str> = content.lines().collect();
    let cleaned_lines: Vec<&str> = cleaned.lines().collect();
    let last_fm_line = orig_lines
        .iter()
        .zip(cleaned_lines.iter())
        .enumerate()
        .filter_map(|(idx, (o, c))| (o != c && c.is_empty()).then_some(idx + 1))
        .max()
        .unwrap_or(0);
    scan.prose_lines()
        .iter()
        .map(|l| l.line_no())
        .filter(|&n| n > last_fm_line)
        .collect()
}

fn normalize_prompt_links(
    content: &str,
    prompt_path: &str,
    index: &mut RepoIndex<'_>,
    explicit_fix: bool,
    fixes: &mut Vec<LintFixApplied>,
) -> String {
    static INLINE_RE: OnceLock<Regex> = OnceLock::new();
    static NON_REL_RE: OnceLock<Regex> = OnceLock::new();
    let inline_re = INLINE_RE.get_or_init(|| {
        Regex::new(
            r#"!?\[[^\[\]\r\n]*\]\(\s*(?:<([^>#\r\n]+)(#[^>\r\n]*)?>|([^()\s<>#\r\n]+)(#[^()\s<>#\r\n]*)?)(?:\s+(?:"[^"\r\n]*"|'[^'\r\n]*'))?\s*\)"#,
        )
        .expect("inline link regex")
    });
    let non_rel_re =
        NON_REL_RE.get_or_init(|| Regex::new(r"(?i)^(?:[a-z][a-z0-9+.-]*:|//|#|/)").expect("re"));

    let prose = prose_line_numbers(content);
    let prompt_dir = posix_dirname(prompt_path);
    let mut out = String::with_capacity(content.len());
    let mut changed = false;

    for (idx, (line, ending)) in split_lines_preserving_endings(content)
        .into_iter()
        .enumerate()
    {
        let line_no = idx + 1;
        if !prose.contains(&line_no) {
            out.push_str(line);
            out.push_str(ending);
            continue;
        }
        let code_ranges = inline_code_ranges(line);
        let mut replacements: Vec<(usize, usize, String, &'static str, String)> = Vec::new();

        for cap in inline_re.captures_iter(line) {
            let full = cap.get(0).expect("full match");
            if overlaps_ranges(full.start(), full.end(), &code_ranges) {
                continue;
            }
            let Some(path_match) = cap.get(1).or_else(|| cap.get(3)) else {
                continue;
            };
            let raw_path = path_match.as_str();
            if raw_path.is_empty()
                || non_rel_re.is_match(raw_path)
                || raw_path.contains('?')
                || raw_path.contains('%')
                || raw_path.chars().any(char::is_whitespace)
            {
                continue;
            }
            if let Some((new_rel, code, desc)) =
                index.resolve_safe_link_fix(prompt_path, prompt_dir, raw_path, explicit_fix)
            {
                replacements.push((path_match.start(), path_match.end(), new_rel, code, desc));
            }
        }

        if replacements.is_empty() {
            out.push_str(line);
            out.push_str(ending);
            continue;
        }

        changed = true;
        let mut edited = line.to_string();
        for (start, end, new_rel, code, desc) in replacements.into_iter().rev() {
            edited.replace_range(start..end, &new_rel);
            fixes.push(LintFixApplied::new(prompt_path, code, desc));
        }
        out.push_str(&edited);
        out.push_str(ending);
    }

    if changed {
        out
    } else {
        content.to_string()
    }
}

fn ensure_ui_design_dependency_link(content: &str, prompt_path: &str) -> Option<(String, String)> {
    let links = extract_relative_markdown_links(content, prompt_path);
    let references_ui_svg = links.iter().any(|link| {
        link.target()
            .trim_end_matches('/')
            .to_ascii_lowercase()
            .ends_with(".ui.svg")
    });
    if !references_ui_svg {
        return None;
    }
    let already_links_design = links.iter().any(|link| {
        link.in_dependencies()
            && link.is_canonical()
            && link
                .target()
                .trim_end_matches('/')
                .eq_ignore_ascii_case("product/design.md")
    });
    if already_links_design {
        return None;
    }

    let rel_design = relative_posix_path(prompt_path, "product/design.md");
    let bullet = format!("- [product/design.md]({rel_design})");
    let updated = insert_dependency_bullet(content, &bullet)?;
    Some((updated, rel_design))
}

fn insert_dependency_bullet(content: &str, bullet: &str) -> Option<String> {
    static H2_DEPS_RE: OnceLock<Regex> = OnceLock::new();
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static DETAILS_CLOSE_RE: OnceLock<Regex> = OnceLock::new();

    let h2_deps_re =
        H2_DEPS_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}##\s+dependencies\b").expect("re"));
    let heading_re = HEADING_RE.get_or_init(|| Regex::new(r"^ {0,3}#{1,6}\s+").expect("re"));
    let details_close_re =
        DETAILS_CLOSE_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\s*>$").expect("re"));

    let eol = if content.contains("\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let prose = prose_line_numbers(content);
    let raw_lines = split_lines_preserving_endings(content);
    let mut lines: Vec<String> = raw_lines.iter().map(|(l, _)| (*l).to_string()).collect();
    let had_trailing_newline = content.ends_with('\n');

    // Case 1: Existing `## Dependencies` heading outside code fences / frontmatter.
    if let Some(deps_idx) = lines
        .iter()
        .enumerate()
        .find_map(|(i, line)| (prose.contains(&(i + 1)) && h2_deps_re.is_match(line)).then_some(i))
    {
        let mut section_end = lines.len();
        for (i, line) in lines.iter().enumerate().skip(deps_idx + 1) {
            if prose.contains(&(i + 1))
                && (heading_re.is_match(line) || details_close_re.is_match(line.trim_end()))
            {
                section_end = i;
                break;
            }
        }
        let last_non_blank = (deps_idx + 1..section_end)
            .rev()
            .find(|&i| !lines[i].trim().is_empty());
        if let Some(pos) = last_non_blank {
            lines.insert(pos + 1, bullet.to_string());
        } else {
            let mut insert_block = vec![String::new(), bullet.to_string()];
            if section_end < lines.len() {
                insert_block.push(String::new());
            }
            lines.splice(deps_idx + 1..section_end, insert_block);
        }
    } else if let Some(details_end) = lines.iter().enumerate().find_map(|(i, line)| {
        (prose.contains(&(i + 1)) && details_close_re.is_match(line.trim_end())).then_some(i)
    }) {
        // Case 2: No `## Dependencies`, but `<details>` block exists: insert right before `</details>`.
        let mut block = Vec::new();
        if details_end > 0 && !lines[details_end - 1].trim().is_empty() {
            block.push(String::new());
        }
        block.push("## Dependencies".to_string());
        block.push(String::new());
        block.push(bullet.to_string());
        block.push(String::new());
        lines.splice(details_end..details_end, block);
    } else {
        // Case 3: Plain UI prompt without `<details>` or `## Dependencies`: append cleanly.
        while lines.last().is_some_and(|l| l.trim().is_empty()) {
            lines.pop();
        }
        if !lines.is_empty() {
            lines.push(String::new());
        }
        lines.push("## Dependencies".to_string());
        lines.push(String::new());
        lines.push(bullet.to_string());
    }

    let mut out = lines.join(eol);
    if had_trailing_newline {
        out.push_str(eol);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::config::LintPolicy;
    use tempfile::TempDir;

    fn write(root: &Path, rel: &str, text: &str) {
        let p = root.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(p, text).unwrap();
    }

    #[test]
    fn autofix_syncs_cards_inserts_design_link_and_normalizes_links_idempotently() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        write(root, "product/design.md", "# Design\n\nPalette: #111827.\n");
        write(
            root,
            "contracts/orders.md",
            "# Orders\n\n## Order\n\n| Field | Type | Req | Rules |\n|---|---|---|---|\n| id | text | yes | Unique |\n",
        );
        write(
            root,
            "prompts/views/home.ui.svg",
            "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 800 600\"></svg>\n",
        );
        write(
            root,
            "prompts/home.prompt.md",
            concat!(
                "# Home\n\n",
                "Shows the home screen.\n\n",
                "![Home](./views/home.ui.svg)\n\n",
                "<details>\n",
                "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
                "## Controls\n\n",
                "| Control | Takes | Returns |\n",
                "|---|---|---|\n",
                "| `Refresh` | `{}` | `{ ok: bool }` |\n\n",
                "## Dependencies\n\n",
                "- [Order](../contracts/Orders.md#order)\n",
                "- [Root](contracts/orders.md#order)\n\n",
                "</details>"
            ),
        );

        let visible = vec![
            "product/design.md".to_string(),
            "contracts/orders.md".to_string(),
            "prompts/views/home.ui.svg".to_string(),
            "prompts/home.prompt.md".to_string(),
        ];
        let policy = LintPolicy::default();
        let ws = WorkspacePolicy::default();

        let fixes = apply_safe_lint_fixes(
            root,
            &["prompts/home.prompt.md".to_string()],
            &visible,
            &policy,
            &ws,
            true,
            &SparseCardFilter::default(),
            true,
        )
        .unwrap();

        let codes: Vec<&str> = fixes.iter().map(|f| f.code.as_str()).collect();
        assert!(codes.contains(&"prompt-card-sync"), "{fixes:?}");
        assert!(codes.contains(&"ui-design-link"), "{fixes:?}");
        assert!(codes.contains(&"link-path-normalize"), "{fixes:?}");
        assert!(codes.contains(&"link-case-fix"), "{fixes:?}");
        assert!(codes.contains(&"relative-link-fix"), "{fixes:?}");
        assert!(codes.contains(&"trailing-newline"), "{fixes:?}");

        let updated = fs::read_to_string(root.join("prompts/home.prompt.md")).unwrap();
        assert!(updated.contains("![Home](views/home.ui.svg)"), "{updated}");
        assert!(
            updated.contains("- [Order](../contracts/orders.md#order)"),
            "{updated}"
        );
        assert!(
            updated.contains("- [Root](../contracts/orders.md#order)"),
            "{updated}"
        );
        assert!(
            updated.contains("- [product/design.md](../product/design.md)"),
            "{updated}"
        );
        assert!(updated.ends_with('\n'), "{updated}");
        assert!(root.join(".pdd/cards/home.prompt.svg").is_file());

        // Second run must be completely idempotent (0 fixes).
        let mut visible2 = visible.clone();
        visible2.push(".pdd/cards/home.prompt.svg".to_string());
        let second = apply_safe_lint_fixes(
            root,
            &["prompts/home.prompt.md".to_string()],
            &visible2,
            &policy,
            &ws,
            true,
            &SparseCardFilter::default(),
            true,
        )
        .unwrap();
        assert!(
            second.is_empty(),
            "expected 0 fixes on second run, got {second:?}"
        );
    }

    #[test]
    fn autofix_skips_conflict_markers_unclosed_fences_and_semantic_errors() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        write(root, "product/design.md", "# Design\n");
        write(
            root,
            "prompts/views/a.ui.svg",
            "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"></svg>\n",
        );
        let conflicted = "# A\n<<<<<<< HEAD\n![A](./views/a.ui.svg)\n=======\n>>>>>>> main\n";
        write(root, "prompts/conflict.prompt.md", conflicted);
        let unclosed = "# B\n```md\n![A](./views/a.ui.svg)\n";
        write(root, "prompts/unclosed.prompt.md", unclosed);
        let broken_semantic = "# C\n\n## Dependencies\n\n- [Gone](../contracts/missing.md#x)\n";
        write(root, "prompts/semantic.prompt.md", broken_semantic);

        let visible = vec![
            "product/design.md".to_string(),
            "prompts/views/a.ui.svg".to_string(),
            "prompts/conflict.prompt.md".to_string(),
            "prompts/unclosed.prompt.md".to_string(),
            "prompts/semantic.prompt.md".to_string(),
        ];
        let fixes = apply_safe_lint_fixes(
            root,
            &[
                "prompts/conflict.prompt.md".to_string(),
                "prompts/unclosed.prompt.md".to_string(),
                "prompts/semantic.prompt.md".to_string(),
            ],
            &visible,
            &LintPolicy::default(),
            &WorkspacePolicy::default(),
            true,
            &SparseCardFilter::default(),
            true,
        )
        .unwrap();
        assert!(fixes.is_empty(), "{fixes:?}");
        assert_eq!(
            fs::read_to_string(root.join("prompts/conflict.prompt.md")).unwrap(),
            conflicted
        );
        assert_eq!(
            fs::read_to_string(root.join("prompts/unclosed.prompt.md")).unwrap(),
            unclosed
        );
        assert_eq!(
            fs::read_to_string(root.join("prompts/semantic.prompt.md")).unwrap(),
            broken_semantic
        );
    }

    #[test]
    fn autofix_inserts_dependencies_section_inside_details_when_missing() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        write(root, "product/design.md", "# Design\n");
        write(
            root,
            "prompts/app/views/board.ui.svg",
            "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"></svg>\n",
        );
        write(
            root,
            "prompts/app/board.prompt.md",
            concat!(
                "# Board\n\n",
                "![Board](views/board.ui.svg)\n\n",
                "<details>\n",
                "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
                "## Controls\n\n",
                "| Control | Takes | Returns |\n",
                "|---|---|---|\n",
                "| `Reset` | `{}` | `{ ok: bool }` |\n\n",
                "</details>\n"
            ),
        );

        let visible = vec![
            "product/design.md".to_string(),
            "prompts/app/views/board.ui.svg".to_string(),
            "prompts/app/board.prompt.md".to_string(),
        ];
        let fixes = apply_safe_lint_fixes(
            root,
            &["prompts/app/board.prompt.md".to_string()],
            &visible,
            &LintPolicy::default(),
            &WorkspacePolicy::default(),
            true,
            &SparseCardFilter::default(),
            true,
        )
        .unwrap();
        assert!(
            fixes.iter().any(|f| f.code == "ui-design-link"),
            "{fixes:?}"
        );
        let text = fs::read_to_string(root.join("prompts/app/board.prompt.md")).unwrap();
        let deps_pos = text.find("## Dependencies").unwrap();
        let link_pos = text
            .find("- [product/design.md](../../product/design.md)")
            .unwrap();
        let close_pos = text.find("</details>").unwrap();
        assert!(deps_pos < link_pos && link_pos < close_pos, "{text}");
    }

    #[test]
    fn autofix_sparse_preview_failure_fails_closed_and_never_writes_excluded_cards() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        let drawable = concat!(
            "# Alpha\n\nHandles alpha.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Interface\n\n| Operation | Takes | Returns | Errors |\n|---|---|---|---|\n",
            "| `run` | `{ id: text }` | `{ ok: bool }` | `invalid` |\n\n</details>\n"
        );
        write(root, "prompts/alpha.prompt.md", drawable);
        write(
            root,
            "prompts/beta.prompt.md",
            &drawable.replace("Alpha", "Beta").replace("alpha", "beta"),
        );
        write(
            root,
            "prompts/broken.prompt.md",
            &drawable
                .replace("Alpha", "Broken")
                .replace("alpha", "broken"),
        );
        // Induce CardStatus::Failed on broken's destination (directory instead of regular SVG file).
        fs::create_dir_all(root.join(".pdd/cards/broken.prompt.svg")).unwrap();

        let visible = vec![
            "prompts/alpha.prompt.md".to_string(),
            "prompts/beta.prompt.md".to_string(),
            "prompts/broken.prompt.md".to_string(),
        ];
        let fixes = apply_safe_lint_fixes(
            root,
            &[
                "prompts/alpha.prompt.md".to_string(),
                "prompts/beta.prompt.md".to_string(),
                "prompts/broken.prompt.md".to_string(),
            ],
            &visible,
            &LintPolicy::default(),
            &WorkspacePolicy::default(),
            true,
            &SparseCardFilter {
                excluded_paths: vec![".pdd/cards/alpha.prompt.svg".to_string()],
                ..Default::default()
            },
            true,
        )
        .unwrap();
        assert!(
            !root.join(".pdd/cards/alpha.prompt.svg").exists(),
            "sparse-excluded card must never be written"
        );
        assert!(
            root.join(".pdd/cards/beta.prompt.svg").is_file(),
            "non-excluded card must still be synced: {fixes:?}"
        );
    }

    #[test]
    fn default_autofix_skips_ui_design_link_and_preserves_crlf_and_lf_newlines() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        write(root, "product/design.md", "# Design\n\nPalette: #111827.\n");
        write(
            root,
            "contracts/orders.md",
            "# Orders\n\n## Order\n\n| Field | Type | Req | Rules |\n|---|---|---|---|\n| id | text | yes | Unique |\n",
        );
        write(
            root,
            "prompts/views/home.ui.svg",
            "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 800 600\"></svg>\n",
        );
        write(
            root,
            "prompts/home.prompt.md",
            concat!(
                "# Home\r\n\r\n",
                "Shows the home screen.\r\n\r\n",
                "![Home](./views/home.ui.svg)\r\n\r\n",
                "<details>\r\n",
                "<summary>Inputs, outputs &amp; dependencies</summary>\r\n\r\n",
                "## Controls\r\n\r\n",
                "| Control | Takes | Returns |\r\n",
                "|---|---|---|\r\n",
                "| `Refresh` | `{}` | `{ ok: bool }` |\r\n\r\n",
                "## Dependencies\r\n\r\n",
                "- [Order](../contracts/Orders.md#order)\r\n",
                "- [Root](contracts/orders.md#order)\r\n\r\n",
                "</details>"
            ),
        );
        write(root, "prompts/lf.prompt.md", "# LF\n\nBody without newline");

        let visible = vec![
            "product/design.md".to_string(),
            "contracts/orders.md".to_string(),
            "prompts/views/home.ui.svg".to_string(),
            "prompts/home.prompt.md".to_string(),
            "prompts/lf.prompt.md".to_string(),
        ];
        let fixes = apply_safe_lint_fixes(
            root,
            &[
                "prompts/home.prompt.md".to_string(),
                "prompts/lf.prompt.md".to_string(),
            ],
            &visible,
            &LintPolicy::default(),
            &WorkspacePolicy::default(),
            true,
            &SparseCardFilter::default(),
            false,
        )
        .unwrap();

        let codes: Vec<&str> = fixes.iter().map(|f| f.code.as_str()).collect();
        assert!(codes.contains(&"prompt-card-sync"), "{fixes:?}");
        assert!(codes.contains(&"link-path-normalize"), "{fixes:?}");
        assert!(codes.contains(&"link-case-fix"), "{fixes:?}");
        assert!(codes.contains(&"trailing-newline"), "{fixes:?}");
        assert!(
            !codes.contains(&"ui-design-link"),
            "default autofix must NOT insert ui-design-link: {fixes:?}"
        );
        assert!(
            !codes.contains(&"relative-link-fix"),
            "default autofix must NOT rewrite repo-root links: {fixes:?}"
        );

        let home_text = fs::read_to_string(root.join("prompts/home.prompt.md")).unwrap();
        assert!(
            !home_text.contains("product/design.md"),
            "ui-design-link must stay behind explicit --fix: {home_text}"
        );
        assert!(
            home_text.contains("![Home](views/home.ui.svg)"),
            "{home_text}"
        );
        assert!(
            home_text.contains("- [Order](../contracts/orders.md#order)"),
            "{home_text}"
        );
        assert!(
            home_text.contains("- [Root](contracts/orders.md#order)"),
            "repo-root rewrite must stay behind explicit --fix: {home_text}"
        );
        assert!(
            home_text.ends_with("\r\n"),
            "CRLF must be preserved: {home_text:?}"
        );

        let lf_text = fs::read_to_string(root.join("prompts/lf.prompt.md")).unwrap();
        assert!(
            lf_text.ends_with('\n') && !lf_text.ends_with("\r\n"),
            "LF must be preserved: {lf_text:?}"
        );
    }

    #[test]
    fn default_autofix_skips_ambiguous_case_collisions() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        write(root, "contracts/Orders.md", "# Orders A\n");
        write(root, "contracts/orders.md", "# Orders B\n");
        let original = "# A\n\n## Dependencies\n\n- [Order](../contracts/ORDERS.md)\n";
        write(root, "prompts/a.prompt.md", original);

        let visible = vec![
            "contracts/Orders.md".to_string(),
            "contracts/orders.md".to_string(),
            "prompts/a.prompt.md".to_string(),
        ];
        let fixes = apply_safe_lint_fixes(
            root,
            &["prompts/a.prompt.md".to_string()],
            &visible,
            &LintPolicy::default(),
            &WorkspacePolicy::default(),
            false,
            &SparseCardFilter::default(),
            false,
        )
        .unwrap();
        assert!(
            fixes.is_empty(),
            "ambiguous case match must never be rewritten: {fixes:?}"
        );
        assert_eq!(
            fs::read_to_string(root.join("prompts/a.prompt.md")).unwrap(),
            original
        );
    }

    #[test]
    fn default_autofix_records_healthy_written_card_even_when_sibling_card_destination_fails() {
        let tmp = TempDir::new().unwrap();
        let root = tmp.path();
        let drawable = concat!(
            "# Alpha\n\nHandles alpha.\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
            "## Interface\n\n| Operation | Takes | Returns | Errors |\n|---|---|---|---|\n",
            "| `run` | `{ id: text }` | `{ ok: bool }` | `invalid` |\n\n</details>\n"
        );
        write(root, "prompts/alpha.prompt.md", drawable);
        write(
            root,
            "prompts/broken.prompt.md",
            &drawable
                .replace("Alpha", "Broken")
                .replace("alpha", "broken"),
        );
        // Make broken's destination a directory so its card cannot be written.
        fs::create_dir_all(root.join(".pdd/cards/broken.prompt.svg")).unwrap();

        let visible = vec![
            "prompts/alpha.prompt.md".to_string(),
            "prompts/broken.prompt.md".to_string(),
        ];
        let fixes = apply_safe_lint_fixes(
            root,
            &[
                "prompts/alpha.prompt.md".to_string(),
                "prompts/broken.prompt.md".to_string(),
            ],
            &visible,
            &LintPolicy::default(),
            &WorkspacePolicy::default(),
            true,
            &SparseCardFilter::default(),
            false,
        )
        .unwrap();

        assert!(
            root.join(".pdd/cards/alpha.prompt.svg").is_file(),
            "healthy card must be written"
        );
        assert!(
            fixes.iter().any(|f| f.code == "prompt-card-sync"
                && f.path == ".pdd/cards/alpha.prompt.svg"),
            "healthy written card must remain recorded in fixes_applied even when a sibling fails: {fixes:?}"
        );
    }
}

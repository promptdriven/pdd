use crate::rules::RawFinding;
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, has_runtime_interface_metadata, is_markdown_table_separator,
    is_native_only_prompt, scan_markdown_lines_and_fences, split_markdown_table_row,
    strip_frontmatter_preserving_lines, strip_prompt_metadata_preserving_lines,
};
use pdd_infra::redact::format_teaching_detail;
use regex::Regex;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

struct ExactCaseLookup {
    exists_exact: bool,
    actual_case: Option<String>,
}

fn find_exact_case_on_disk(
    real_root: &Path,
    rel_path: &str,
    dir_cache: &mut HashMap<PathBuf, Vec<String>>,
) -> ExactCaseLookup {
    if rel_path.is_empty() {
        return ExactCaseLookup {
            exists_exact: false,
            actual_case: None,
        };
    }
    let mut cur = real_root.to_path_buf();
    let mut resolved_parts = Vec::new();
    let mut had_case_mismatch = false;

    for part in rel_path.split('/') {
        let entries = dir_cache.entry(cur.clone()).or_insert_with(|| {
            fs::read_dir(&cur)
                .ok()
                .map(|rd| {
                    rd.filter_map(|e| e.ok())
                        .filter_map(|e| e.file_name().into_string().ok())
                        .collect()
                })
                .unwrap_or_default()
        });
        if entries.iter().any(|e| e == part) {
            resolved_parts.push(part.to_string());
            cur.push(part);
        } else if let Some(ci) = entries.iter().find(|e| e.eq_ignore_ascii_case(part)) {
            had_case_mismatch = true;
            resolved_parts.push(ci.clone());
            cur.push(ci);
        } else {
            return ExactCaseLookup {
                exists_exact: false,
                actual_case: None,
            };
        }
    }
    ExactCaseLookup {
        exists_exact: !had_case_mismatch,
        actual_case: Some(if had_case_mismatch {
            resolved_parts.join("/")
        } else {
            rel_path.to_string()
        }),
    }
}

fn trim_excerpt_80(text: &str) -> String {
    if text.chars().count() <= 80 {
        text.to_string()
    } else {
        let mut s: String = text.chars().take(79).collect();
        s.push('…');
        s
    }
}

/// Detect truncated Markdown structures (unclosed fenced code blocks and truncated pipe table rows)
/// caused by CLI timeouts or partial writes.
pub fn collect_markdown_integrity_findings(text: &str, path: &str) -> Vec<RawFinding> {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re = HEADING_RE.get_or_init(|| Regex::new(r"^#{1,6}[ \t]+").expect("re"));

    let cleaned = strip_frontmatter_preserving_lines(text);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let mut findings = Vec::new();

    for fence in scan.fences() {
        if !fence.is_closed() {
            let closer: String =
                std::iter::repeat_n(fence.fence_char(), fence.fence_len()).collect();
            let detail = format!(
                "Unclosed fenced code block opened at line {} (missing closing {closer} before end of file; file may be truncated)",
                fence.open_line()
            );
            findings.push(RawFinding::new(
                path,
                fence.open_line(),
                0,
                "truncated-markdown-fence",
                "markdown integrity",
                "error",
                detail,
                Some(format!(
                    "Add a matching closing {closer} fence or restore the truncated content in {path}"
                )),
            ));
        }
    }

    let prose = scan.prose_lines();
    let mut i = 0usize;
    while i + 1 < prose.len() {
        let header_row = &prose[i];
        let sep_row = &prose[i + 1];
        if sep_row.line_no() != header_row.line_no() + 1
            || !header_row.text().contains('|')
            || !is_markdown_table_separator(sep_row.text())
        {
            i += 1;
            continue;
        }
        let Some(sep_cols) = split_markdown_table_row(sep_row.text()) else {
            i += 1;
            continue;
        };
        if sep_cols.len() < 2 {
            i += 1;
            continue;
        }
        let header_trimmed = header_row.text().trim();
        let header_has_outer_pipes = header_trimmed.starts_with('|')
            && header_trimmed.ends_with('|')
            && !header_trimmed.ends_with("\\|");
        let mut j = i + 2;
        let mut prev_line = sep_row.line_no();
        while j < prose.len() {
            let row = &prose[j];
            let trimmed = row.text().trim();
            if row.line_no() != prev_line + 1
                || trimmed.is_empty()
                || heading_re.is_match(trimmed)
                || !trimmed.starts_with('|')
            {
                break;
            }
            let ends_with_pipe = trimmed.ends_with('|') && !trimmed.ends_with("\\|");
            if header_has_outer_pipes && !ends_with_pipe {
                let excerpt = trim_excerpt_80(trimmed);
                let detail = format!(
                    "Truncated Markdown pipe table row at line {} (\"{excerpt}\") is missing its closing \"|\"",
                    row.line_no()
                );
                findings.push(RawFinding::new(
                    path,
                    row.line_no(),
                    1,
                    "truncated-markdown-table",
                    "markdown integrity",
                    "error",
                    detail,
                    Some(format!(
                        "Complete or restore the truncated table row at {path}:{} and close it with \"|\"",
                        row.line_no()
                    )),
                ));
            }
            prev_line = row.line_no();
            j += 1;
        }
        i = j;
    }

    findings.sort_by(|a, b| {
        a.line()
            .cmp(&b.line())
            .then_with(|| a.order().cmp(&b.order()))
    });
    findings
}

/// Flag malformed Operations table cells (Calls / Error codes) and inline `Calls:` entries
/// containing trailing parenthetical prose.
pub fn collect_operations_table_integrity_findings(text: &str, path: &str) -> Vec<RawFinding> {
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static OPS_TITLE_RE: OnceLock<Regex> = OnceLock::new();
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static LINK_RE: OnceLock<Regex> = OnceLock::new();
    static CODE_RE: OnceLock<Regex> = OnceLock::new();
    static PAREN_PROSE_RE: OnceLock<Regex> = OnceLock::new();
    static ERROR_NONE_PAREN_RE: OnceLock<Regex> = OnceLock::new();
    static INLINE_CALLS_RE: OnceLock<Regex> = OnceLock::new();
    static INLINE_BAD_RE: OnceLock<Regex> = OnceLock::new();

    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##\s+(.+)$").expect("re"));
    let ops_title_re = OPS_TITLE_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:public\s+)?operations\b|^ports\b").expect("re"));
    let heading_re = HEADING_RE.get_or_init(|| Regex::new(r"^#{1,6}[ \t]+").expect("re"));
    let link_re = LINK_RE.get_or_init(|| Regex::new(r"\[[^\]]+\]\([^)\s]+\)").expect("re"));
    let code_re = CODE_RE.get_or_init(|| Regex::new(r"`[^`]*`").expect("re"));
    let paren_prose_re =
        PAREN_PROSE_RE.get_or_init(|| Regex::new(r"\(\s*[^()\s][^()]*\)").expect("re"));
    let error_none_paren_re = ERROR_NONE_PAREN_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:`?none`?|`?n/a`?)\s*\(\s*[^()\s]").expect("re"));
    let inline_calls_re = INLINE_CALLS_RE.get_or_init(|| {
        Regex::new(r"(?i)^\s*(?:[-*+]\s+)?(?:\*\*)?Calls(?:\*\*)?:\s*(.+)$").expect("re")
    });
    let inline_bad_re = INLINE_BAD_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:none|n/a)\s*\(\s*[^()\s]|(?:CODE|[a-zA-Z_][\w-]*\.[a-zA-Z_][\w-]*)\s+\(\s*[^()\s]")
            .expect("re")
    });

    let cleaned = strip_frontmatter_preserving_lines(text);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let prose = scan.prose_lines();
    let mut findings = Vec::new();
    let mut in_ops_section = false;

    let push_cell_finding = |out: &mut Vec<RawFinding>,
                             line_no: usize,
                             col_header: &str,
                             raw_cell: &str| {
        let excerpt = trim_excerpt_80(raw_cell);
        let detail = format!(
                "Malformed Operations \"{col_header}\" cell \"{excerpt}\" contains trailing parenthetical prose; use plain syntax such as `None` or comma-separated identifiers (runtime Calls/Operations parsers reject extra words in parentheses)."
            );
        out.push(RawFinding::new(
                path,
                line_no,
                2,
                "prompt-malformed-operations-cell",
                "operations integrity",
                "error",
                detail,
                Some(format!(
                    "Remove the parenthetical prose from the \"{col_header}\" cell at {path}:{line_no} (write plain `None` or comma-separated names, and move behavioral notes to prose below the table)"
                )),
            ));
    };

    let mut i = 0usize;
    while i < prose.len() {
        let cur = &prose[i];
        if let Some(cap) = h2_re.captures(cur.text()) {
            in_ops_section = ops_title_re.is_match(cap[1].trim());
            i += 1;
            continue;
        }

        if i + 1 < prose.len() {
            let sep_row = &prose[i + 1];
            if sep_row.line_no() == cur.line_no() + 1
                && cur.text().contains('|')
                && is_markdown_table_separator(sep_row.text())
            {
                if let (Some(header_cols), Some(sep_cols)) = (
                    split_markdown_table_row(cur.text()),
                    split_markdown_table_row(sep_row.text()),
                ) {
                    if sep_cols.len() >= 2 {
                        let is_ops_table = in_ops_section
                            || header_cols
                                .first()
                                .is_some_and(|h| h.trim().eq_ignore_ascii_case("operation"));
                        let mut calls_cols: Vec<(usize, String)> = Vec::new();
                        let mut error_cols: Vec<(usize, String)> = Vec::new();
                        if is_ops_table {
                            for (c, h) in header_cols.iter().enumerate() {
                                let ht = h.trim();
                                if ht.eq_ignore_ascii_case("calls") {
                                    calls_cols.push((c, ht.to_string()));
                                } else if ht.eq_ignore_ascii_case("error")
                                    || ht.eq_ignore_ascii_case("errors")
                                    || ht.eq_ignore_ascii_case("error code")
                                    || ht.eq_ignore_ascii_case("error codes")
                                {
                                    error_cols.push((c, ht.to_string()));
                                }
                            }
                        }
                        let mut j = i + 2;
                        let mut prev_line = sep_row.line_no();
                        while j < prose.len() {
                            let row = &prose[j];
                            let trimmed = row.text().trim();
                            if row.line_no() != prev_line + 1
                                || trimmed.is_empty()
                                || heading_re.is_match(trimmed)
                                || !trimmed.starts_with('|')
                            {
                                break;
                            }
                            if !calls_cols.is_empty() || !error_cols.is_empty() {
                                if let Some(cells) = split_markdown_table_row(row.text()) {
                                    for (idx, header) in &calls_cols {
                                        let cell = cells.get(*idx).map(|s| s.trim()).unwrap_or("");
                                        if cell.is_empty() {
                                            continue;
                                        }
                                        let step1 = link_re.replace_all(cell, "LINK");
                                        let cleaned_cell = code_re.replace_all(&step1, "CODE");
                                        if paren_prose_re.is_match(&cleaned_cell) {
                                            push_cell_finding(
                                                &mut findings,
                                                row.line_no(),
                                                header,
                                                cell,
                                            );
                                        }
                                    }
                                    for (idx, header) in &error_cols {
                                        let cell = cells.get(*idx).map(|s| s.trim()).unwrap_or("");
                                        if cell.is_empty() {
                                            continue;
                                        }
                                        if error_none_paren_re.is_match(cell) {
                                            push_cell_finding(
                                                &mut findings,
                                                row.line_no(),
                                                header,
                                                cell,
                                            );
                                        }
                                    }
                                }
                            }
                            prev_line = row.line_no();
                            j += 1;
                        }
                        i = j;
                        continue;
                    }
                }
            }
        }

        if let Some(cap) = inline_calls_re.captures(cur.text()) {
            let val = cap[1].trim();
            let step1 = link_re.replace_all(val, "LINK");
            let cleaned_val = code_re.replace_all(&step1, "CODE");
            if inline_bad_re.is_match(&cleaned_val) {
                push_cell_finding(&mut findings, cur.line_no(), "Calls", val);
            }
        }

        i += 1;
    }

    findings.sort_by(|a, b| {
        a.line()
            .cmp(&b.line())
            .then_with(|| a.order().cmp(&b.order()))
    });
    findings
}

pub fn collect_prompt_structure_findings(
    text: &str,
    path: &str,
    has_owned_code: bool,
) -> Vec<RawFinding> {
    static H1_RE: OnceLock<Regex> = OnceLock::new();
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static H3_RE: OnceLock<Regex> = OnceLock::new();
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();
    static APPEAR_RE: OnceLock<Regex> = OnceLock::new();
    static PEER_LINK_RE: OnceLock<Regex> = OnceLock::new();

    let h1_re = H1_RE.get_or_init(|| Regex::new(r"^ {0,3}#\s+\S").expect("re"));
    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##\s+(.+)$").expect("re"));
    let h3_re = H3_RE.get_or_init(|| Regex::new(r"^ {0,3}#{3,6}\s+").expect("re"));
    let deps_re = DEPS_RE.get_or_init(|| Regex::new(r"(?i)^dependencies\b").expect("re"));
    let appear_re = APPEAR_RE.get_or_init(|| Regex::new(r"(?i)^appearance\b").expect("re"));
    let peer_link_re = PEER_LINK_RE
        .get_or_init(|| Regex::new(r"(?i)\]\([^)\s]*\.prompt\.md(?:#[^)\s]*)?\)").expect("re"));

    let has_runtime_iface = has_runtime_interface_metadata(text);
    let cleaned = strip_prompt_metadata_preserving_lines(text);
    let scan = scan_markdown_lines_and_fences(&cleaned);

    let mut has_title = false;
    let mut has_dependencies_heading = false;
    let mut non_appearance_h2_count = 0usize;
    let mut has_peer_prompt_link = false;

    for item in scan.prose_lines() {
        let line = item.text();
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if h1_re.is_match(line) {
            has_title = true;
            continue;
        }
        if let Some(cap) = h2_re.captures(line) {
            let title = cap[1].trim();
            if deps_re.is_match(title) {
                has_dependencies_heading = true;
            }
            if !appear_re.is_match(title) {
                non_appearance_h2_count += 1;
            }
            continue;
        }
        if h3_re.is_match(line) {
            continue;
        }
        if peer_link_re.is_match(line) {
            has_peer_prompt_link = true;
        }
    }

    let mut findings = Vec::new();
    if !has_title {
        findings.push(RawFinding::new(
            path,
            1,
            0,
            "prompt-missing-title",
            "prompt structure",
            "warn",
            "Prompt has no top-level \"# <Title>\" heading. Start every prompt with \"# <Title>\" and a plain-English opening sentence.",
            Some(format!("Add a top-level \"# <Title>\" heading to line 1 of {path}")),
        ));
    }
    let needs_deps =
        has_runtime_iface || has_owned_code || non_appearance_h2_count >= 2 || has_peer_prompt_link;
    if needs_deps && !has_dependencies_heading {
        findings.push(RawFinding::new(
            path,
            1,
            1,
            "prompt-missing-dependencies",
            "prompt structure",
            "warn",
            "Prompt has no \"## Dependencies\" section. Add \"## Dependencies\" listing peer prompt links (or \"None.\" when standalone).",
            Some(format!("Add a \"## Dependencies\" section to {path}")),
        ));
    }
    findings.sort_by(|a, b| {
        a.line()
            .cmp(&b.line())
            .then_with(|| a.order().cmp(&b.order()))
    });
    findings
}

pub fn collect_prompt_dependency_findings<F>(
    target_prompts: &[String],
    all_visible_files: &[String],
    get_prompt_text: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    collect_prompt_dependency_findings_with_root(
        target_prompts,
        all_visible_files,
        get_prompt_text,
        None,
    )
}

pub fn collect_prompt_dependency_findings_with_root<F>(
    target_prompts: &[String],
    all_visible_files: &[String],
    mut get_prompt_text: F,
    real_root: Option<&Path>,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    let file_set: HashSet<&str> = all_visible_files.iter().map(String::as_str).collect();
    let mut lower_file_map: HashMap<String, String> = HashMap::new();
    let mut dir_set: HashSet<String> = HashSet::new();
    let mut lower_dir_map: HashMap<String, String> = HashMap::new();

    for file in all_visible_files {
        lower_file_map
            .entry(file.to_ascii_lowercase())
            .or_insert_with(|| file.clone());
        let bytes = file.as_bytes();
        for (i, &b) in bytes.iter().enumerate() {
            if b == b'/' && i > 0 {
                let dir = &file[..i];
                if dir_set.insert(dir.to_string()) {
                    lower_dir_map
                        .entry(dir.to_ascii_lowercase())
                        .or_insert_with(|| dir.to_string());
                }
            }
        }
    }

    let mut dir_cache: HashMap<PathBuf, Vec<String>> = HashMap::new();
    let mut findings: Vec<RawFinding> = Vec::new();
    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    let mut edge_line: HashMap<(String, String), usize> = HashMap::new();
    let target_set: HashSet<String> = target_prompts.iter().cloned().collect();
    let mut native_only_cache: HashMap<String, bool> = HashMap::new();

    let mut is_prompt_native_only = |p: &str, getter: &mut F| -> bool {
        if let Some(&cached) = native_only_cache.get(p) {
            return cached;
        }
        let res = getter(p).as_deref().is_some_and(is_native_only_prompt);
        native_only_cache.insert(p.to_string(), res);
        res
    };

    for prompt_path in target_prompts {
        let Some(content) = get_prompt_text(prompt_path) else {
            continue;
        };
        let links = extract_relative_markdown_links(&content, prompt_path);
        let mut next_prompts: BTreeSet<String> = BTreeSet::new();
        let mut seen_inverted: HashSet<String> = HashSet::new();

        for link in links {
            let target_clean = link.target().trim_end_matches('/');
            let in_index = link.is_canonical()
                && (file_set.contains(target_clean) || dir_set.contains(target_clean));
            let disk_check = if in_index {
                real_root.map(|r| find_exact_case_on_disk(r, target_clean, &mut dir_cache))
            } else {
                None
            };
            let exact_ok = in_index && disk_check.as_ref().is_none_or(|d| d.exists_exact);

            if !exact_ok {
                let ci_match = disk_check
                    .and_then(|d| d.actual_case)
                    .or_else(|| {
                        if link.is_canonical() {
                            let lc = target_clean.to_ascii_lowercase();
                            lower_file_map
                                .get(&lc)
                                .or_else(|| lower_dir_map.get(&lc))
                                .cloned()
                        } else {
                            None
                        }
                    })
                    .or_else(|| {
                        if link.is_canonical() {
                            real_root.and_then(|r| {
                                find_exact_case_on_disk(r, target_clean, &mut dir_cache).actual_case
                            })
                        } else {
                            None
                        }
                    });
                let is_dep = link.in_dependencies();
                let code = if is_dep {
                    "broken-dependency-link"
                } else {
                    "broken-relative-link"
                };
                let category = if is_dep {
                    "prompt dependency"
                } else {
                    "prompt link"
                };
                let kind_label = if is_dep { "Dependency" } else { "Relative" };
                let (invariant, fix) = match ci_match.as_deref() {
                    Some(actual) if actual != target_clean => (
                        format!(
                            "{kind_label} link \"{}\" resolves to \"{target_clean}\", which has wrong letter case (actual path on disk is \"{actual}\"; fails on case-sensitive Linux CI)",
                            link.raw_target()
                        ),
                        format!(
                            "Fix the letter case of \"{}\" in {prompt_path}:{} to match \"{actual}\"",
                            link.raw_target(),
                            link.line()
                        ),
                    ),
                    _ => (
                        format!(
                            "{kind_label} link \"{}\" resolves to \"{target_clean}\", which is not a Git-visible file or directory in this repository",
                            link.raw_target()
                        ),
                        format!(
                            "Update or remove the broken link \"{}\" in {prompt_path}:{}",
                            link.raw_target(),
                            link.line()
                        ),
                    ),
                };
                findings.push(RawFinding::new(
                    prompt_path,
                    link.line(),
                    2,
                    code,
                    category,
                    "error",
                    format_teaching_detail(&invariant, &fix, "pdd lint"),
                    None,
                ));
            } else if target_clean.ends_with(".prompt.md") && target_clean != prompt_path {
                if link.in_dependencies()
                    && !seen_inverted.contains(target_clean)
                    && !is_prompt_native_only(prompt_path, &mut get_prompt_text)
                    && is_prompt_native_only(target_clean, &mut get_prompt_text)
                {
                    seen_inverted.insert(target_clean.to_string());
                    findings.push(RawFinding::new(
                        prompt_path,
                        link.line(),
                        3,
                        "inverted-native-only-dependency",
                        "prompt dependency",
                        "warn",
                        format_teaching_detail(
                            &format!(
                                "Checkable prompt \"{prompt_path}\" depends on native-only prompt \"{target_clean}\" (layering inversion: pure/checkable domain prompts must not import native-only host/IO adapters)"
                            ),
                            &format!(
                                "Invert the dependency by declaring an injected port in {prompt_path} and having {target_clean} depend on {prompt_path} instead, or mark {prompt_path} with `kind: native-only` if it genuinely owns host IO"
                            ),
                            "pdd lint",
                        ),
                        None,
                    ));
                }
                if !link.in_caller_navigation() {
                    next_prompts.insert(target_clean.to_string());
                    let key = (prompt_path.clone(), target_clean.to_string());
                    if !edge_line.contains_key(&key) || link.in_dependencies() {
                        edge_line.insert(key, link.line());
                    }
                }
            }
        }
        adj.insert(prompt_path.clone(), next_prompts.into_iter().collect());
    }

    struct CycleCtx<'a, F> {
        adj: &'a mut HashMap<String, Vec<String>>,
        edge_line: &'a mut HashMap<(String, String), usize>,
        target_set: &'a HashSet<String>,
        file_set: &'a HashSet<&'a str>,
        get_prompt_text: &'a mut F,
        state: HashMap<String, u8>,
        stack: Vec<String>,
        reported: HashSet<(String, String)>,
        findings: &'a mut Vec<RawFinding>,
    }

    fn get_adj<F: FnMut(&str) -> Option<String>>(
        ctx: &mut CycleCtx<'_, F>,
        u: &str,
    ) -> Vec<String> {
        if let Some(existing) = ctx.adj.get(u) {
            return existing.clone();
        }
        let Some(content) = (ctx.get_prompt_text)(u) else {
            ctx.adj.insert(u.to_string(), Vec::new());
            return Vec::new();
        };
        let mut next: BTreeSet<String> = BTreeSet::new();
        for link in extract_relative_markdown_links(&content, u) {
            if link.in_caller_navigation() || !link.is_canonical() {
                continue;
            }
            let target_clean = link.target().trim_end_matches('/');
            if !target_clean.ends_with(".prompt.md")
                || target_clean == u
                || !ctx.file_set.contains(target_clean)
            {
                continue;
            }
            next.insert(target_clean.to_string());
            let key = (u.to_string(), target_clean.to_string());
            if !ctx.edge_line.contains_key(&key) || link.in_dependencies() {
                ctx.edge_line.insert(key, link.line());
            }
        }
        let deduped: Vec<String> = next.into_iter().collect();
        ctx.adj.insert(u.to_string(), deduped.clone());
        deduped
    }

    fn dfs<F: FnMut(&str) -> Option<String>>(u: &str, ctx: &mut CycleCtx<'_, F>) {
        ctx.state.insert(u.to_string(), 1);
        ctx.stack.push(u.to_string());
        let neighbors = get_adj(ctx, u);
        for v in neighbors {
            match ctx.state.get(&v).copied().unwrap_or(0) {
                1 => {
                    if let Some(pos) = ctx.stack.iter().position(|n| n == &v) {
                        let mut cycle_path: Vec<String> = ctx.stack[pos..].to_vec();
                        cycle_path.push(v.clone());
                        if !cycle_path.iter().any(|n| ctx.target_set.contains(n)) {
                            continue;
                        }
                        let (report_from, report_to) = if ctx.target_set.contains(u) {
                            (u.to_string(), v.clone())
                        } else if let Some(idx) =
                            cycle_path.iter().position(|n| ctx.target_set.contains(n))
                        {
                            (
                                cycle_path[idx].clone(),
                                cycle_path
                                    .get(idx + 1)
                                    .cloned()
                                    .unwrap_or_else(|| v.clone()),
                            )
                        } else {
                            continue;
                        };
                        let key = (report_from.clone(), report_to.clone());
                        if ctx.reported.insert(key.clone()) {
                            let line = ctx.edge_line.get(&key).copied().unwrap_or(1);
                            ctx.findings.push(RawFinding::new(
                                &report_from,
                                line,
                                4,
                                "prompt-dependency-cycle",
                                "prompt dependency",
                                "warn",
                                format!(
                                    "Prompt dependency cycle detected ({}). Break the cycle by extracting a shared contract or inverting the dependency over an injected port.",
                                    cycle_path.join(" -> ")
                                ),
                                Some(format!(
                                    "Break the dependency cycle \"{report_from} -> {report_to}\" by extracting a shared contract or injecting a <port>.<op> interface"
                                )),
                            ));
                        }
                    }
                }
                0 => dfs(&v, ctx),
                _ => {}
            }
        }
        ctx.stack.pop();
        ctx.state.insert(u.to_string(), 2);
    }

    let mut ctx = CycleCtx {
        adj: &mut adj,
        edge_line: &mut edge_line,
        target_set: &target_set,
        file_set: &file_set,
        get_prompt_text: &mut get_prompt_text,
        state: HashMap::new(),
        stack: Vec::new(),
        reported: HashSet::new(),
        findings: &mut findings,
    };

    for p in target_prompts {
        if ctx.state.get(p).copied().unwrap_or(0) == 0 {
            dfs(p, &mut ctx);
        }
    }

    findings
}

use crate::rules::diff_spotlight::find_conflict_markers;
use crate::rules::RawFinding;
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, interface_blocks, is_markdown_table_separator,
    is_native_only_prompt, prose_sha256_with_blocks, scan_markdown_lines_and_fences,
    split_markdown_table_row, strip_frontmatter_preserving_lines,
    strip_prompt_metadata_preserving_lines,
};
use pdd_infra::redact::format_teaching_detail;
use regex::Regex;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

fn github_shorthand_link_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:\.\./)+(?:pull|issues)(?:/|$)").expect("re"))
}

fn find_exact_case_on_disk(
    real_root: &Path,
    rel_path: &str,
    dir_cache: &mut HashMap<PathBuf, Vec<String>>,
) -> (bool, Option<String>) {
    if rel_path.is_empty() {
        return (false, None);
    }
    let parts: Vec<&str> = rel_path.split('/').filter(|p| !p.is_empty()).collect();
    let mut cur = real_root.to_path_buf();
    let mut resolved_parts: Vec<String> = Vec::with_capacity(parts.len());
    let mut had_case_mismatch = false;

    for part in parts {
        let entries = match dir_cache.get(&cur) {
            Some(v) => v,
            None => {
                let Ok(rd) = fs::read_dir(&cur) else {
                    return (false, None);
                };
                let list: Vec<String> = rd
                    .filter_map(|e| e.ok())
                    .filter_map(|e| e.file_name().into_string().ok())
                    .collect();
                dir_cache.insert(cur.clone(), list);
                dir_cache.get(&cur).expect("inserted")
            }
        };
        if let Some(exact) = entries.iter().find(|e| e.as_str() == part) {
            resolved_parts.push(exact.clone());
            cur = cur.join(exact);
        } else {
            let lower = part.to_ascii_lowercase();
            let Some(ci) = entries.iter().find(|e| e.to_ascii_lowercase() == lower) else {
                return (false, None);
            };
            had_case_mismatch = true;
            resolved_parts.push(ci.clone());
            cur = cur.join(ci);
        }
    }
    if had_case_mismatch {
        (false, Some(resolved_parts.join("/")))
    } else {
        (true, Some(rel_path.to_string()))
    }
}

fn trim_excerpt_80(s: &str) -> String {
    if s.chars().count() <= 80 {
        s.to_string()
    } else {
        let mut out: String = s.chars().take(79).collect();
        out.push('…');
        out
    }
}

pub fn collect_markdown_integrity_findings(text: &str, path: &str) -> Vec<RawFinding> {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re = HEADING_RE.get_or_init(|| Regex::new(r"^#{1,6}[ \t]+").expect("re"));

    let cleaned = strip_frontmatter_preserving_lines(text);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let mut findings = Vec::new();

    for fence in scan.fences() {
        if !fence.is_closed() {
            let marker: String =
                std::iter::repeat_n(fence.fence_char(), fence.fence_len()).collect();
            let lang_suffix = if fence.lang().is_empty() {
                String::new()
            } else {
                format!(" ({})", fence.lang())
            };
            let detail = format!(
                "Unclosed fenced code block opened at line {} (```/~~~ fence: {marker}{lang_suffix})",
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
                    "Close the fenced code block opened at {path}:{} with a matching \"{marker}\" fence line (or restore the truncated tail of the file)",
                    fence.open_line()
                )),
            ));
        }
    }

    let mut last_non_blank_line_no = 0usize;
    let all_lines: Vec<&str> = cleaned.split('\n').collect();
    for (idx, raw) in all_lines.iter().enumerate().rev() {
        if !raw.trim().is_empty() {
            last_non_blank_line_no = idx + 1;
            break;
        }
    }

    if last_non_blank_line_no > 0 {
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
                if header_has_outer_pipes
                    && !ends_with_pipe
                    && row.line_no() == last_non_blank_line_no
                {
                    let excerpt = trim_excerpt_80(trimmed);
                    let detail = format!(
                        "Truncated Markdown pipe table row at end of file (line {}: \"{excerpt}\") is missing its closing \"|\"",
                        row.line_no()
                    );
                    findings.push(RawFinding::new(
                        path,
                        row.line_no(),
                        1,
                        "truncated-markdown-table",
                        "markdown integrity",
                        "warn",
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
    }

    findings.sort_by(|a, b| {
        a.line()
            .cmp(&b.line())
            .then_with(|| a.order().cmp(&b.order()))
    });
    findings
}

pub fn collect_conflict_marker_findings(text: &str, path: &str) -> Vec<RawFinding> {
    find_conflict_markers(text, path)
        .into_iter()
        .map(|hit| {
            let detail = format_teaching_detail(
                &format!(
                    "Unresolved merge conflict marker block at {path}:{}",
                    hit.line()
                ),
                &format!(
                    "Resolve the conflict block at {path}:{} and remove conflict markers",
                    hit.line()
                ),
                "pdd lint",
            );
            RawFinding::new(
                path,
                hit.line(),
                0,
                "conflict-marker",
                "markdown integrity",
                "error",
                detail,
                None,
            )
        })
        .collect()
}

pub fn collect_prompt_structure_findings(
    text: &str,
    path: &str,
    _has_owned_code: bool,
) -> Vec<RawFinding> {
    static H1_RE: OnceLock<Regex> = OnceLock::new();
    let h1_re = H1_RE.get_or_init(|| Regex::new(r"^ {0,3}#\s+\S").expect("re"));

    let cleaned = strip_prompt_metadata_preserving_lines(text);
    let scan = scan_markdown_lines_and_fences(&cleaned);

    let mut has_title = false;
    for item in scan.prose_lines() {
        let line = item.text();
        if line.trim().is_empty() {
            continue;
        }
        if h1_re.is_match(line) {
            has_title = true;
            break;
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
    findings
}

pub fn collect_interface_staleness_findings(text: &str, path: &str) -> Vec<RawFinding> {
    let blocks = interface_blocks(text);
    if blocks.is_empty() {
        return Vec::new();
    }
    let expected_digest = prose_sha256_with_blocks(text, &blocks);
    let mut findings = Vec::new();
    for blk in &blocks {
        let json_slice = &text[blk.json_start()..blk.json_end()];
        let Ok(parsed) = serde_json::from_str::<serde_json::Value>(json_slice) else {
            continue;
        };
        let Some(actual_sha) = parsed
            .get("prose_sha256")
            .and_then(serde_json::Value::as_str)
        else {
            continue;
        };
        if actual_sha != expected_digest {
            let line = text[..blk.full_start()]
                .bytes()
                .filter(|&b| b == b'\n')
                .count()
                + 1;
            let detail = format_teaching_detail(
                &format!(
                    "{path} has an embedded Runtime interface block with stale prose_sha256 (\"{actual_sha}\" !== \"{expected_digest}\")"
                ),
                &format!(
                    "Refresh prose_sha256 in {path} to \"{expected_digest}\" or remove the legacy embedded Runtime interface block to use plain-prose mode"
                ),
                "pdd lint",
            );
            findings.push(RawFinding::new(
                path,
                line,
                1,
                "interface-stale",
                "runtime interface",
                "error",
                detail,
                None,
            ));
        }
    }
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
    get_prompt_text: F,
    real_root: Option<&Path>,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    collect_prompt_dependency_findings_inner(
        target_prompts,
        all_visible_files,
        get_prompt_text,
        real_root,
        false,
    )
}

pub(super) fn collect_prompt_dependency_findings_inner<F>(
    target_prompts: &[String],
    all_visible_files: &[String],
    mut get_prompt_text: F,
    real_root: Option<&Path>,
    appearance_checked_separately: bool,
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
        let mut dep_neighbors: BTreeSet<String> = BTreeSet::new();

        for link in links {
            if appearance_checked_separately
                && pdd_core::discovery::markdown_refs::appearance_target(link.raw_target())
                    .is_some()
            {
                continue;
            }
            let target_clean = link.target().trim_end_matches('/');
            if !link.in_dependencies() && github_shorthand_link_re().is_match(link.raw_target()) {
                continue;
            }
            let in_index = link.is_canonical()
                && (file_set.contains(target_clean) || dir_set.contains(target_clean));
            let disk_check = if in_index {
                real_root.map(|rr| find_exact_case_on_disk(rr, target_clean, &mut dir_cache))
            } else {
                None
            };
            let exact_ok = in_index && disk_check.as_ref().is_none_or(|(ok, _)| *ok);

            if !exact_ok {
                let ci_match = disk_check
                    .and_then(|(_, actual)| actual)
                    .or_else(|| {
                        if link.is_canonical() {
                            let low = target_clean.to_ascii_lowercase();
                            lower_file_map
                                .get(&low)
                                .or_else(|| lower_dir_map.get(&low))
                                .cloned()
                        } else {
                            None
                        }
                    })
                    .or_else(|| {
                        if link.is_canonical() {
                            real_root.and_then(|rr| {
                                find_exact_case_on_disk(rr, target_clean, &mut dir_cache).1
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
                let prefix = if is_dep { "Dependency" } else { "Relative" };
                let (invariant, fix) = if let Some(actual) =
                    ci_match.as_deref().filter(|actual| *actual != target_clean)
                {
                    (
                        format!(
                            "{prefix} link \"{}\" resolves to \"{target_clean}\", which has wrong letter case (actual path on disk is \"{actual}\"; fails on case-sensitive Linux CI)",
                            link.raw_target()
                        ),
                        format!(
                            "Fix the letter case of \"{}\" in {prompt_path}:{} to match \"{actual}\"",
                            link.raw_target(),
                            link.line()
                        ),
                    )
                } else {
                    (
                        format!(
                            "{prefix} link \"{}\" resolves to \"{target_clean}\", which is not a Git-visible file or directory in this repository",
                            link.raw_target()
                        ),
                        format!(
                            "Update or remove the broken link \"{}\" in {prompt_path}:{}",
                            link.raw_target(),
                            link.line()
                        ),
                    )
                };
                let detail = format_teaching_detail(&invariant, &fix, "pdd lint");
                findings.push(RawFinding::new(
                    prompt_path,
                    link.line(),
                    2,
                    code,
                    category,
                    "error",
                    detail,
                    None,
                ));
            } else if link.in_dependencies()
                && target_clean.ends_with(".prompt.md")
                && target_clean != prompt_path.as_str()
            {
                dep_neighbors.insert(target_clean.to_string());
                edge_line
                    .entry((prompt_path.clone(), target_clean.to_string()))
                    .or_insert(link.line());
            }
        }
        adj.insert(prompt_path.clone(), dep_neighbors.into_iter().collect());
    }

    // Helper to lazily populate `## Dependencies` edges only.
    let get_adj = |u: &str,
                   adj: &mut HashMap<String, Vec<String>>,
                   edge_line: &mut HashMap<(String, String), usize>,
                   getter: &mut F|
     -> Vec<String> {
        if let Some(v) = adj.get(u) {
            return v.clone();
        }
        let Some(content) = getter(u) else {
            adj.insert(u.to_string(), Vec::new());
            return Vec::new();
        };
        let mut next: BTreeSet<String> = BTreeSet::new();
        for link in extract_relative_markdown_links(&content, u) {
            if !link.in_dependencies() || !link.is_canonical() {
                continue;
            }
            let target_clean = link.target().trim_end_matches('/');
            if !target_clean.ends_with(".prompt.md")
                || target_clean == u
                || !file_set.contains(target_clean)
            {
                continue;
            }
            next.insert(target_clean.to_string());
            edge_line
                .entry((u.to_string(), target_clean.to_string()))
                .or_insert(link.line());
        }
        let vec: Vec<String> = next.into_iter().collect();
        adj.insert(u.to_string(), vec.clone());
        vec
    };

    // Single deduplicated `inverted-native-only-dependency` check with transitive BFS over `## Dependencies`.
    for prompt_path in target_prompts {
        if is_prompt_native_only(prompt_path, &mut get_prompt_text) {
            continue;
        }
        let mut seen: HashSet<String> = HashSet::new();
        seen.insert(prompt_path.clone());
        let mut queue: VecDeque<(String, String, Vec<String>)> = VecDeque::new();
        for first_dep in get_adj(prompt_path, &mut adj, &mut edge_line, &mut get_prompt_text) {
            seen.insert(first_dep.clone());
            queue.push_back((
                first_dep.clone(),
                first_dep.clone(),
                vec![prompt_path.clone(), first_dep],
            ));
        }
        let mut reported_native: HashSet<String> = HashSet::new();
        while let Some((node, first_hop, chain)) = queue.pop_front() {
            if is_prompt_native_only(&node, &mut get_prompt_text) {
                if reported_native.insert(node.clone()) {
                    let via_note = if chain.len() > 2 {
                        format!(
                            " transitively via {}",
                            chain[1..chain.len() - 1].join(" -> ")
                        )
                    } else {
                        String::new()
                    };
                    let line = edge_line
                        .get(&(prompt_path.clone(), first_hop.clone()))
                        .copied()
                        .unwrap_or(1);
                    let detail = format_teaching_detail(
                        &format!(
                            "Checkable prompt \"{prompt_path}\" depends{via_note} on native-only prompt \"{node}\" (layering inversion: pure/checkable domain prompts must not import native-only host/IO adapters)"
                        ),
                        &format!(
                            "Invert the dependency by declaring an injected port in {prompt_path} and having {node} depend on {prompt_path} instead, or mark {prompt_path} with `kind: native-only` if it genuinely owns host IO"
                        ),
                        "pdd lint",
                    );
                    findings.push(RawFinding::new(
                        prompt_path,
                        line,
                        3,
                        "inverted-native-only-dependency",
                        "prompt dependency",
                        "warn",
                        detail,
                        None,
                    ));
                }
                continue;
            }
            for next_dep in get_adj(&node, &mut adj, &mut edge_line, &mut get_prompt_text) {
                if seen.insert(next_dep.clone()) {
                    let mut next_chain = chain.clone();
                    next_chain.push(next_dep.clone());
                    queue.push_back((next_dep, first_hop.clone(), next_chain));
                }
            }
        }
    }

    // `prompt-dependency-cycle` over `## Dependencies` edges only (matches src/core/lint/prompt-rules.mjs).
    let target_set: HashSet<&str> = target_prompts.iter().map(String::as_str).collect();
    let mut state: HashMap<String, u8> = HashMap::new();
    let mut stack: Vec<String> = Vec::new();
    let mut reported: HashSet<String> = HashSet::new();

    #[allow(clippy::too_many_arguments)]
    fn dfs<F>(
        u: &str,
        state: &mut HashMap<String, u8>,
        stack: &mut Vec<String>,
        reported: &mut HashSet<String>,
        adj: &mut HashMap<String, Vec<String>>,
        edge_line: &mut HashMap<(String, String), usize>,
        file_set: &HashSet<&str>,
        target_set: &HashSet<&str>,
        getter: &mut F,
        findings: &mut Vec<RawFinding>,
    ) where
        F: FnMut(&str) -> Option<String>,
    {
        state.insert(u.to_string(), 1);
        stack.push(u.to_string());
        let neighbors = if let Some(v) = adj.get(u) {
            v.clone()
        } else if let Some(content) = getter(u) {
            let mut next: BTreeSet<String> = BTreeSet::new();
            for link in extract_relative_markdown_links(&content, u) {
                if !link.in_dependencies() || !link.is_canonical() {
                    continue;
                }
                let tc = link.target().trim_end_matches('/');
                if !tc.ends_with(".prompt.md") || tc == u || !file_set.contains(tc) {
                    continue;
                }
                next.insert(tc.to_string());
                edge_line
                    .entry((u.to_string(), tc.to_string()))
                    .or_insert(link.line());
            }
            let vec: Vec<String> = next.into_iter().collect();
            adj.insert(u.to_string(), vec.clone());
            vec
        } else {
            adj.insert(u.to_string(), Vec::new());
            Vec::new()
        };

        for v in neighbors {
            let st = state.get(&v).copied().unwrap_or(0);
            if st == 1 {
                if let Some(pos) = stack.iter().position(|n| n == &v) {
                    let mut cycle_path: Vec<String> = stack[pos..].to_vec();
                    cycle_path.push(v.clone());
                    if !cycle_path.iter().any(|n| target_set.contains(n.as_str())) {
                        continue;
                    }
                    let mut report_from = u.to_string();
                    let mut report_to = v.clone();
                    if !target_set.contains(report_from.as_str()) {
                        if let Some(idx) = cycle_path
                            .iter()
                            .position(|n| target_set.contains(n.as_str()))
                        {
                            report_from = cycle_path[idx].clone();
                            report_to = cycle_path
                                .get(idx + 1)
                                .cloned()
                                .unwrap_or_else(|| v.clone());
                        }
                    }
                    let key = format!("{report_from}->{report_to}");
                    if reported.insert(key) {
                        let line = edge_line
                            .get(&(report_from.clone(), report_to.clone()))
                            .copied()
                            .unwrap_or(1);
                        let detail = format!(
                            "Prompt dependency cycle detected ({}). Break the cycle by extracting a shared contract or inverting the dependency over an injected port.",
                            cycle_path.join(" -> ")
                        );
                        let fix = format!(
                            "Break the dependency cycle \"{report_from} -> {report_to}\" by extracting a shared contract or injecting a <port>.<op> interface"
                        );
                        findings.push(RawFinding::with_fix(
                            report_from,
                            line,
                            4,
                            "prompt-dependency-cycle",
                            "prompt dependency",
                            "warn",
                            detail,
                            fix,
                        ));
                    }
                }
            } else if st == 0 {
                dfs(
                    &v, state, stack, reported, adj, edge_line, file_set, target_set, getter,
                    findings,
                );
            }
        }
        stack.pop();
        state.insert(u.to_string(), 2);
    }

    for prompt_path in target_prompts {
        if state.get(prompt_path).copied().unwrap_or(0) == 0 {
            dfs(
                prompt_path,
                &mut state,
                &mut stack,
                &mut reported,
                &mut adj,
                &mut edge_line,
                &file_set,
                &target_set,
                &mut get_prompt_text,
                &mut findings,
            );
        }
    }

    findings
}

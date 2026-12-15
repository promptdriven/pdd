// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use crate::rules::diff_spotlight::find_conflict_markers;
use crate::rules::scope::is_contract_doc_path;
use crate::rules::RawFinding;
use pdd_core::discovery::contract_sections::MarkdownSections;
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, is_markdown_table_separator, is_native_only_prompt,
    scan_markdown_lines_and_fences, split_markdown_table_row, strip_frontmatter_preserving_lines,
};
use pdd_infra::redact::format_teaching_detail;
use regex::Regex;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

fn github_shorthand_link_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:\.\./)+(?:pull|issues)(?:/|$)").expect("re"))
}

fn contract_anchor_finding(
    prompt_path: &str,
    line: usize,
    raw_target: &str,
    contract: &str,
    anchor: &str,
) -> RawFinding {
    RawFinding::new(
        prompt_path,
        line,
        2,
        "contract-anchor-missing",
        "prompt dependency",
        "error",
        format_teaching_detail(
            &format!(
                "Dependency link \"{raw_target}#{anchor}\" names section \"#{anchor}\", but {contract} has no H1-H6 heading with that anchor"
            ),
            &format!(
                "Link an existing heading of {contract} in {prompt_path}:{line}, or add the missing heading to {contract}"
            ),
            "pdd lint",
        ),
        None,
    )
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
    let mut native_only_cache: HashMap<String, bool> = HashMap::new();
    let mut anchor_cache: HashMap<(String, String), bool> = HashMap::new();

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
            let target_clean = link.target().trim_end_matches('/');
            if !link.in_dependencies() && github_shorthand_link_re().is_match(link.raw_target()) {
                continue;
            }
            let generated_card = link.is_canonical()
                && link.is_image()
                && !link.in_dependencies()
                && target_clean.ends_with(".prompt.svg")
                && (target_clean.starts_with(".pdd/cards/")
                    || prompt_path.strip_suffix(".prompt.md")
                        == target_clean.strip_suffix(".prompt.svg"));
            if generated_card {
                if let Some(root) = real_root {
                    let card = root.join(target_clean);
                    let (exact, actual) =
                        find_exact_case_on_disk(root, target_clean, &mut dir_cache);
                    if exact && fs::symlink_metadata(&card).is_ok_and(|meta| meta.is_file()) {
                        continue;
                    }
                    if actual.is_none()
                        && fs::symlink_metadata(&card)
                            .is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound)
                    {
                        findings.push(RawFinding::new(
                            prompt_path,
                            link.line(),
                            2,
                            "prompt-card-missing",
                            "prompt link",
                            "warning",
                            format_teaching_detail(
                                &format!("Generated prompt card \"{target_clean}\" is missing"),
                                "Restore the card or run pdd draw",
                                "pdd lint",
                            ),
                            None,
                        ));
                        continue;
                    }
                }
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
            } else if link.in_dependencies() && is_contract_doc_path(target_clean) {
                for anchor in link.anchors() {
                    let key = (target_clean.to_string(), anchor.clone());
                    let found = *anchor_cache.entry(key).or_insert_with(|| {
                        // An unreadable contract is not an anchor fact.
                        get_prompt_text(target_clean).is_none_or(|text| {
                            MarkdownSections::new(&text)
                                .extract(std::slice::from_ref(anchor), false)
                                .unmatched
                                .is_empty()
                        })
                    });
                    if !found {
                        findings.push(contract_anchor_finding(
                            prompt_path,
                            link.line(),
                            link.raw_target(),
                            target_clean,
                            anchor,
                        ));
                    }
                }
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

    for prompt in target_prompts {
        if is_prompt_native_only(prompt, &mut get_prompt_text) {
            continue;
        }
        for dependency in adj.get(prompt).into_iter().flatten() {
            if !is_prompt_native_only(dependency, &mut get_prompt_text) {
                continue;
            }
            findings.push(RawFinding::with_fix(
                prompt,
                edge_line[&(prompt.clone(), dependency.clone())],
                3,
                "inverted-native-only-dependency",
                "prompt dependency",
                "warn",
                format!(
                    "Checkable prompt \"{prompt}\" links to native-only prompt \"{dependency}\"."
                ),
                format!(
                    "Declare an injected port in {prompt} and have {dependency} depend on {prompt}"
                ),
            ));
        }
    }

    #[derive(Default)]
    struct Components {
        indices: HashMap<String, usize>,
        active: HashSet<String>,
        stack: Vec<String>,
        groups: Vec<Vec<String>>,
    }

    impl Components {
        fn visit_unseen(&mut self, node: &str, neighbors: &mut impl FnMut(&str) -> Vec<String>) {
            if !self.indices.contains_key(node) {
                self.visit(node.to_string(), neighbors);
            }
        }

        fn visit(
            &mut self,
            node: String,
            neighbors: &mut impl FnMut(&str) -> Vec<String>,
        ) -> usize {
            let index = self.indices.len();
            self.indices.insert(node.clone(), index);
            self.active.insert(node.clone());
            self.stack.push(node.clone());
            let mut low = index;
            for next in neighbors(&node) {
                if !self.indices.contains_key(&next) {
                    low = low.min(self.visit(next, neighbors));
                } else if self.active.contains(&next) {
                    low = low.min(self.indices[&next]);
                }
            }
            if low == index {
                let mut group = Vec::new();
                while let Some(member) = self.stack.pop() {
                    self.active.remove(&member);
                    let root = member == node;
                    group.push(member);
                    if root {
                        break;
                    }
                }
                if group.len() > 1 {
                    self.groups.push(group);
                }
            }
            low
        }
    }

    let mut components = Components::default();
    for prompt in target_prompts {
        components.visit_unseen(prompt, &mut |node| {
            get_adj(node, &mut adj, &mut edge_line, &mut get_prompt_text)
        });
    }
    let targets: HashSet<_> = target_prompts.iter().collect();
    for mut group in components.groups {
        group.sort();
        let Some(from) = group.iter().find(|member| targets.contains(member)) else {
            continue;
        };
        let Some(to) = adj[from]
            .iter()
            .find(|member| group.binary_search(member).is_ok())
        else {
            continue;
        };
        findings.push(RawFinding::with_fix(
            from,
            edge_line[&(from.clone(), to.clone())],
            4,
            "prompt-dependency-cycle",
            "prompt dependency",
            "warn",
            format!("Prompt dependency cycle among {} prompts ({}).", group.len(), group.join(", ")),
            format!("Break the cycle starting at \"{from} -> {to}\" by extracting a shared contract or injecting a <port>.<op> interface"),
        ));
    }

    findings
}

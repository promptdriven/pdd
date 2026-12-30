// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use crate::rules::diff_spotlight::find_conflict_markers;
use crate::rules::scope::is_contract_doc_path;
use crate::rules::RawFinding;
use crate::story::is_lintable_story_path;
use pdd_core::discovery::contract_sections::MarkdownSections;
use pdd_core::discovery::markdown_refs::{
    is_navigation_screen, markdown_context_raw, resolve_context_path,
};
use pdd_core::discovery::sparse_uses_targets;
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, is_native_only_prompt, scan_markdown_lines_and_fences,
    strip_frontmatter_preserving_lines,
};
use pdd_infra::git::SPARSE_PATH_GUIDANCE;
use pdd_infra::path::{decode_uri_component_lossy, is_secret_path, posix_dirname};
use pdd_infra::redact::format_teaching_detail;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

pub(crate) fn relative_posix_path(from_file: &str, to_file: &str) -> String {
    let from_dir = posix_dirname(from_file);
    let from_parts: Vec<&str> = if from_dir == "." || from_dir.is_empty() {
        Vec::new()
    } else {
        from_dir.split('/').filter(|s| !s.is_empty()).collect()
    };
    let to_parts: Vec<&str> = to_file.split('/').filter(|s| !s.is_empty()).collect();
    let mut common = 0usize;
    while common < from_parts.len()
        && common < to_parts.len()
        && from_parts[common] == to_parts[common]
    {
        common += 1;
    }
    let mut out = vec![".."; from_parts.len() - common];
    for part in &to_parts[common..] {
        out.push(part);
    }
    if out.is_empty() {
        ".".to_string()
    } else {
        out.join("/")
    }
}

fn is_markdown_doc_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.ends_with(".md") && !lower.ends_with(".prompt.md")
}

fn has_markdown_anchor<F>(
    anchor_cache: &mut HashMap<(String, String), bool>,
    get_prompt_text: &mut F,
    target_clean: &str,
    anchor: &str,
) -> bool
where
    F: FnMut(&str) -> Option<String>,
{
    let key = (target_clean.to_string(), anchor.to_string());
    *anchor_cache.entry(key).or_insert_with(|| {
        // An unreadable file is not an anchor fact.
        get_prompt_text(target_clean).is_none_or(|text| {
            MarkdownSections::new(&text)
                .extract(&[anchor.to_string()], false)
                .unmatched
                .is_empty()
        })
    })
}

fn unresolved_fragment_finding(
    prompt_path: &str,
    line: usize,
    raw_target: &str,
    target_path: &str,
    anchor: &str,
    in_dependencies: bool,
) -> RawFinding {
    let (prefix, category) = if in_dependencies {
        ("Dependency", "prompt dependency")
    } else {
        ("Relative", "prompt link")
    };
    RawFinding::new(
        prompt_path,
        line,
        2,
        "unresolved-markdown-fragment",
        category,
        "warn",
        format_teaching_detail(
            &format!(
                "{prefix} link \"{raw_target}#{anchor}\" names fragment \"#{anchor}\", which does not match any Markdown ATX H1-H6 heading in {target_path}"
            ),
            &format!(
                "Link an existing ATX H1-H6 heading in {target_path} from {prompt_path}:{line} (only ATX `#` heading slugs, normalized titles, collapsed-hyphen forms, and leading identifiers are matched; HTML-only `<a id=\"...\">` anchors and setext headings are not supported), or add the missing heading"
            ),
            "pdd lint",
        ),
        None,
    )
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

pub(crate) fn find_exact_case_on_disk(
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

fn strip_mermaid_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_quote = false;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => in_quote = !in_quote,
            b'%' if !in_quote && i + 1 < bytes.len() && bytes[i + 1] == b'%' => {
                return &line[..i];
            }
            _ => {}
        }
        i += 1;
    }
    line
}

fn split_mermaid_statements(line: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = line.as_bytes();
    let mut start = 0usize;
    let mut in_quote = false;
    let mut in_pipe = false;
    let mut bracket_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => in_quote = !in_quote,
            b'|' if !in_quote => in_pipe = !in_pipe,
            b'[' if !in_quote && !in_pipe => bracket_depth += 1,
            b']' if !in_quote && !in_pipe && bracket_depth > 0 => bracket_depth -= 1,
            b'(' if !in_quote && !in_pipe => paren_depth += 1,
            b')' if !in_quote && !in_pipe && paren_depth > 0 => paren_depth -= 1,
            b'{' if !in_quote && !in_pipe => brace_depth += 1,
            b'}' if !in_quote && !in_pipe && brace_depth > 0 => brace_depth -= 1,
            b';' if !in_quote
                && !in_pipe
                && bracket_depth == 0
                && paren_depth == 0
                && brace_depth == 0 =>
            {
                out.push(&line[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(&line[start..]);
    out
}

fn is_mermaid_flowchart_header(header: &str) -> bool {
    let first = header.split_whitespace().next().unwrap_or("");
    matches!(
        first.to_ascii_lowercase().as_str(),
        "flowchart" | "flowchart-v2" | "flowchart-elk" | "graph"
    )
}

fn mask_mermaid_inline_edge_labels(stmt: &str) -> String {
    // Strip Mermaid inline edge labels such as:
    //   A -- label text --> B
    //   A -- label text --- B
    //   A -. label text .-> B
    //   A == label text ==> B
    // so prose words like `end` inside an edge label never false-positive,
    // while keeping node IDs before and after the edge intact.
    static INLINE_EDGE_RE: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let re = INLINE_EDGE_RE.get_or_init(|| {
        regex::Regex::new(
            r#"(?:^|\s)(?:--[ \t]+[^-\r\n][^\r\n]*?[ \t]+(?:--+[>ox]|---+)|-\.[ \t]+[^\r\n]*?[ \t]+\.-[>]|==[ \t]+[^\r\n]*?[ \t]+==+[>]|==[ \t]+[^\r\n]*?[ \t]+===+)(?:\s|$)"#,
        )
        .expect("mermaid inline edge regex")
    });
    let mut cur = stmt.to_string();
    loop {
        let next = re.replace(&cur, " ").into_owned();
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

fn strip_mermaid_labels_and_connectors(stmt: &str) -> String {
    let cleaned = mask_mermaid_inline_edge_labels(stmt);
    let chars: Vec<char> = cleaned.chars().collect();
    let mut out = String::with_capacity(cleaned.len());
    let mut i = 0usize;
    let mut in_quote = false;
    let mut in_pipe = false;
    let mut bracket_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut in_asym_label = false;

    while i < chars.len() {
        let ch = chars[i];
        if in_quote {
            if ch == '"' {
                in_quote = false;
            }
            out.push(' ');
            i += 1;
            continue;
        }
        if ch == '"' {
            in_quote = true;
            out.push(' ');
            i += 1;
            continue;
        }
        if in_pipe {
            if ch == '|' {
                in_pipe = false;
            }
            out.push(' ');
            i += 1;
            continue;
        }
        if in_asym_label {
            if ch == ']' {
                in_asym_label = false;
            }
            out.push(' ');
            i += 1;
            continue;
        }
        if bracket_depth > 0 {
            if ch == '[' {
                bracket_depth += 1;
            } else if ch == ']' {
                bracket_depth -= 1;
            }
            out.push(' ');
            i += 1;
            continue;
        }
        if paren_depth > 0 {
            if ch == '(' {
                paren_depth += 1;
            } else if ch == ')' {
                paren_depth -= 1;
            }
            out.push(' ');
            i += 1;
            continue;
        }
        if brace_depth > 0 {
            if ch == '{' {
                brace_depth += 1;
            } else if ch == '}' {
                brace_depth -= 1;
            }
            out.push(' ');
            i += 1;
            continue;
        }
        match ch {
            '|' => {
                in_pipe = true;
                out.push(' ');
            }
            '[' => {
                bracket_depth = 1;
                out.push(' ');
            }
            '(' => {
                paren_depth = 1;
                out.push(' ');
            }
            '{' => {
                brace_depth = 1;
                out.push(' ');
            }
            // Asymmetric node shape `nodeId>Label]` (only when preceded by an identifier char,
            // never an arrow head like `-->`, `==>`, `.->`).
            '>' if i > 0
                && (chars[i - 1].is_ascii_alphanumeric() || chars[i - 1] == '_')
                && chars[i + 1..].contains(&']') =>
            {
                in_asym_label = true;
                out.push(' ');
            }
            // Class shorthand `:::className`: skip `:::` and the class name token.
            ':' if i + 2 < chars.len() && chars[i + 1] == ':' && chars[i + 2] == ':' => {
                out.push(' ');
                i += 3;
                while i < chars.len()
                    && (chars[i].is_ascii_alphanumeric() || matches!(chars[i], '_' | '-'))
                {
                    i += 1;
                }
                continue;
            }
            // Arrow / connector punctuation separates node IDs.
            '&' | ',' | '<' | '>' | '=' | '~' | '.' => out.push(' '),
            '-' => {
                // Hyphens inside a node ID (e.g. `end-node`) stay attached, while link runs
                // (`--`, `---`, `-->`, `-.->`, `-.-`, `--o`, `--x`) split tokens.
                let prev_dash = i > 0 && chars[i - 1] == '-';
                let next_dash_or_arrow =
                    i + 1 < chars.len() && matches!(chars[i + 1], '-' | '>' | '.' | 'o' | 'x');
                let prev_ws_or_start = i == 0 || chars[i - 1].is_ascii_whitespace();
                let next_ws_or_end = i + 1 == chars.len() || chars[i + 1].is_ascii_whitespace();
                if prev_dash || next_dash_or_arrow || prev_ws_or_start || next_ws_or_end {
                    out.push(' ');
                } else {
                    out.push('-');
                }
            }
            _ => out.push(ch),
        }
        i += 1;
    }
    out
}

fn statement_uses_reserved_end_node(stmt: &str, subgraph_depth: &mut usize) -> bool {
    let trimmed = stmt.trim();
    if trimmed.is_empty() {
        return false;
    }
    let first_word = trimmed.split_whitespace().next().unwrap_or("");
    let first_lower = first_word.to_ascii_lowercase();
    if first_lower == "subgraph" {
        *subgraph_depth += 1;
        return false;
    }
    if trimmed == "end" {
        if *subgraph_depth > 0 {
            *subgraph_depth -= 1;
            return false;
        }
        return true;
    }
    if matches!(
        first_lower.as_str(),
        "direction" | "linkstyle" | "classdef" | "acctitle" | "accdescr"
    ) || first_lower.starts_with("acctitle:")
        || first_lower.starts_with("accdescr:")
    {
        return false;
    }
    if matches!(first_lower.as_str(), "style" | "click") {
        let rest = trimmed[first_word.len()..].trim_start();
        let target = rest.split_whitespace().next().unwrap_or("");
        return target.split(',').any(|tok| tok.trim() == "end");
    }
    if first_lower == "class" {
        let rest = trimmed[first_word.len()..].trim_start();
        let target_list = rest.split_whitespace().next().unwrap_or("");
        return target_list.split(',').any(|tok| tok.trim() == "end");
    }

    let skeleton = strip_mermaid_labels_and_connectors(trimmed);
    skeleton.split_whitespace().any(|tok| tok == "end")
}

pub fn collect_mermaid_end_node_findings(text: &str, path: &str) -> Vec<RawFinding> {
    let cleaned = strip_frontmatter_preserving_lines(text);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    collect_mermaid_end_node_findings_from_scan(&scan, path)
}

fn collect_mermaid_end_node_findings_from_scan(
    scan: &pdd_core::prompt_meta::MarkdownScan,
    path: &str,
) -> Vec<RawFinding> {
    let mut findings = Vec::new();
    for fence in scan.fences() {
        let lang = fence.lang().split_whitespace().next().unwrap_or("");
        if !lang.eq_ignore_ascii_case("mermaid") {
            continue;
        }
        let body = fence.body_lines();
        let mut idx = 0usize;
        // Skip optional Mermaid YAML frontmatter (`--- ... ---`) at the top of the diagram.
        while idx < body.len() && body[idx].text().trim().is_empty() {
            idx += 1;
        }
        if idx < body.len() && body[idx].text().trim() == "---" {
            idx += 1;
            while idx < body.len() && body[idx].text().trim() != "---" {
                idx += 1;
            }
            if idx < body.len() {
                idx += 1;
            }
        }
        let mut header_idx = None;
        while idx < body.len() {
            let trimmed = strip_mermaid_comment(body[idx].text()).trim();
            if !trimmed.is_empty() {
                header_idx = Some(idx);
                break;
            }
            idx += 1;
        }
        let Some(h_idx) = header_idx else {
            continue;
        };
        let header = strip_mermaid_comment(body[h_idx].text()).trim();
        if !is_mermaid_flowchart_header(header) {
            continue;
        }

        let mut subgraph_depth = 0usize;
        for line in &body[h_idx + 1..] {
            let no_comment = strip_mermaid_comment(line.text());
            let mut line_flagged = false;
            for stmt in split_mermaid_statements(no_comment) {
                if statement_uses_reserved_end_node(stmt, &mut subgraph_depth) && !line_flagged {
                    line_flagged = true;
                    findings.push(RawFinding::with_fix(
                        path,
                        line.line_no(),
                        1,
                        "mermaid-reserved-end-node",
                        "markdown integrity",
                        "error",
                        format!(
                            "Mermaid diagram uses reserved lowercase keyword `end` as a node ID at {path}:{}, which breaks Mermaid flowchart rendering.",
                            line.line_no()
                        ),
                        "Rename the `end` node ID to a non-reserved identifier such as `end_node` or `finish` (keep bare `end` only to close a `subgraph` block).",
                    ));
                }
            }
        }
    }
    findings
}

pub fn collect_markdown_integrity_findings(text: &str, path: &str) -> Vec<RawFinding> {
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

    findings.extend(collect_mermaid_end_node_findings_from_scan(&scan, path));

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
    get_prompt_text: F,
    real_root: Option<&Path>,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    collect_prompt_dependency_findings_with_options(
        target_prompts,
        all_visible_files,
        get_prompt_text,
        real_root,
        &[],
        None,
    )
}

pub(crate) fn matches_external_link_prefix(
    raw_target: &str,
    target_clean: &str,
    prefixes: &[String],
) -> bool {
    if prefixes.is_empty() {
        return false;
    }
    let decoded_raw = decode_uri_component_lossy(raw_target);
    let raw_clean = decoded_raw
        .strip_prefix("./")
        .unwrap_or(&decoded_raw)
        .trim_end_matches('/');
    prefixes.iter().any(|prefix| {
        let matches = |candidate: &str| {
            let remainder = if prefix.ends_with('/') {
                candidate.strip_prefix(prefix.as_str())
            } else if candidate == prefix {
                Some("")
            } else {
                candidate
                    .strip_prefix(prefix.as_str())
                    .and_then(|rest| rest.strip_prefix('/'))
            };
            remainder.is_some_and(|rest| {
                rest.is_empty()
                    || !rest
                        .split('/')
                        .any(|seg| seg.is_empty() || seg == "." || seg == "..")
            })
        };
        matches(raw_clean) || matches(target_clean)
    })
}

pub fn collect_prompt_dependency_findings_with_options<F>(
    target_prompts: &[String],
    all_visible_files: &[String],
    mut get_prompt_text: F,
    real_root: Option<&Path>,
    allowed_external_link_prefixes: &[String],
    sparse_exclusions: Option<&BTreeSet<String>>,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    let file_set: HashSet<&str> = all_visible_files.iter().map(String::as_str).collect();
    let sparse_paths = sparse_exclusions.filter(|paths| !paths.is_empty());
    let context_index: Option<HashSet<String>> = sparse_paths.map(|paths| {
        all_visible_files
            .iter()
            .chain(paths)
            .filter(|path| !is_secret_path(path))
            .cloned()
            .collect()
    });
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
        let mut reported_sparse = BTreeSet::new();
        let mut dep_neighbors: BTreeSet<String> = BTreeSet::new();

        for link in links {
            let target_clean = link.target().trim_end_matches('/');
            let target_lower = target_clean.to_ascii_lowercase();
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
                            "prompt card",
                            "info",
                            format_teaching_detail(
                                &format!("Generated prompt card \"{target_clean}\" is missing"),
                                "Run pdd lint --fix or run pdd draw",
                                "pdd lint",
                            ),
                            None,
                        ));
                        continue;
                    }
                }
            } else if !link.in_dependencies()
                && !(target_lower.ends_with(".prompt.md")
                    || target_lower.ends_with(".ui.svg")
                    || is_contract_doc_path(&target_lower)
                    || is_lintable_story_path(&target_lower))
            {
                if !link.is_image()
                    && !link.anchors().is_empty()
                    && is_markdown_doc_path(&target_lower)
                    && !matches_external_link_prefix(
                        link.raw_target(),
                        target_clean,
                        allowed_external_link_prefixes,
                    )
                    && link.is_canonical()
                    && file_set.contains(target_clean)
                    && real_root.is_none_or(|rr| {
                        find_exact_case_on_disk(rr, target_clean, &mut dir_cache).0
                    })
                {
                    for anchor in link.anchors() {
                        if !has_markdown_anchor(
                            &mut anchor_cache,
                            &mut get_prompt_text,
                            target_clean,
                            anchor,
                        ) {
                            findings.push(unresolved_fragment_finding(
                                prompt_path,
                                link.line(),
                                link.raw_target(),
                                target_clean,
                                anchor,
                                false,
                            ));
                        }
                    }
                }
                continue;
            }
            if !link.in_dependencies()
                && matches_external_link_prefix(
                    link.raw_target(),
                    target_clean,
                    allowed_external_link_prefixes,
                )
            {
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
                let (invariant, fix) = if link.is_canonical()
                    && !is_secret_path(target_clean)
                    && sparse_paths.is_some_and(|paths| paths.contains(target_clean))
                {
                    reported_sparse.insert(target_clean.to_owned());
                    (
                        format!("{prefix} link \"{}\" requires \"{target_clean}\", which is absent from the sparse checkout", link.raw_target()),
                        SPARSE_PATH_GUIDANCE.trim_end_matches('.').to_string(),
                    )
                } else if let Some(actual) =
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
                } else if !is_dep && !link.is_canonical() && target_clean.starts_with("../") {
                    (
                        format!(
                            "{prefix} link \"{}\" resolves to \"{target_clean}\", which is not a Git-visible file or directory in this repository",
                            link.raw_target()
                        ),
                        format!(
                            "Update or remove the broken link \"{}\" in {prompt_path}:{}, or allow cross-root navigation links under lint.allowed_external_link_prefixes in pdd.json",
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
                    if !has_markdown_anchor(
                        &mut anchor_cache,
                        &mut get_prompt_text,
                        target_clean,
                        anchor,
                    ) {
                        findings.push(contract_anchor_finding(
                            prompt_path,
                            link.line(),
                            link.raw_target(),
                            target_clean,
                            anchor,
                        ));
                    }
                }
            } else if !link.is_image() && is_markdown_doc_path(&target_lower) {
                for anchor in link.anchors() {
                    if !has_markdown_anchor(
                        &mut anchor_cache,
                        &mut get_prompt_text,
                        target_clean,
                        anchor,
                    ) {
                        findings.push(unresolved_fragment_finding(
                            prompt_path,
                            link.line(),
                            link.raw_target(),
                            target_clean,
                            anchor,
                            link.in_dependencies(),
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
        if let (Some(index), Some(exclusions)) = (&context_index, sparse_paths) {
            let explicit_uses = sparse_uses_targets(&content, prompt_path, index);
            for target in markdown_context_raw(&content)
                .iter()
                .filter_map(|raw| resolve_context_path(raw, prompt_path, index))
                .chain(explicit_uses)
                .filter(|target| exclusions.contains(target))
            {
                if reported_sparse.insert(target.clone()) {
                    findings.push(RawFinding::new(
                        prompt_path,
                        1,
                        2,
                        "broken-dependency-link",
                        "prompt dependency",
                        "error",
                        format_teaching_detail(
                            &format!(
                                "Required path \"{target}\" is absent from the sparse checkout"
                            ),
                            SPARSE_PATH_GUIDANCE.trim_end_matches('.'),
                            "pdd lint",
                        ),
                        None,
                    ));
                }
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
        let screens: HashSet<_> = group
            .iter()
            .filter(|path| get_prompt_text(path).is_some_and(|text| is_navigation_screen(&text)))
            .collect();
        if screens.len() == group.len() {
            continue;
        }
        let Some(from) = group.iter().find(|member| targets.contains(member)) else {
            continue;
        };
        let Some(to) = adj[from]
            .iter()
            .find(|member| group.binary_search(member).is_ok())
        else {
            continue;
        };
        let (repair_from, repair_to) = if screens.contains(from) && screens.contains(to) {
            // A mixed cycle needs a repair on an edge involving a non-screen prompt.
            group
                .iter()
                .find_map(|source| {
                    adj[source]
                        .iter()
                        .find(|target| {
                            group.binary_search(target).is_ok()
                                && !(screens.contains(source) && screens.contains(target))
                        })
                        .map(|target| (source, target))
                })
                .unwrap_or((from, to))
        } else {
            (from, to)
        };
        findings.push(RawFinding::with_fix(
            from,
            edge_line[&(from.clone(), to.clone())],
            4,
            "prompt-dependency-cycle",
            "prompt dependency",
            "warn",
            format!("Prompt dependency cycle among {} prompts ({}).", group.len(), group.join(", ")),
            format!("Break the cycle starting at \"{repair_from} -> {repair_to}\" by extracting a shared contract or injecting a <port>.<op> interface"),
        ));
    }

    findings
}

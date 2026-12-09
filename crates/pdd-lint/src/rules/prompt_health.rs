// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use crate::rules::{config::PromptHealthLimits, RawFinding};
use pdd_core::prompt_meta::{
    is_markdown_table_separator, scan_markdown_lines_and_fences, split_markdown_table_row,
    strip_frontmatter_preserving_lines, MarkdownScan, NumberedLine,
};
use regex::Regex;
use serde_json::Value;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

const OVERSIZED: &str = "prompt-oversized";
const DENSE_PROSE: &str = "prompt-dense-prose";
const MINIFIED_JSON: &str = "prompt-minified-json";
const DUPLICATED_BLOCK: &str = "prompt-duplicated-block";

fn warn(path: &str, line: usize, code: &str, detail: String, fix: &str) -> RawFinding {
    RawFinding::with_fix(path, line, 0, code, "prompt health", "warn", detail, fix)
        .with_rerun("pdd lint")
}

fn scan_prompt(text: &str) -> MarkdownScan {
    scan_markdown_lines_and_fences(&strip_frontmatter_preserving_lines(text))
}

pub(super) struct PromptHealth<'a> {
    limits: PromptHealthLimits,
    oversized: bool,
    dense_prose: bool,
    minified_json: bool,
    duplicates: Option<DuplicateBlocks<'a>>,
}

impl<'a> PromptHealth<'a> {
    pub(super) fn new(
        targets: &'a [String],
        all_prompts: &'a [String],
        limits: PromptHealthLimits,
        enabled: impl Fn(&str) -> bool,
    ) -> Self {
        Self {
            limits,
            oversized: enabled(OVERSIZED),
            dense_prose: enabled(DENSE_PROSE),
            minified_json: enabled(MINIFIED_JSON),
            duplicates: enabled(DUPLICATED_BLOCK)
                .then(|| DuplicateBlocks::new(targets, all_prompts, limits.min_duplicate_files)),
        }
    }

    pub(super) fn check_prompt(
        &mut self,
        path: &'a str,
        text: &str,
        lines: usize,
        findings: &mut Vec<RawFinding>,
    ) {
        let bytes = text.len();
        let limits = self.limits;
        if self.oversized && (bytes > limits.max_bytes || lines > limits.max_lines) {
            let callout = if bytes >= 64 * 1024 {
                " This prompt is at or above 64 KiB."
            } else {
                ""
            };
            findings.push(warn(
                path,
                1,
                OVERSIZED,
                format!(
                    "Prompt has {bytes} bytes and {lines} lines (limits: {} bytes and {} lines).{callout}",
                    limits.max_bytes, limits.max_lines
                ),
                "Decompose the module into a pure decision core or extract shared records and link them as `contracts/<topic>.md#section`.",
            ));
        }

        let duplicates = self
            .duplicates
            .as_mut()
            .filter(|index| index.includes(path));
        if !self.dense_prose && !self.minified_json && duplicates.is_none() {
            return;
        }
        let scan = scan_prompt(text);
        if self.dense_prose {
            if let Some((line, detail)) = dense_prose(&scan, bytes, limits) {
                findings.push(warn(
                    path,
                    line,
                    DENSE_PROSE,
                    detail,
                    "Use crisp prose, a Markdown table, or a Mermaid diagram for packed rules.",
                ));
            }
        }
        if self.minified_json {
            if let Some((line, chars)) = scan
                .fences()
                .iter()
                .filter(|fence| fence.lang() == "json")
                .flat_map(|fence| fence.body_lines())
                .map(|line| (line.line_no(), line.text().trim().chars().count()))
                .find(|&(_, chars)| chars > limits.max_json_line_chars)
            {
                findings.push(warn(
                    path,
                    line,
                    MINIFIED_JSON,
                    format!(
                        "Fenced JSON line has {chars} characters (limit: {}).",
                        limits.max_json_line_chars
                    ),
                    "Describe the fields in a concise Markdown table or link to a shared contract section.",
                ));
            }
        }
        if let Some(index) = duplicates {
            index.add(path, &scan);
        }
    }

    pub(super) fn duplicate_findings(
        self,
        get_prompt: impl Fn(&str) -> Option<String>,
    ) -> Vec<RawFinding> {
        self.duplicates
            .map(|index| index.findings(get_prompt))
            .unwrap_or_default()
    }
}

pub(super) fn heading(line: &str) -> Option<(usize, &str)> {
    let hashes = line.bytes().take_while(|&byte| byte == b'#').count();
    let rest = &line[hashes..];
    if !(1..=6).contains(&hashes) || (!rest.is_empty() && !rest.starts_with([' ', '\t'])) {
        return None;
    }
    Some((hashes, rest.trim().trim_end_matches('#').trim_end()))
}

fn is_table_separator(line: &str) -> bool {
    static SINGLE_CELL: OnceLock<Regex> = OnceLock::new();
    is_markdown_table_separator(line)
        || (line.trim_start().starts_with('|')
            && SINGLE_CELL
                .get_or_init(|| Regex::new(r"^\|\s*:?-{2,}:?\s*\|$").expect("valid regex"))
                .is_match(line.trim()))
}

fn table_end(lines: &[NumberedLine]) -> Option<usize> {
    let [header, separator, rows @ ..] = lines else {
        return None;
    };
    if separator.line_no() != header.line_no() + 1 || !is_table_separator(separator.text()) {
        return None;
    }
    let header_cells = split_markdown_table_row(header.text())?;
    let separator_cells = split_markdown_table_row(separator.text())?;
    if header_cells.len() != separator_cells.len() {
        return None;
    }
    let table_rows = rows
        .iter()
        .enumerate()
        .take_while(|(offset, row)| {
            row.line_no() == separator.line_no() + offset + 1
                && heading(row.text().trim()).is_none()
                && split_markdown_table_row(row.text()).is_some()
        })
        .count();
    Some(table_rows + 2)
}

fn dense_prose(
    scan: &MarkdownScan,
    bytes: usize,
    limits: PromptHealthLimits,
) -> Option<(usize, String)> {
    static LIST_ITEM: OnceLock<Regex> = OnceLock::new();
    let list_item = LIST_ITEM
        .get_or_init(|| Regex::new(r"^(?:[-+*]|[0-9]{1,9}[.)])[ \t]+").expect("valid regex"));
    let prose = scan.prose_lines();
    let mut row = 0;
    let mut last_line = 0;
    let mut first_line = 0;
    let mut prose_bytes = 0;
    let mut prose_lines = 0;
    let mut block_start = 0;
    let mut block_chars = 0;
    while let Some(line) = prose.get(row) {
        if let Some(rows) = table_end(&prose[row..]) {
            row += rows;
            continue;
        }
        row += 1;
        let text = line.text().trim();
        if text.is_empty() || heading(text).is_some() {
            continue;
        }
        let line_no = line.line_no();
        if block_chars == 0 || last_line + 1 != line_no || list_item.is_match(text) {
            block_start = line_no;
            block_chars = 0;
        } else {
            block_chars += 1;
        }
        block_chars += text.chars().count();
        last_line = line_no;
        if block_chars > limits.max_prose_chars {
            return Some((
                block_start,
                format!(
                    "Prose paragraph or list item exceeds {} characters.",
                    limits.max_prose_chars
                ),
            ));
        }
        if first_line == 0 {
            first_line = line_no;
        }
        prose_bytes += text.len();
        prose_lines += 1;
    }
    if bytes > limits.dense_min_bytes
        && prose_bytes > limits.max_mean_prose_bytes.saturating_mul(prose_lines)
    {
        return Some((
            first_line,
            format!(
                "In a {bytes}-byte prompt, {prose_lines} prose lines total {prose_bytes} bytes (mean limit: {} bytes per line).",
                limits.max_mean_prose_bytes
            ),
        ));
    }
    None
}

#[derive(Eq, Hash, PartialEq)]
enum Block {
    RuleLines([String; 3]),
    SchemaFields(Vec<String>),
}

fn directory(path: &str) -> &str {
    path.rsplit_once('/').map(|(dir, _)| dir).unwrap_or("")
}

struct DuplicateBlocks<'a> {
    targets: HashSet<&'a str>,
    siblings: Vec<&'a str>,
    directories: HashSet<&'a str>,
    min_files: usize,
    matches: HashMap<(&'a str, Block), HashMap<&'a str, usize>>,
}

impl<'a> DuplicateBlocks<'a> {
    fn new(targets: &'a [String], all_prompts: &'a [String], min_files: usize) -> Self {
        let targets: HashSet<_> = targets.iter().map(String::as_str).collect();
        let mut dir_counts: HashMap<_, _> = targets
            .iter()
            .map(|path| (directory(path), 0usize))
            .collect();
        for path in all_prompts {
            if let Some(count) = dir_counts.get_mut(directory(path)) {
                *count += 1;
            }
        }
        let directories: HashSet<_> = dir_counts
            .into_iter()
            .filter_map(|(dir, count)| (count >= min_files).then_some(dir))
            .collect();
        let siblings = all_prompts
            .iter()
            .map(String::as_str)
            .filter(|&path| directories.contains(directory(path)) && !targets.contains(path))
            .collect();
        Self {
            targets,
            siblings,
            directories,
            min_files,
            matches: HashMap::new(),
        }
    }

    fn includes(&self, path: &str) -> bool {
        self.directories.contains(directory(path))
    }

    fn record(&mut self, path: &'a str, line: usize, block: Block) {
        self.matches
            .entry((directory(path), block))
            .or_default()
            .entry(path)
            .or_insert(line);
    }

    fn add(&mut self, path: &'a str, scan: &MarkdownScan) {
        let mut run = Vec::with_capacity(3);
        let mut last_line = 0;
        let mut dependencies = None;
        for line in scan.prose_lines() {
            let text = line.text().trim();
            if let Some((level, title)) = heading(text) {
                if dependencies.is_some_and(|depth| level <= depth) {
                    dependencies = None;
                }
                if title.eq_ignore_ascii_case("Dependencies") {
                    dependencies = Some(level);
                }
                run.clear();
                continue;
            }
            if last_line + 1 != line.line_no() {
                run.clear();
            }
            last_line = line.line_no();
            if dependencies.is_some()
                || text.is_empty()
                || text.contains("$contract")
                || is_table_separator(text)
            {
                run.clear();
                continue;
            }
            run.push((
                line.line_no(),
                text.split_whitespace().collect::<Vec<_>>().join(" "),
            ));
            if let [(start, first), (_, second), (_, third)] = run.as_slice() {
                self.record(
                    path,
                    *start,
                    Block::RuleLines([first.clone(), second.clone(), third.clone()]),
                );
                run.remove(0);
            }
        }
        for fence in scan.fences().iter().filter(|fence| fence.lang() == "json") {
            let json = fence
                .body_lines()
                .iter()
                .map(NumberedLine::text)
                .collect::<Vec<_>>()
                .join("\n");
            if json.contains("$contract") {
                continue;
            }
            let Ok(schema) = serde_json::from_str::<Value>(&json) else {
                continue;
            };
            if schema.get("additionalProperties").and_then(Value::as_bool) != Some(false) {
                continue;
            }
            if let Some(fields) = schema.get("properties").and_then(Value::as_object) {
                if fields.len() >= 2 {
                    let mut names: Vec<_> = fields.keys().cloned().collect();
                    names.sort_unstable();
                    self.record(path, fence.open_line(), Block::SchemaFields(names));
                }
            }
        }
    }

    fn findings(mut self, get_prompt: impl Fn(&str) -> Option<String>) -> Vec<RawFinding> {
        for path in std::mem::take(&mut self.siblings) {
            if let Some(text) = get_prompt(path) {
                self.add(path, &scan_prompt(&text));
            }
        }
        let mut hits = HashMap::new();
        for files in self
            .matches
            .values()
            .filter(|files| files.len() >= self.min_files)
        {
            for (&path, &line) in files
                .iter()
                .filter(|(path, _)| self.targets.contains(**path))
            {
                hits.entry(path)
                    .and_modify(|hit: &mut (usize, usize)| {
                        // Prefer the earliest match, then the one shared by the most files.
                        if line < hit.0 || (line == hit.0 && files.len() > hit.1) {
                            *hit = (line, files.len());
                        }
                    })
                    .or_insert((line, files.len()));
            }
        }
        hits.into_iter()
            .map(|(path, (line, count))| {
                warn(
                    path,
                    line,
                    DUPLICATED_BLOCK,
                    format!("Rule block or closed-schema field list appears in {count} sibling prompts, including this one."),
                    "Extract a `### record_name` section in `contracts/<domain>.md` and link its heading under `## Dependencies`. In multi-part repos, declare cross-part boundaries under `## Boundaries` in `product/plan.md`.",
                )
            })
            .collect()
    }
}

// Prompt: prompts/cli/arch-graph.prompt.md

//! Read the multi-part product files for the architecture graph: `product/map.md` parts,
//! `product/plan.md` boundaries and the `contracts/world.md` writer table. The graph only reads
//! these tables. Lint and `pdd product` are the ones that check them.

use crate::markdown::{
    csv, find_section_lines, is_separator_row, normalize_boundary_contract_path,
    normalize_repo_path, scan_markdown_links_linear, table_cells,
};
use serde::{Deserialize, Serialize};

pub const MAP_PATH: &str = "product/map.md";
pub const PLAN_PATH: &str = "product/plan.md";
pub const WORLD_PATH: &str = "contracts/world.md";
pub const ARCHITECTURE_PATH: &str = "product/architecture.md";

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ArchPart {
    pub id: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub folder: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub what: Option<String>,
    pub line: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct ArchBoundary {
    pub from: Vec<String>,
    pub to: Vec<String>,
    pub what_crosses: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contracts: Vec<String>,
    pub source: String,
    pub line: usize,
}

/// One row of the `contracts/world.md` writer table, as the graph prints it.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ArchWorldWriter {
    pub key: String,
    pub writer: String,
    pub source: &'static str,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorldWriterRow {
    pub key: String,
    pub writer: String,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MapStoryRow {
    pub id: String,
    pub file_ref: Option<String>,
    pub part: Option<String>,
    pub tag: String,
    pub line: usize,
}

type Row = (usize, Vec<String>);

/// The rows of one Markdown table: the header first, separator rows dropped.
fn collect_table<'a>(lines: impl Iterator<Item = (usize, &'a str)>) -> Vec<Row> {
    let mut rows = Vec::new();
    let mut started = false;
    for (line_no, text) in lines {
        if text.trim_start().starts_with('|') {
            started = true;
            let cells = table_cells(text);
            if !is_separator_row(&cells) {
                rows.push((line_no, cells));
            }
        } else if started {
            break;
        }
    }
    rows
}

fn section_table(text: &str, section: &str) -> Vec<Row> {
    let Some(block) = find_section_lines(text, section, true) else {
        return Vec::new();
    };
    collect_table(block.lines().iter().map(|l| (l.line_no(), l.text())))
}

fn column(header: &[String], names: &[&str]) -> Option<usize> {
    header
        .iter()
        .position(|cell| names.iter().any(|n| cell.eq_ignore_ascii_case(n)))
}

fn cell(row: &[String], idx: Option<usize>) -> Option<String> {
    idx.and_then(|i| row.get(i))
        .map(|c| c.trim().to_string())
        .filter(|c| !c.is_empty() && c != "-")
}

/// A table cell that names a file: plain, in backticks, or as a Markdown link.
fn cell_path(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    let target = match (trimmed.find("]("), trimmed.ends_with(')')) {
        (Some(at), true) => &trimmed[at + 2..trimmed.len() - 1],
        _ => trimmed,
    };
    normalize_repo_path(target)
}

fn boundary_contracts(cell: &str) -> Vec<String> {
    let mut links = Vec::new();
    scan_markdown_links_linear(cell, |_, _, _, target| {
        if let Some(path) = normalize_boundary_contract_path(
            target,
            (!target.starts_with("contracts/")).then_some("product"),
        ) {
            if !links.contains(&path) {
                links.push(path);
            }
        }
    });
    if links.is_empty() {
        let root = cell.trim().trim_matches('`');
        let base = (root.starts_with("../") || root.starts_with("./")).then_some("product");
        links.extend(normalize_boundary_contract_path(root, base));
    }
    links
}

/// `## Parts` in `product/map.md`: `Part`, optional `Folder` and `What it is`.
pub fn parse_parts(map_text: &str) -> Vec<ArchPart> {
    let rows = section_table(map_text, "Parts");
    let Some((_, header)) = rows.first() else {
        return Vec::new();
    };
    let Some(part_col) = column(header, &["Part", "Name"]) else {
        return Vec::new();
    };
    let folder_col = column(header, &["Folder", "Path"]);
    let what_col = column(header, &["What it is", "What", "Description"]);
    let mut parts: Vec<ArchPart> = Vec::new();
    for (line, row) in rows.iter().skip(1) {
        let Some(id) = cell(row, Some(part_col)) else {
            continue;
        };
        if parts.iter().any(|p| p.id == id) {
            continue;
        }
        parts.push(ArchPart {
            id,
            folder: cell(row, folder_col).and_then(|f| cell_path(&f)),
            what: cell(row, what_col),
            line: *line,
        });
    }
    parts
}

fn clean_markdown_cell_label(raw: &str) -> String {
    let mut s = raw.trim();
    if let Some(rest) = s.strip_prefix('[') {
        if let Some((label, tail)) = rest.split_once("](") {
            if tail.ends_with(')') {
                s = label.trim();
            }
        }
    }
    let s = s
        .strip_prefix("**")
        .and_then(|v| v.strip_suffix("**"))
        .or_else(|| s.strip_prefix("__").and_then(|v| v.strip_suffix("__")))
        .unwrap_or(s)
        .trim();
    s.trim_matches('`').trim().to_string()
}

fn extract_story_markdown_path(raw: &str) -> Option<String> {
    let mut found: Option<String> = None;
    scan_markdown_links_linear(raw, |_, _, _, target| {
        if found.is_some() {
            return;
        }
        let target = target.split('#').next().unwrap_or(target).trim();
        let resolved = if target.starts_with("../") || target.starts_with("./") {
            pdd_infra::path::join_posix("product", target)
        } else {
            target.to_string()
        };
        if let Some(norm) = normalize_repo_path(&resolved) {
            if norm.ends_with(".md") {
                found = Some(norm);
            }
        }
    });
    if found.is_some() {
        return found;
    }
    let cleaned = raw.trim().trim_matches('`').trim();
    if cleaned.ends_with(".md") && !cleaned.contains(char::is_whitespace) {
        let resolved = if cleaned.starts_with("../") || cleaned.starts_with("./") {
            pdd_infra::path::join_posix("product", cleaned)
        } else {
            cleaned.to_string()
        };
        return normalize_repo_path(&resolved);
    }
    None
}

/// `## Stories` in `product/map.md`: `Id`, `Part`, `Story`, `Tag` (`CORE` / `LATER`), optional `File`.
pub fn parse_map_stories(map_text: &str) -> Vec<MapStoryRow> {
    let rows = section_table(map_text, "Stories");
    let Some((_, header)) = rows.first() else {
        return Vec::new();
    };
    let id_col = column(header, &["Id", "ID", "Story ID", "Key"]);
    let file_col = column(header, &["File", "Path", "Story file"]);
    let tag_col = column(header, &["Tag", "Scope", "Priority", "Tier"]);
    let (Some(tag_col), true) = (tag_col, id_col.is_some() || file_col.is_some()) else {
        return Vec::new();
    };
    let part_col = column(header, &["Part", "Module", "Area"]);
    let story_col = column(header, &["Story", "Title", "Description", "Summary"]);
    let mut out = Vec::new();
    for (line, row) in rows.iter().skip(1) {
        let Some(raw_tag) = cell(row, Some(tag_col)) else {
            continue;
        };
        let tag = clean_markdown_cell_label(&raw_tag);
        if tag.is_empty() {
            continue;
        }
        let raw_id = cell(row, id_col);
        let raw_file = cell(row, file_col);
        let raw_story = cell(row, story_col);
        let file_ref = raw_file
            .as_deref()
            .and_then(extract_story_markdown_path)
            .or_else(|| raw_id.as_deref().and_then(extract_story_markdown_path))
            .or_else(|| raw_story.as_deref().and_then(extract_story_markdown_path));
        let id = raw_id
            .as_deref()
            .map(clean_markdown_cell_label)
            .filter(|s| !s.is_empty())
            .or_else(|| file_ref.clone());
        let Some(id) = id else {
            continue;
        };
        out.push(MapStoryRow {
            id,
            file_ref,
            part: cell(row, part_col).map(|p| clean_markdown_cell_label(&p)),
            tag,
            line: *line,
        });
    }
    out
}

/// `## Boundaries` in `product/plan.md`: `From | To | What crosses | Contract`.
pub fn parse_boundaries(plan_text: &str) -> Vec<ArchBoundary> {
    let rows = section_table(plan_text, "Boundaries");
    let Some((_, header)) = rows.first() else {
        return Vec::new();
    };
    let (Some(from_col), Some(to_col)) = (column(header, &["From"]), column(header, &["To"]))
    else {
        return Vec::new();
    };
    let what_col = column(header, &["What crosses", "Crosses", "What"]);
    let contract_col = column(header, &["Contract"]);
    rows.iter()
        .skip(1)
        .filter_map(|(line, row)| {
            let mut contracts =
                cell(row, contract_col).map_or_else(Vec::new, |c| boundary_contracts(&c));
            let contract = contracts.first().cloned();
            if contracts.len() == 1 {
                contracts.clear();
            }
            Some(ArchBoundary {
                from: csv(&cell(row, Some(from_col))?),
                to: csv(&cell(row, Some(to_col))?),
                what_crosses: cell(row, what_col).unwrap_or_default(),
                contract,
                contracts,
                source: PLAN_PATH.to_string(),
                line: *line,
            })
        })
        .collect()
}

/// The `Key | Writer` table in `contracts/world.md`, outside code fences. With no such table,
/// or more than one, there are no rows: the graph does not guess which table is meant.
pub fn parse_world_writers(world_text: &str) -> Vec<WorldWriterRow> {
    let mut tables: Vec<Vec<Row>> = Vec::new();
    let mut current: Vec<Row> = Vec::new();
    let mut fence: Option<(char, usize)> = None;
    for (idx, raw) in world_text.split('\n').enumerate() {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        let first = trimmed.chars().next().filter(|c| *c == '`' || *c == '~');
        let run = first.map_or(0, |ch| trimmed.chars().take_while(|c| *c == ch).count());
        if let (Some(ch), true) = (first, indent <= 3 && run >= 3) {
            match fence {
                None => fence = Some((ch, run)),
                Some((open, len)) if open == ch && run >= len => fence = None,
                _ => {}
            }
            if !current.is_empty() {
                tables.push(std::mem::take(&mut current));
            }
            continue;
        }
        if fence.is_some() {
            continue;
        }
        if trimmed.starts_with('|') {
            let cells = table_cells(line);
            if !is_separator_row(&cells) {
                current.push((idx + 1, cells));
            }
        } else if !current.is_empty() {
            tables.push(std::mem::take(&mut current));
        }
    }
    if !current.is_empty() {
        tables.push(current);
    }
    let mut matches = tables.into_iter().filter(|rows| {
        rows.first()
            .is_some_and(|(_, h)| column(h, &["Key"]).is_some() && column(h, &["Writer"]).is_some())
    });
    let (Some(table), None) = (matches.next(), matches.next()) else {
        return Vec::new();
    };
    let header = &table[0].1;
    let key_col = column(header, &["Key"]);
    let writer_col = column(header, &["Writer"]);
    table
        .iter()
        .skip(1)
        .filter_map(|(line, row)| {
            Some(WorldWriterRow {
                key: cell(row, key_col)?,
                writer: cell(row, writer_col)?,
                line: *line,
            })
        })
        .collect()
}

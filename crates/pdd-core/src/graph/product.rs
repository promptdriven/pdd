// Prompt: prompts/cli/arch-graph.prompt.md

//! Read the multi-part product files for the architecture graph: `product/map.md` parts,
//! `product/plan.md` boundaries and the `contracts/world.md` writer table. The graph only reads
//! these tables. Lint and `pdd product` are the ones that check them.

use crate::markdown::{
    csv, find_section_lines, is_separator_row, normalize_repo_path, table_cells,
};
use pdd_infra::path::{normalize_posix_path, posix_dirname};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::sync::OnceLock;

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

fn resolve_contract_path(raw: &str) -> Option<String> {
    let path = raw.split('#').next()?.trim();
    if !path.ends_with(".md")
        || path.contains(['\\', ':', '`', '[', ']', '<', '>'])
        || path.chars().any(char::is_control)
        || path
            .split('/')
            .any(|segment| segment.eq_ignore_ascii_case(".git"))
    {
        return None;
    }
    let mut candidate = path;
    while let Some(rest) = candidate.strip_prefix("./") {
        candidate = rest;
    }
    if candidate.starts_with("../") {
        let resolved = normalize_posix_path(&format!("{}/{candidate}", posix_dirname(PLAN_PATH)));
        return normalize_repo_path(&resolved);
    }
    normalize_repo_path(candidate)
}

fn contract_references(cell: &str) -> Vec<String> {
    static REFERENCES: OnceLock<Regex> = OnceLock::new();
    // Match whole links and code spans so their labels and contents are not split into tokens.
    let references = REFERENCES.get_or_init(|| {
        Regex::new(
            r#"(?x)
            \[[^\[\]]*\]\(\s*(?:<(?P<angle>[^<>]*)>|(?P<link>[^\s()<>]*))
                (?:\s+(?:"[^"]*"|'[^']*'|\([^()]*\)))?\s*\)
            | `(?P<code>[^`]*)`
            | (?P<plain>[^\s,;|()\[\]<>`]+)
            "#,
        )
        .expect("boundary contract references")
    });
    let mut seen = HashSet::new();
    references
        .captures_iter(cell)
        .filter_map(|reference| {
            let target = ["angle", "link", "code"]
                .into_iter()
                .find_map(|name| reference.name(name).map(|capture| capture.as_str()))
                .or_else(|| {
                    reference
                        .name("plain")
                        .map(|capture| capture.as_str().trim_end_matches('.'))
                })?;
            resolve_contract_path(target)
        })
        .filter(|path| seen.insert(path.clone()))
        .collect()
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
    let contract_col = column(header, &["Contract", "Contracts"]);
    rows.iter()
        .skip(1)
        .filter_map(|(line, row)| {
            let mut contracts = cell(row, contract_col)
                .map(|cell| contract_references(&cell))
                .unwrap_or_default();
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundary_reference_cells() {
        for (cell, expected) in [
            ("[one](../contracts/one.md)", Some("contracts/one.md")),
            (
                "[one](<../contracts/one.md> \"title\")",
                Some("contracts/one.md"),
            ),
            (
                "[one](../contracts/one.md \"title (detail)\").",
                Some("contracts/one.md"),
            ),
            ("[章](../contracts/章.md#節)", Some("contracts/章.md")),
            ("[one](../../contracts/one.md)", None),
            ("[one](../contracts/../../one.md)", None),
            ("[one](/contracts/one.md)", None),
            (r"C:\contracts\one.md", None),
            ("C:/contracts/one.md", None),
            ("[one.md](../contracts/one.txt)", None),
            ("#one.md", None),
            ("[one](#one.md)", None),
            ("", None),
            ("-", None),
        ] {
            let plan = format!("## Boundaries\r\n\r\n| From | To | Contracts |\r\n| --- | --- | --- |\r\n| part-a | part-b | {cell} |\r\n");
            let rows = parse_boundaries(&plan);
            assert_eq!(rows.len(), 1, "{cell}");
            assert_eq!(rows[0].contract.as_deref(), expected, "{cell}");
        }
    }
}

// Prompt: prompts/cli/arch-draw.prompt.md

//! Pure renderer for the drawn parts of `product/architecture.md` and each
//! topic contract's `## Entity map`. It reads only the graph and the texts it
//! is given; the loader and `pdd product draw` live in `pdd-product`.

use super::ArchGraph;
use crate::discovery::contract_sections::{heading_slug, MarkdownSections};
use crate::markdown::{is_separator_row, scan_markdown_links_linear, table_cells};
use pdd_infra::path::{join_posix, normalize_posix_path, posix_basename, posix_dirname};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// The command that redraws the pictures. Every message names it from here.
pub const DRAW_COMMAND: &str = "pdd product draw";
/// A picture with more nodes is drawn at the part level.
pub const MAX_NODES: usize = 40;
pub const ARCHITECTURE_PATH: &str = "product/architecture.md";
pub const ENTITY_MAP: &str = "Entity map";
/// The drawn sections of `product/architecture.md`, in order.
pub const DRAWN_SECTIONS: [&str; 3] = ["The whole product", "Inside each part", "Saved data"];

const MAP_PATH: &str = "product/map.md";
const PLAN_PATH: &str = "product/plan.md";
const WORLD_PATH: &str = "contracts/world.md";

/// What the drawing reads: the graph and the text of each contract file.
pub struct DrawInputs<'a> {
    pub graph: &'a ArchGraph,
    /// Repo path -> text of each contract file and of `product/map.md` and
    /// `product/plan.md` when readable.
    pub texts: BTreeMap<String, String>,
}

/// A drawn file and a short summary of its pictures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Drawn {
    pub text: String,
    pub summary: Vec<String>,
}

// ---------------------------------------------------------------- splicing

/// Lines split at LF only, so CR stays with its line and bytes round-trip.
struct Doc {
    lines: Vec<String>,
    crlf: bool,
    /// Line count of the file as read, to report its line numbers.
    original_len: usize,
}

impl Doc {
    fn parse(text: &str) -> Result<Self, String> {
        let bytes = text.as_bytes();
        if bytes
            .iter()
            .enumerate()
            .any(|(i, &b)| b == b'\r' && bytes.get(i + 1) != Some(&b'\n'))
        {
            return Err("it has a lone carriage return, so PDD cannot place the drawing".into());
        }
        let lines: Vec<String> = text.split('\n').map(str::to_string).collect();
        Ok(Self {
            original_len: lines.len(),
            lines,
            crlf: text.contains("\r\n"),
        })
    }

    fn text(&self) -> String {
        self.lines.join("\n")
    }

    fn line(&self, text: &str) -> String {
        if self.crlf {
            format!("{text}\r")
        } else {
            text.to_string()
        }
    }

    /// HTML comment blocks of the file, from the CR-free lines.
    fn comment_blocks(&self) -> Vec<CommentBlock> {
        let lines: Vec<&str> = self
            .lines
            .iter()
            .map(|l| l.strip_suffix('\r').unwrap_or(l))
            .collect();
        html_comment_blocks(&lines)
    }

    /// The 1-based line, in the file as read, of the current line `index`
    /// when only lines before it were changed.
    fn line_as_read(&self, index: usize) -> usize {
        self.original_len - (self.lines.len() - index) + 1
    }

    /// Refuse to write at or after a place an unclosed comment hides.
    fn guard(&self, before: usize) -> Result<(), String> {
        match self
            .comment_blocks()
            .iter()
            .find(|b| !b.closed && b.start < before)
        {
            // Only the last block can be unclosed, and it runs to the end of
            // the file, so count its line from the end: earlier edits do not
            // move that distance.
            Some(b) => Err(format!(
                "line {} opens an HTML comment that is never closed, so PDD cannot place the drawing",
                self.line_as_read(b.start)
            )),
            None => Ok(()),
        }
    }

    /// `(heading line, section end, H2 title)` of each ATX level-1 or level-2
    /// heading outside fences and HTML comment blocks. A section ends at the
    /// next such heading. H1 headings carry an empty title.
    fn top_headings(&self) -> Vec<(usize, usize, String)> {
        let text = self.text();
        let sections = MarkdownSections::new(&text);
        let blocks = self.comment_blocks();
        let in_comment = |line: usize| blocks.iter().any(|b| b.start <= line && line < b.end);
        let tops: Vec<(usize, String)> = sections
            .outline()
            .into_iter()
            .filter(|h| h.level <= 2 && !in_comment(h.line))
            .map(|h| (h.line, if h.level == 2 { h.title } else { String::new() }))
            .collect();
        let total = sections.lines().len();
        tops.iter()
            .enumerate()
            .map(|(i, (line, title))| {
                let end = tops.get(i + 1).map_or(total, |(next, _)| *next);
                (*line, end, title.clone())
            })
            .collect()
    }

    fn find_h2(&self, title: &str) -> Option<(usize, usize)> {
        self.top_headings()
            .into_iter()
            .find(|(_, _, t)| t.eq_ignore_ascii_case(title))
            .map(|(line, end, _)| (line, end))
    }

    fn body_lines(&self, body: &str) -> Vec<String> {
        body.trim_end_matches('\n')
            .split('\n')
            .map(|l| self.line(l))
            .collect()
    }

    /// Replace the body between the heading at `line` and `end`. Top-level
    /// HTML comment blocks of the old body are written again, byte for byte,
    /// right after the drawing.
    fn replace_body(&mut self, line: usize, end: usize, body: &str) -> Result<(), String> {
        self.guard(end)?;
        let mut new = vec![self.line("")];
        new.extend(self.body_lines(body));
        for block in self.comment_blocks() {
            if block.start > line && block.end <= end {
                new.push(self.line(""));
                new.extend(self.lines[block.start..block.end].iter().cloned());
            }
        }
        if end < self.lines.len() {
            new.push(self.line(""));
        } else {
            // The file ends in this section: keep exactly one final newline.
            new.push(String::new());
        }
        self.lines.splice(line + 1..end, new);
        Ok(())
    }

    /// Insert a new `## title` section before line `at`, or append it at the
    /// end of the file when `at` is `None`.
    fn insert_section(&mut self, at: Option<usize>, title: &str, body: &str) -> Result<(), String> {
        self.guard(at.unwrap_or(self.lines.len()))?;
        let mut new = Vec::new();
        if let Some(at) = at.filter(|at| *at < self.lines.len()) {
            new.push(self.line(&format!("## {title}")));
            new.push(self.line(""));
            new.extend(self.body_lines(body));
            new.push(self.line(""));
            self.lines.splice(at..at, new);
            return Ok(());
        }
        // Append: keep the file's final newline (the trailing empty line) as
        // the end of the new section, and separate it from earlier text.
        let ends_with_newline = self.lines.last().is_some_and(String::is_empty);
        let at = if ends_with_newline {
            self.lines.len() - 1
        } else {
            self.lines.len()
        };
        if at > 0 {
            if !ends_with_newline && self.crlf {
                // End people's last line the way the file ends its lines.
                if let Some(last) = self.lines.last_mut() {
                    last.push('\r');
                }
            }
            new.push(self.line(""));
        }
        new.push(self.line(&format!("## {title}")));
        new.push(self.line(""));
        new.extend(self.body_lines(body));
        if !ends_with_newline {
            new.push(String::new());
        }
        self.lines.splice(at..at, new);
        Ok(())
    }
}

/// One HTML comment block: lines `start..end`; `closed` is false when no
/// `-->` ends it, so it runs to the end of the file.
struct CommentBlock {
    start: usize,
    end: usize,
    closed: bool,
}

/// HTML comment blocks (a line starting with `<!--` after up to 3 spaces,
/// through the line holding `-->`), outside code fences.
fn html_comment_blocks(lines: &[&str]) -> Vec<CommentBlock> {
    let mut out: Vec<CommentBlock> = Vec::new();
    let mut fence: Option<(char, usize)> = None;
    let mut open: Option<usize> = None;
    for (index, line) in lines.iter().enumerate() {
        if let Some(start) = open {
            if line.contains("-->") {
                out.push(CommentBlock {
                    start,
                    end: index + 1,
                    closed: true,
                });
                open = None;
            }
            continue;
        }
        let indent = line.len() - line.trim_start_matches(' ').len();
        let rest = line.trim_start_matches(' ');
        if indent <= 3 {
            let marker: String = rest
                .chars()
                .take_while(|c| *c == '`' || *c == '~')
                .collect();
            let ch = marker.chars().next();
            if marker.len() >= 3 && marker.chars().all(|c| Some(c) == ch) {
                let ch = ch.unwrap_or('`');
                match fence {
                    None if !(ch == '`' && rest[marker.len()..].contains('`')) => {
                        fence = Some((ch, marker.len()));
                    }
                    Some((open_ch, len))
                        if open_ch == ch
                            && marker.len() >= len
                            && rest[marker.len()..].trim().is_empty() =>
                    {
                        fence = None;
                    }
                    _ => {}
                }
                continue;
            }
        }
        if fence.is_none() && indent <= 3 && rest.starts_with("<!--") {
            if rest[4..].contains("-->") {
                out.push(CommentBlock {
                    start: index,
                    end: index + 1,
                    closed: true,
                });
            } else {
                open = Some(index);
            }
        }
    }
    if let Some(start) = open {
        out.push(CommentBlock {
            start,
            end: lines.len(),
            closed: false,
        });
    }
    out
}

// ---------------------------------------------------------------- Mermaid helpers

fn ident(name: &str) -> String {
    let mut out: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert(0, '_');
    }
    out
}

fn label(text: &str) -> String {
    let one_line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    format!(
        "\"{}\"",
        one_line.replace('"', "#quot;").replace('`', "#96;")
    )
}

fn cell(text: &str) -> String {
    text.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .replace('|', "\\|")
}

/// Stable, unique Mermaid ids, assigned in call order.
#[derive(Default)]
struct Ids {
    used: BTreeSet<String>,
    given: BTreeMap<(String, String), String>,
}

impl Ids {
    fn get(&mut self, prefix: &str, name: &str) -> String {
        let key = (prefix.to_string(), name.to_string());
        if let Some(id) = self.given.get(&key) {
            return id.clone();
        }
        let base = format!("{prefix}_{}", ident(&name.to_lowercase()));
        let mut id = base.clone();
        let mut n = 2;
        while !self.used.insert(id.clone()) {
            id = format!("{base}_{n}");
            n += 1;
        }
        self.given.insert(key, id.clone());
        id
    }
}

fn plural(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

// ---------------------------------------------------------------- entity maps

struct Field {
    name: String,
    ty: String,
    rules: String,
}

struct Entity {
    title: String,
    outline_index: usize,
    fields: Vec<Field>,
}

/// Entities of one contract file: `###` headings under Records or Messages
/// that have a field table.
fn read_entities(sections: &MarkdownSections) -> Vec<Entity> {
    let outline = sections.outline();
    let lines = sections.lines();
    let mut out = Vec::new();
    for group in outline.iter().filter(|h| {
        h.level == 2
            && (h.title.eq_ignore_ascii_case("Records") || h.title.eq_ignore_ascii_case("Messages"))
    }) {
        for (index, heading) in outline.iter().enumerate() {
            if heading.level != 3 || heading.line <= group.line || heading.line >= group.end {
                continue;
            }
            let stop = outline
                .get(index + 1)
                .map_or(heading.end, |next| next.line.min(heading.end));
            let body = &lines[heading.line + 1..stop.max(heading.line + 1)];
            if let Some(fields) = field_table(body) {
                out.push(Entity {
                    title: heading.title.clone(),
                    outline_index: index,
                    fields,
                });
            }
        }
    }
    out
}

/// The first table whose header has a `Field` column.
fn field_table(lines: &[&str]) -> Option<Vec<Field>> {
    let mut i = 0;
    while i < lines.len() {
        if !lines[i].trim_start().starts_with('|') {
            i += 1;
            continue;
        }
        let start = i;
        while i < lines.len() && lines[i].trim_start().starts_with('|') {
            i += 1;
        }
        let header = table_cells(lines[start]);
        let col = |name: &str| header.iter().position(|h| h.eq_ignore_ascii_case(name));
        let Some(field_col) = col("Field") else {
            continue;
        };
        let (type_col, rules_col) = (col("Type"), col("Rules"));
        let fields = lines[start + 1..i]
            .iter()
            .map(|line| table_cells(line))
            .filter(|cells| !is_separator_row(cells))
            .filter_map(|cells| {
                let get =
                    |c: Option<usize>| c.and_then(|c| cells.get(c)).cloned().unwrap_or_default();
                let name = get(Some(field_col));
                (!name.is_empty()).then(|| Field {
                    name,
                    ty: get(type_col),
                    rules: get(rules_col),
                })
            })
            .collect();
        return Some(fields);
    }
    None
}

/// The entity a Rules link selects: `(name)` of an entity heading in the
/// linked file.
fn link_target(
    from: &str,
    target: &str,
    own: (&MarkdownSections, &[Entity]),
    others: &BTreeMap<String, String>,
) -> Option<String> {
    let target = target.trim().trim_start_matches('<').trim_end_matches('>');
    let (path, anchor) = target.split_once('#')?;
    if anchor.trim().is_empty() || path.contains("://") || path.starts_with('/') {
        return None;
    }
    let find = |sections: &MarkdownSections, entities: &[Entity]| {
        let index = sections.select_heading(anchor)?;
        entities
            .iter()
            .find(|e| e.outline_index == index)
            .map(|e| e.title.clone())
    };
    if path.is_empty() {
        return find(own.0, own.1);
    }
    let resolved = normalize_posix_path(&join_posix(posix_dirname(from), path));
    if resolved == from {
        return find(own.0, own.1);
    }
    let text = others.get(&resolved)?;
    let sections = MarkdownSections::new(text);
    let entities = read_entities(&sections);
    find(&sections, &entities)
}

/// Draw the `## Entity map` of one contract file. `None` when the file has
/// neither an Entity map heading nor an entity table.
pub fn draw_entity_map(
    path: &str,
    text: &str,
    contracts: &BTreeMap<String, String>,
) -> Option<Result<Drawn, String>> {
    let sections = MarkdownSections::new(text);
    let entities = read_entities(&sections);
    let outline = sections.outline();
    let has_heading = outline
        .iter()
        .any(|h| h.level == 2 && h.title.eq_ignore_ascii_case(ENTITY_MAP));
    if !has_heading && entities.is_empty() {
        return None;
    }
    let source = outline
        .iter()
        .find(|h| {
            h.level == 2
                && (h.title.eq_ignore_ascii_case("Records")
                    || h.title.eq_ignore_ascii_case("Messages"))
        })
        .map(|h| h.slug.clone());

    let mut body = match &source {
        Some(slug) => format!("*Drawn by PDD from [the tables below](#{slug}).*\n\n"),
        None => "*Drawn by PDD from the tables below.*\n\n".to_string(),
    };
    let mut names = BTreeSet::new();
    if entities.is_empty() {
        body.push_str("No entity tables yet.\n");
    } else {
        let mut relations = BTreeSet::new();
        for entity in &entities {
            names.insert(ident(&entity.title));
            for field in &entity.fields {
                scan_markdown_links_linear(&field.rules, |_, _, _, target| {
                    if let Some(to) = link_target(path, target, (&sections, &entities), contracts) {
                        relations.insert((ident(&entity.title), ident(&to), field.name.clone()));
                    }
                });
            }
        }
        body.push_str("```mermaid\nerDiagram\n");
        for entity in &entities {
            let fields: Vec<&Field> = entity
                .fields
                .iter()
                .filter(|f| !f.name.contains('.') && !f.name.contains('['))
                .collect();
            if fields.is_empty() {
                let _ = writeln!(body, "  {}", ident(&entity.title));
                continue;
            }
            let _ = writeln!(body, "  {} {{", ident(&entity.title));
            for field in fields {
                let ty = if field.ty.is_empty() {
                    "any"
                } else {
                    &field.ty
                };
                let _ = writeln!(body, "    {} {}", ident(ty), ident(&field.name));
            }
            body.push_str("  }\n");
        }
        for (from, to, field) in &relations {
            names.insert(to.clone());
            let _ = writeln!(body, "  {from} }}o--|| {to} : {}", label(field));
        }
        body.push_str("```\n");
    }

    let summary = vec![format!(
        "entity map {}",
        plural(names.len(), "entity", "entities")
    )];
    let mut doc = match Doc::parse(text) {
        Ok(doc) => doc,
        Err(reason) => return Some(Err(reason)),
    };
    let placed = if let Some((line, end)) = doc.find_h2(ENTITY_MAP) {
        doc.replace_body(line, end, &body)
    } else {
        let at = doc
            .top_headings()
            .into_iter()
            .find(|(_, _, t)| {
                t.eq_ignore_ascii_case("Records") || t.eq_ignore_ascii_case("Messages")
            })
            .map(|(line, _, _)| line);
        doc.insert_section(at, ENTITY_MAP, &body)
    };
    if let Err(reason) = placed {
        return Some(Err(reason));
    }
    Some(Ok(Drawn {
        text: doc.text(),
        summary,
    }))
}

// ---------------------------------------------------------------- architecture

fn rel(path: &str) -> String {
    // product/architecture.md is one folder below the root.
    format!("../{path}")
}

fn link(text: &str, target: &str) -> String {
    format!("[{}]({target})", text.replace(['[', ']'], ""))
}

struct Arch<'a> {
    graph: &'a ArchGraph,
    contracts: &'a BTreeMap<String, String>,
    parts: BTreeSet<String>,
    /// `(from, to)` -> boundary row count.
    pairs: BTreeMap<(String, String), usize>,
}

impl<'a> Arch<'a> {
    fn new(inputs: &'a DrawInputs<'a>) -> Self {
        let graph = inputs.graph;
        let mut pairs = BTreeMap::new();
        for b in &graph.boundaries {
            if b.from.is_empty() || b.to.is_empty() {
                continue;
            }
            *pairs.entry((b.from.clone(), b.to.clone())).or_insert(0) += 1;
        }
        Self {
            graph,
            contracts: &inputs.texts,
            parts: graph.parts.iter().map(|p| p.name.clone()).collect(),
            pairs,
        }
    }

    fn part_link(&self, name: &str) -> String {
        if self.parts.contains(name) {
            link(name, &format!("#{}", heading_slug(name)))
        } else {
            cell(name)
        }
    }

    fn warnings(&self, file: &str) -> String {
        self.graph
            .warnings
            .iter()
            .filter(|w| w.starts_with(file))
            .map(|w| format!("PDD could not read {}\n\n", w.trim_end()))
            .collect()
    }

    fn prompts(&self, part: Option<&str>) -> Vec<&'a super::GraphNode> {
        self.graph
            .nodes
            .iter()
            .filter(|n| n.kind == "prompt" && n.part.as_deref() == part)
            .collect()
    }

    fn keys_of(&self, part: &str) -> Vec<&'a super::GraphWorldWriter> {
        self.graph
            .world_writers
            .iter()
            .filter(|w| w.part.as_deref() == Some(part))
            .collect()
    }

    fn callers(&self, to: &str) -> Vec<String> {
        self.pairs
            .keys()
            .filter(|(f, t)| t == to && f != to)
            .map(|(f, _)| f.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    fn callees(&self, from: &str) -> Vec<String> {
        self.pairs
            .keys()
            .filter(|(f, t)| f == from && t != from)
            .map(|(_, t)| t.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    /// Parts that every other part calls, when there are at least 4 parts.
    fn shared(&self) -> BTreeSet<String> {
        if self.parts.len() < 4 {
            return BTreeSet::new();
        }
        self.parts
            .iter()
            .filter(|p| {
                let callers: BTreeSet<String> = self.callers(p).into_iter().collect();
                self.parts
                    .iter()
                    .filter(|o| o != p)
                    .all(|o| callers.contains(o))
            })
            .cloned()
            .collect()
    }

    fn record_title(&self, path: &str, anchor: Option<&str>) -> String {
        anchor
            .and_then(|a| {
                let text = self.contracts.get(path)?;
                let sections = MarkdownSections::new(text);
                let index = sections.select_heading(a)?;
                sections.outline().get(index).map(|h| h.title.clone())
            })
            .or_else(|| anchor.map(str::to_string))
            .unwrap_or_else(|| posix_basename(path).to_string())
    }

    fn record_link(&self, path: &str, anchor: Option<&str>) -> String {
        let target = match anchor {
            Some(a) => format!("{}#{a}", rel(path)),
            None => rel(path),
        };
        link(&self.record_title(path, anchor), &target)
    }

    fn key_link(&self, w: &super::GraphWorldWriter) -> String {
        match w.records.first() {
            Some(r) => {
                let target = match &r.anchor {
                    Some(a) => format!("{}#{a}", rel(&r.path)),
                    None => rel(&r.path),
                };
                link(&w.key, &target)
            }
            None => cell(&w.key),
        }
    }

    /// A link to `path` (relative to `product/`) with the anchor of the
    /// heading the graph's reader read, or no anchor when there is none.
    fn source_link(&self, text: &str, path: &str, target: &str) -> String {
        let anchor = self.contracts.get(path).and_then(|body| {
            let sections = MarkdownSections::new(body);
            let outline = sections.outline();
            let heading = if path == WORLD_PATH {
                let row = self.graph.world_writers.iter().map(|w| w.line).min()?;
                outline.iter().rev().find(|h| h.line + 1 < row)
            } else {
                let title = if path == MAP_PATH {
                    "Parts"
                } else {
                    "Boundaries"
                };
                outline
                    .iter()
                    .find(|h| h.level == 2 && h.title.eq_ignore_ascii_case(title))
            };
            heading.map(|h| h.slug.clone()).filter(|s| !s.is_empty())
        });
        match anchor {
            Some(anchor) => link(text, &format!("{target}#{anchor}")),
            None => link(text, target),
        }
    }

    fn map_link(&self) -> String {
        self.source_link("map.md", MAP_PATH, "map.md")
    }

    fn plan_link(&self) -> String {
        self.source_link("plan.md", PLAN_PATH, "plan.md")
    }

    fn world_link(&self) -> String {
        self.source_link("who writes what", WORLD_PATH, "../contracts/world.md")
    }

    fn whole_product(&self) -> (String, usize) {
        let mut out = format!(
            "*Drawn by PDD from the parts in {} and the Boundaries table in {}.*\n\n{}{}",
            self.map_link(),
            self.plan_link(),
            self.warnings(MAP_PATH),
            self.warnings(PLAN_PATH)
        );
        if self.parts.is_empty() && self.pairs.is_empty() {
            out.push_str("No parts in map.md and no boundaries in plan.md yet.\n");
            return (out, 0);
        }
        let shared = self.shared();
        let mut ids = Ids::default();
        let externals: BTreeSet<&String> = self
            .pairs
            .keys()
            .flat_map(|(f, t)| [f, t])
            .filter(|n| !self.parts.contains(*n))
            .collect();
        let mut nodes = 0;
        out.push_str("```mermaid\nflowchart LR\n");
        for part in &self.parts {
            let _ = writeln!(out, "  {}[{}]", ids.get("p", part), label(part));
            nodes += 1;
        }
        for name in &externals {
            let _ = writeln!(out, "  {}([{}])", ids.get("x", name), label(name));
            nodes += 1;
        }
        if !shared.is_empty() {
            let _ = writeln!(out, "  every([{}])", label("every other part"));
            nodes += 1;
        }
        for ((from, to), count) in &self.pairs {
            if from == to || (shared.contains(to) && self.parts.contains(from)) {
                continue;
            }
            let id =
                |n: &str, ids: &mut Ids| ids.get(if self.parts.contains(n) { "p" } else { "x" }, n);
            let (a, b) = (id(from, &mut ids), id(to, &mut ids));
            if *count > 1 {
                let _ = writeln!(out, "  {a} -->|{}| {b}", label(&format!("×{count}")));
            } else {
                let _ = writeln!(out, "  {a} --> {b}");
            }
        }
        for to in &shared {
            let _ = writeln!(
                out,
                "  every -.->|{}| {}",
                label(&plural(self.parts.len() - 1, "part", "parts")),
                ids.get("p", to)
            );
        }
        out.push_str("```\n\n");
        if !shared.is_empty() {
            let names: Vec<&str> = shared.iter().map(String::as_str).collect();
            let _ = writeln!(
                out,
                "Every other part calls {}, so those arrows are drawn once.\n",
                names.join(" and ")
            );
        }
        if !self.parts.is_empty() {
            out.push_str(
                "| Part | What it is | Prompts | Saved keys | Calls |\n|---|---|---|---|---|\n",
            );
            for part in &self.graph.parts {
                let calls: Vec<String> = self
                    .callees(&part.name)
                    .iter()
                    .map(|c| self.part_link(c))
                    .collect();
                let _ = writeln!(
                    out,
                    "| {} | {} | {} | {} | {} |",
                    self.part_link(&part.name),
                    cell(&part.description),
                    self.prompts(Some(&part.name)).len(),
                    self.keys_of(&part.name).len(),
                    if calls.is_empty() {
                        "—".to_string()
                    } else {
                        calls.join(", ")
                    }
                );
            }
        }
        (out, nodes)
    }

    fn prompt_table(&self, prompts: &[&super::GraphNode]) -> String {
        if prompts.is_empty() {
            return "No prompts yet.\n".to_string();
        }
        let mut out = String::from("| Prompt | What it does |\n|---|---|\n");
        for p in prompts {
            let name = p.display_name.clone().unwrap_or_else(|| p.id.clone());
            let what = p.summary.as_deref().or(p.title.as_deref()).unwrap_or("");
            let _ = writeln!(out, "| {} | {} |", link(&name, &rel(&p.id)), cell(what));
        }
        out
    }

    fn inside_each_part(&self) -> (String, Vec<usize>) {
        let mut out = format!(
            "*Drawn by PDD from the parts in {}, the Boundaries table in {} and {}.*\n\n{}",
            self.map_link(),
            self.plan_link(),
            self.world_link(),
            self.warnings(MAP_PATH)
        );
        if self.parts.is_empty() {
            out.push_str("No parts in map.md yet.\n");
            return (out, Vec::new());
        }
        let mut sizes = Vec::new();
        for part in &self.graph.parts {
            let name = &part.name;
            let callers = self.callers(name);
            let callees = self.callees(name);
            let keys = self.keys_of(name);
            let mut ids = Ids::default();
            let detailed = 1 + callers.len() + callees.len() + keys.len() <= MAX_NODES;
            let nodes = 1
                + callers.len()
                + callees.len()
                + if detailed {
                    keys.len()
                } else {
                    usize::from(!keys.is_empty())
                };
            sizes.push(nodes);
            let _ = writeln!(out, "### {name}\n");
            if !part.description.is_empty() {
                let _ = writeln!(out, "{}\n", part.description.trim());
            }
            out.push_str("```mermaid\nflowchart LR\n");
            if !callers.is_empty() {
                let _ = writeln!(out, "  subgraph callers[{}]", label("called by"));
                for c in &callers {
                    let _ = writeln!(out, "    {}[{}]", ids.get("in", c), label(c));
                }
                out.push_str("  end\n");
            }
            let prompts = self.prompts(Some(name));
            let _ = writeln!(
                out,
                "  part[{}]",
                label(&format!(
                    "{name} · {}",
                    plural(prompts.len(), "prompt", "prompts")
                ))
            );
            if !keys.is_empty() {
                let _ = writeln!(
                    out,
                    "  subgraph writes[{}]",
                    label("writes · nobody else does")
                );
                if detailed {
                    for k in &keys {
                        let _ = writeln!(out, "    {}[({})]", ids.get("k", &k.key), label(&k.key));
                    }
                } else {
                    let _ = writeln!(
                        out,
                        "    k_all[({})]",
                        label(&plural(keys.len(), "saved key", "saved keys"))
                    );
                }
                out.push_str("  end\n");
            }
            if !callees.is_empty() {
                let _ = writeln!(out, "  subgraph callees[{}]", label("calls"));
                for c in &callees {
                    let _ = writeln!(out, "    {}[{}]", ids.get("out", c), label(c));
                }
                out.push_str("  end\n");
            }
            if !callers.is_empty() {
                out.push_str("  callers --> part\n");
            }
            if !keys.is_empty() {
                out.push_str("  part --> writes\n");
            }
            if !callees.is_empty() {
                out.push_str("  part --> callees\n");
            }
            out.push_str("```\n\n");
            let list = |items: Vec<String>| {
                if items.is_empty() {
                    "—".to_string()
                } else {
                    items.join(", ")
                }
            };
            let _ = writeln!(
                out,
                "| Link | Parts and records |\n|---|---|\n| Called by | {} |\n| Calls | {} |\n| Writes | {} |\n",
                list(callers.iter().map(|c| self.part_link(c)).collect()),
                list(callees.iter().map(|c| self.part_link(c)).collect()),
                list(keys.iter().map(|k| self.key_link(k)).collect()),
            );
            out.push_str(&self.prompt_table(&prompts));
            out.push('\n');
        }
        let outside = self.prompts(None);
        if !outside.is_empty() {
            out.push_str("### Outside the parts\n\n");
            out.push_str(&self.prompt_table(&outside));
        }
        (out.trim_end().to_string() + "\n", sizes)
    }

    fn saved_data(&self) -> (String, usize, bool) {
        let mut out = format!(
            "*Drawn by PDD from {}.*\n\n{}",
            self.world_link(),
            self.warnings(WORLD_PATH)
        );
        let writers = &self.graph.world_writers;
        if writers.is_empty() {
            out.push_str("No keys in who writes what yet.\n");
            return (out, 0, false);
        }
        let file_of = |w: &super::GraphWorldWriter| {
            w.records
                .first()
                .map_or_else(|| "no record link".to_string(), |r| r.path.clone())
        };
        let writer_of =
            |w: &super::GraphWorldWriter| w.part.clone().unwrap_or_else(|| w.writer.clone());
        let mut by_file: BTreeMap<String, Vec<&super::GraphWorldWriter>> = BTreeMap::new();
        for w in writers {
            by_file.entry(file_of(w)).or_default().push(w);
        }
        let writer_names: BTreeSet<String> = writers.iter().map(writer_of).collect();
        let detailed_nodes = writers.len() + writer_names.len() + by_file.len();
        let detailed = detailed_nodes <= MAX_NODES;
        let mut ids = Ids::default();
        out.push_str("```mermaid\nflowchart LR\n");
        for name in &writer_names {
            let _ = writeln!(out, "  {}[{}]", ids.get("w", name), label(name));
        }
        let nodes = if detailed {
            for (file, keys) in &by_file {
                let _ = writeln!(out, "  subgraph {}[{}]", ids.get("f", file), label(file));
                for k in keys {
                    let _ = writeln!(out, "    {}[({})]", ids.get("k", &k.key), label(&k.key));
                }
                out.push_str("  end\n");
            }
            for w in writers {
                let _ = writeln!(
                    out,
                    "  {} --> {}",
                    ids.get("w", &writer_of(w)),
                    ids.get("k", &w.key)
                );
            }
            detailed_nodes
        } else {
            for file in by_file.keys() {
                let _ = writeln!(out, "  {}[({})]", ids.get("f", file), label(file));
            }
            let mut counts: BTreeMap<(String, String), usize> = BTreeMap::new();
            for w in writers {
                *counts.entry((writer_of(w), file_of(w))).or_insert(0) += 1;
            }
            for ((writer, file), n) in &counts {
                let _ = writeln!(
                    out,
                    "  {} -->|{}| {}",
                    ids.get("w", writer),
                    label(&plural(*n, "key", "keys")),
                    ids.get("f", file)
                );
            }
            writer_names.len() + by_file.len()
        };
        out.push_str("```\n\n");
        if !detailed {
            let _ = writeln!(
                out,
                "{} would make {detailed_nodes} nodes, so the picture shows each writer and contract file. The table lists every key.\n",
                plural(writers.len(), "key", "keys")
            );
        }
        out.push_str("| Key | Record | Contract | Writer |\n|---|---|---|---|\n");
        for w in writers {
            let records: Vec<String> = w
                .records
                .iter()
                .map(|r| self.record_link(&r.path, r.anchor.as_deref()))
                .collect();
            let files: BTreeSet<&str> = w.records.iter().map(|r| r.path.as_str()).collect();
            let files: Vec<String> = files
                .into_iter()
                .map(|f| link(posix_basename(f), &rel(f)))
                .collect();
            let writer = match &w.part {
                Some(part) => self.part_link(part),
                None => cell(&w.writer),
            };
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} |",
                cell(&w.key),
                if records.is_empty() {
                    "—".to_string()
                } else {
                    records.join(", ")
                },
                if files.is_empty() {
                    "—".to_string()
                } else {
                    files.join(", ")
                },
                writer
            );
        }
        (out, nodes, !detailed)
    }
}

const NEW_ARCHITECTURE: &str = "# Architecture\n\n## Journeys\n\n*Written by people.* Trace a user action across the parts to the visible result.\n\n## Design rules\n\n*Written by people.* Describe the product's boundaries and design decisions.\n";

/// Draw `product/architecture.md`. `existing` is the current text, or `None`
/// to create the file.
pub fn draw_architecture(inputs: &DrawInputs, existing: Option<&str>) -> Result<Drawn, String> {
    let arch = Arch::new(inputs);
    let (whole, whole_nodes) = arch.whole_product();
    let (inside, sizes) = arch.inside_each_part();
    let (saved, saved_nodes, zoomed) = arch.saved_data();
    let bodies = [whole, inside, saved];

    let mut doc = Doc::parse(existing.unwrap_or(NEW_ARCHITECTURE))?;
    for (i, title) in DRAWN_SECTIONS.iter().enumerate() {
        if let Some((line, end)) = doc.find_h2(title) {
            doc.replace_body(line, end, &bodies[i])?;
            continue;
        }
        let headings = doc.top_headings();
        let later = DRAWN_SECTIONS[i + 1..]
            .iter()
            .find_map(|t| doc.find_h2(t).map(|(line, _)| line));
        let earlier = DRAWN_SECTIONS[..i]
            .iter()
            .rev()
            .find_map(|t| doc.find_h2(t).map(|(_, end)| end));
        let first_h2 = headings
            .iter()
            .find(|(_, _, t)| !t.is_empty())
            .map(|(line, _, _)| *line);
        doc.insert_section(later.or(earlier).or(first_h2), title, &bodies[i])?;
    }

    let mut summary = vec![format!(
        "the whole product {}",
        plural(whole_nodes, "node", "nodes")
    )];
    if let Some(max) = sizes.iter().max() {
        summary.push(format!(
            "{} with at most {}",
            plural(sizes.len(), "part picture", "part pictures"),
            plural(*max, "node", "nodes")
        ));
    }
    summary.push(format!(
        "saved data {}{}",
        plural(saved_nodes, "node", "nodes"),
        if zoomed { " at part level" } else { "" }
    ));
    Ok(Drawn {
        text: doc.text(),
        summary,
    })
}

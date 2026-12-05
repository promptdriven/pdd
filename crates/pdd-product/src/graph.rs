// Prompt: prompts/cli/arch-graph.prompt.md

//! Repository loader and `pdd product graph` for `pdd.arch-graph.v1`.

use crate::documents::{
    parse_product_boundaries, parse_product_parts, parse_product_world_writers,
};
use pdd_core::discovery::is_test_folder_json;
use pdd_core::graph::{
    derive_arch_graph, ArchGraph, BoundaryRow, GraphPart, GraphSources, WorldWriterRow,
};
use pdd_core::ownership::find_owners;
use pdd_core::workspace::discovery_visible_files;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::posix_basename;
use std::collections::BTreeMap;
use std::path::Path;

const MAP_PATH: &str = "product/map.md";
const PLAN_PATH: &str = "product/plan.md";
const WORLD_PATH: &str = "contracts/world.md";

pub const NOT_A_REPOSITORY: &str =
    "pdd product graph needs a Git repository.\nFix: run it inside your project, or run `git init`.";

pub(crate) fn read_text(root: &Path, rel: &str) -> Option<String> {
    match read_regular_bytes(root, rel, DEFAULT_MAX_FILE_BYTES, false) {
        ReadStatus::Ok(bytes) if !bytes.contains(&0) => String::from_utf8(bytes).ok(),
        _ => None,
    }
}

fn with_file(file: &str, reason: String) -> String {
    if reason.starts_with(file) {
        reason
    } else {
        format!("{file}: {reason}")
    }
}

/// Parse one optional product file. A missing file gives no rows; a refusal
/// becomes a warning naming the file, so the rest of the graph is still built.
fn read_table<T>(
    files: &[String],
    texts: &BTreeMap<String, String>,
    path: &str,
    parse: fn(&str) -> Result<Vec<T>, String>,
    warnings: &mut Vec<String>,
) -> Vec<T> {
    if !files.iter().any(|f| f == path) {
        return Vec::new();
    }
    let result = match texts.get(path) {
        Some(text) => parse(text),
        None => Err("the file could not be read.".to_string()),
    };
    result.unwrap_or_else(|reason| {
        warnings.push(with_file(path, reason));
        Vec::new()
    })
}

/// Read the Git-visible facts of `root` and build the graph.
pub fn build_arch_graph(root: &Path) -> Result<ArchGraph, String> {
    let (visible, files, _policy) =
        discovery_visible_files(root, None, true).map_err(|e| e.message().to_string())?;
    let mut files = files;
    files.sort();
    files.dedup();

    let mut texts = BTreeMap::new();
    for path in &files {
        let wanted = (path.ends_with(".md") && posix_basename(path) != "architecture.md")
            || is_test_folder_json(path);
        if wanted {
            if let Some(text) = read_text(root, path) {
                texts.insert(path.clone(), text);
            }
        }
    }

    let code_paths: Vec<String> = files
        .iter()
        .filter(|p| !p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    let mut owners = BTreeMap::new();
    for row in find_owners(root, &code_paths, Some(visible)).files() {
        if !row.owners().is_empty() {
            let mut list = row.owners().to_vec();
            list.sort();
            list.dedup();
            owners.insert(row.path().to_string(), list);
        }
    }

    let mut warnings = Vec::new();
    let parts = read_table(&files, &texts, MAP_PATH, parse_product_parts, &mut warnings);
    let boundaries = read_table(
        &files,
        &texts,
        PLAN_PATH,
        parse_product_boundaries,
        &mut warnings,
    );
    let world_writers = read_table(
        &files,
        &texts,
        WORLD_PATH,
        parse_product_world_writers,
        &mut warnings,
    );

    let sources = GraphSources {
        files,
        texts,
        owners,
        parts: parts
            .into_iter()
            .map(|p| GraphPart {
                name: p.part,
                folder: p.folder,
                description: p.description,
            })
            .collect(),
        boundaries: boundaries
            .into_iter()
            .map(|b| BoundaryRow {
                from: b.from,
                to: b.to,
                what_crosses: b.what_crosses,
                contract: b.contract,
                line: b.line,
            })
            .collect(),
        world_writers: world_writers
            .into_iter()
            .map(|w| WorldWriterRow {
                key: w.key,
                writer: w.writer,
                holds: w.holds,
                line: w.line,
            })
            .collect(),
        warnings,
    };
    Ok(derive_arch_graph(&sources))
}

/// `pdd product graph`: returns the exit code and the text for stdout (0) or stderr.
pub fn run_product_graph(root: &Path) -> (i32, String) {
    match build_arch_graph(root) {
        Ok(graph) => (0, graph.to_json()),
        Err(reason) => (
            1,
            format!("The product graph could not be read. Reason: {reason}\n"),
        ),
    }
}

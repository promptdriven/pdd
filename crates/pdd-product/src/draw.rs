// Prompt: prompts/cli/arch-draw.prompt.md

//! Repository loader and `pdd product draw [--check]`.

use crate::graph::{build_arch_graph, read_text};
use pdd_core::graph::draw::{
    draw_architecture, draw_entity_map, DrawInputs, Drawn, ARCHITECTURE_PATH, DRAW_COMMAND,
};
use pdd_infra::fs_safe::write_atomic_preserving_symlink_and_mode;
use std::collections::BTreeMap;
use std::path::Path;

pub fn not_a_repository() -> String {
    format!("{DRAW_COMMAND} needs a Git repository.\nFix: run it inside your project, or run `git init`.")
}

fn in_contracts_folder(path: &str) -> bool {
    let segments: Vec<&str> = path.split('/').collect();
    segments[..segments.len().saturating_sub(1)].contains(&"contracts")
}

/// One file PDD would write: its path, current text and drawn result.
struct Planned {
    path: String,
    old: Option<String>,
    drawn: Drawn,
}

/// Draw every picture of the repository at `root` in memory.
fn plan(root: &Path) -> Result<(Vec<Planned>, Vec<String>), String> {
    let graph = build_arch_graph(root)?;
    let mut warnings = Vec::new();
    let mut contracts = BTreeMap::new();
    for node in &graph.nodes {
        if node.kind == "contract" && node.id.ends_with(".md") && in_contracts_folder(&node.id) {
            match read_text(root, &node.id) {
                Some(text) => {
                    contracts.insert(node.id.clone(), text);
                }
                None => warnings.push(format!("{}: the file could not be read.", node.id)),
            }
        }
    }

    let mut planned = Vec::new();
    for (path, text) in &contracts {
        match draw_entity_map(path, text, &contracts) {
            Some(Ok(drawn)) => planned.push(Planned {
                path: path.clone(),
                old: Some(text.clone()),
                drawn,
            }),
            Some(Err(reason)) => warnings.push(format!("{path}: {reason}.")),
            None => {}
        }
    }

    let arch_on_disk = std::fs::symlink_metadata(root.join(ARCHITECTURE_PATH)).is_ok();
    let existing = if arch_on_disk {
        match read_text(root, ARCHITECTURE_PATH) {
            Some(text) => Some(text),
            None => {
                warnings.push(format!("{ARCHITECTURE_PATH}: the file could not be read."));
                return Ok((planned, warnings));
            }
        }
    } else {
        None
    };
    if existing.is_some() || !graph.parts.is_empty() {
        let mut texts = contracts;
        for doc in ["product/map.md", "product/plan.md"] {
            if let Some(text) = read_text(root, doc) {
                texts.insert(doc.to_string(), text);
            }
        }
        let inputs = DrawInputs {
            graph: &graph,
            texts,
        };
        match draw_architecture(&inputs, existing.as_deref()) {
            Ok(drawn) => planned.push(Planned {
                path: ARCHITECTURE_PATH.to_string(),
                old: existing,
                drawn,
            }),
            Err(reason) => warnings.push(format!("{ARCHITECTURE_PATH}: {reason}.")),
        }
    }
    planned.sort_by(|a, b| a.path.cmp(&b.path));
    Ok((planned, warnings))
}

/// `pdd product draw [--check]`: returns the exit code and the text for
/// stdout (exit 0 or a `--check` exit 1) or stderr.
pub fn run_product_draw(root: &Path, check: bool) -> (i32, String) {
    let (planned, warnings) = match plan(root) {
        Ok(result) => result,
        Err(reason) => {
            return (
                1,
                format!("The product pictures could not be drawn. Reason: {reason}\n"),
            )
        }
    };
    let mut out = String::new();
    let mut stale = false;
    for item in &planned {
        let summary = item.drawn.summary.join(", ");
        let same = item.old.as_deref() == Some(item.drawn.text.as_str());
        if same {
            out.push_str(&format!("Up to date: {} ({summary}).\n", item.path));
        } else if check {
            stale = true;
            out.push_str(&format!("Out of date: {} ({summary}).\n", item.path));
        } else {
            let target = root.join(&item.path);
            if let Err(reason) =
                write_atomic_preserving_symlink_and_mode(&target, item.drawn.text.as_bytes(), 0o644)
            {
                return (
                    1,
                    format!("{out}Could not write {}. Reason: {reason}\n", item.path),
                );
            }
            out.push_str(&format!("Drew {} ({summary}).\n", item.path));
        }
    }
    if planned.is_empty() {
        out.push_str("Nothing to draw: no product/map.md parts, product/architecture.md or contract entity tables.\n");
    }
    for warning in &warnings {
        out.push_str(&format!("Warning: {warning}\n"));
    }
    if stale {
        out.push_str(&format!("Fix: run `{DRAW_COMMAND}`.\n"));
        return (1, out);
    }
    (0, out)
}

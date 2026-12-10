// Prompt: prompts/cli/arch-graph.prompt.md

//! The file-reading side of `pdd lint --graph`. `derive_arch_graph` itself reads nothing.

use super::{derive_arch_graph, format_arch_graph};
use crate::ownership::HEAD_LIMIT;
use pdd_infra::fs_safe::{read_safe_head_utf8, read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{list_project_files, resolve_project_directory_root, resolve_project_root};
use std::path::Path;

/// `pdd lint --graph`: list the repository's files the same way offline lint does, then print
/// the graph. Returns the exit code, stdout and stderr.
pub fn run_arch_graph(cwd: &Path, no_git: bool) -> (i32, String, String) {
    let project = if no_git {
        resolve_project_directory_root(cwd)
    } else {
        resolve_project_root(cwd)
    };
    let root = project.path().to_path_buf();
    let Ok(files) = list_project_files(&project) else {
        return (
            2,
            String::new(),
            "pdd lint --graph could not list the repository files. Run it inside a Git repository, or add --no-git.\n"
                .to_string(),
        );
    };
    let read = |rel: &str| read_safe_utf8(&root, rel, DEFAULT_MAX_FILE_BYTES);
    let read_head = |rel: &str| read_safe_head_utf8(&root, rel, HEAD_LIMIT + 1);
    let graph = derive_arch_graph(&files, &read, &read_head);
    (0, format_arch_graph(&graph), String::new())
}

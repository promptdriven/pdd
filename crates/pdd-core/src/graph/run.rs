// Prompt: prompts/cli/arch-graph.prompt.md

//! The file-reading side of `pdd status --graph`. `derive_arch_graph` itself reads nothing.

use super::{derive_arch_graph, format_arch_graph};
use crate::ownership::HEAD_LIMIT;
use pdd_infra::fs_safe::{read_safe_head_utf8, read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_files, git_root, walk_workspace_files};
use std::fs;
use std::path::Path;

/// `pdd status --graph`: list the repository's files the same way offline lint does, then print
/// the graph. Returns the exit code, stdout and stderr.
pub fn run_arch_graph(cwd: &Path, no_git: bool) -> (i32, String, String) {
    let canonical_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let (root, is_git_repo) = if no_git {
        (canonical_cwd, false)
    } else if let Some(gr) = git_root(cwd) {
        (fs::canonicalize(&gr).unwrap_or(gr), true)
    } else {
        (canonical_cwd, false)
    };
    let listed = if no_git || !is_git_repo {
        walk_workspace_files(&root)
    } else {
        git_files(&root)
    };
    let Ok(files) = listed else {
        return (
            2,
            String::new(),
            "pdd status --graph could not list the repository files. Run it inside a Git repository, or add --no-git.\n"
                .to_string(),
        );
    };
    let read = |rel: &str| read_safe_utf8(&root, rel, DEFAULT_MAX_FILE_BYTES);
    let read_head = |rel: &str| read_safe_head_utf8(&root, rel, HEAD_LIMIT + 1);
    let graph = derive_arch_graph(&files, &read, &read_head);
    (0, format_arch_graph(&graph), String::new())
}

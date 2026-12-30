// Prompt: prompts/cli/prompt-draw.prompt.md

use crate::paths::{join_normalized, normalize_lexical};
use crate::project_cards::ProjectCards;
use crate::{check_relative_segments, DrawError, SkippedPath};
use pdd_infra::git::{
    git_workspace_files, walk_workspace_files_filtered, GitWorkspaceFiles, SPARSE_PATH_GUIDANCE,
};
use pdd_infra::path::{is_bundled_skill_example_path, rel_posix};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

pub const SKIP_DIRS: &[&str] = &[
    "__pycache__",
    "build",
    "dist",
    "fixtures",
    "node_modules",
    "target",
    "vendor",
    "venv",
];

fn dir_name_skipped(name: &str) -> bool {
    name.starts_with('.') || SKIP_DIRS.contains(&name.to_ascii_lowercase().as_str())
}

pub fn is_hidden_or_skipped_dir(path: &Path) -> bool {
    path.parent().is_some_and(|parent| {
        parent.components().any(|component| {
            matches!(component, std::path::Component::Normal(name)
                if dir_name_skipped(&name.to_string_lossy()))
        })
    })
}

pub(crate) struct CollectedPrompt {
    pub path: PathBuf,
    pub rel_base: Option<PathBuf>,
    pub project_root: PathBuf,
}

pub(crate) struct ProjectScope {
    pub project: ProjectCards,
    pub walked_dirs: Vec<PathBuf>,
    pub legacy_cards: BTreeSet<PathBuf>,
    listing: Option<GitWorkspaceFiles>,
}

impl ProjectScope {
    pub fn sparse_excluded_count(&self) -> usize {
        self.listing
            .as_ref()
            .map_or(0, |listing| listing.sparse_exclusions.len())
    }

    pub fn excludes(&self, path: &Path) -> bool {
        self.listing.as_ref().is_some_and(|listing| {
            rel_posix(&self.project.root, path)
                .is_some_and(|rel| listing.sparse_exclusions.contains(&rel))
        })
    }
}

pub(crate) struct DetailedCollect {
    pub prompts: Vec<CollectedPrompt>,
    pub projects: BTreeMap<PathBuf, ProjectScope>,
    pub skipped: Vec<SkippedPath>,
}

pub(crate) fn walk_with_suffix(dir: &Path, suffix: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut items: Vec<_> = entries.flatten().collect();
    items.sort_by_key(|e| e.file_name());
    for entry in items {
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_symlink() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        let p = entry.path();
        if ft.is_dir() {
            if !dir_name_skipped(&name) {
                walk_with_suffix(&p, suffix, out);
            }
        } else if ft.is_file() && name.ends_with(suffix) {
            out.push(normalize_lexical(&p));
        }
    }
}

pub(crate) fn collect_detailed(
    cwd: &Path,
    paths: &[PathBuf],
    project_mode: bool,
) -> Result<DetailedCollect, DrawError> {
    let bare = paths.is_empty() && project_mode;
    let default;
    let targets = if bare {
        default = [ProjectCards::for_target(cwd, cwd).root];
        &default[..]
    } else {
        paths
    };
    let mut projects = BTreeMap::new();
    let mut prompts = BTreeMap::new();
    let mut skipped = Vec::new();

    for raw in targets {
        let abs = join_normalized(cwd, raw);
        let project = ProjectCards::for_target(cwd, &abs);
        let root = project.root.clone();
        let abs = if project_mode {
            project.resolve_target(abs)
        } else {
            abs
        };
        let scope = match projects.entry(root.clone()) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                let listing = project
                    .in_git()
                    .then(|| git_workspace_files(&root))
                    .transpose()
                    .map_err(|message| DrawError { message })?;
                entry.insert(ProjectScope {
                    project,
                    walked_dirs: Vec::new(),
                    legacy_cards: BTreeSet::new(),
                    listing,
                })
            }
        };
        if !abs.exists() {
            let excluded = scope.listing.as_ref().is_some_and(|listing| {
                rel_posix(&root, &abs).is_some_and(|rel| {
                    let prefix = format!("{rel}/");
                    listing.sparse_exclusions.contains(&rel)
                        || listing
                            .sparse_exclusions
                            .range(prefix.clone()..)
                            .next()
                            .is_some_and(|path| path.starts_with(&prefix))
                })
            });
            let message = if excluded {
                format!(
                    "{} is absent from the sparse checkout. {SPARSE_PATH_GUIDANCE}",
                    raw.display()
                )
            } else {
                format!("path not found: {}", raw.display())
            };
            return Err(DrawError { message });
        }

        if abs.is_dir() {
            let real_dir = if project_mode {
                abs.clone()
            } else {
                scope.project.resolve_target(abs.clone())
            };
            let rel_dir = real_dir.strip_prefix(&root).map_err(|_| DrawError {
                message: format!(
                    "{} is outside its project root {}",
                    abs.display(),
                    root.display()
                ),
            })?;
            if !rel_dir.as_os_str().is_empty() {
                check_relative_segments(&root, rel_dir, true)
                    .map_err(|message| DrawError { message })?;
            }
            scope.walked_dirs.push(real_dir.clone());
            let local_files;
            let files = if let Some(listing) = &scope.listing {
                &listing.files
            } else {
                local_files = walk_workspace_files_filtered(&root, |relative| {
                    let path = root.join(relative);
                    let name = relative.rsplit('/').next().unwrap_or(relative);
                    (!bare || !relative.eq_ignore_ascii_case("examples"))
                        && !is_bundled_skill_example_path(relative)
                        && (real_dir.starts_with(&path)
                            || (path.starts_with(&real_dir) && !dir_name_skipped(name)))
                })
                .map_err(|message| DrawError { message })?;
                &local_files
            };
            for relative in files {
                if !relative.ends_with(".prompt.md") && !relative.ends_with(".prompt.svg") {
                    continue;
                }
                let path = join_normalized(&root, Path::new(relative));
                let Ok(within_scope) = path.strip_prefix(&real_dir) else {
                    continue;
                };
                if is_hidden_or_skipped_dir(within_scope)
                    || is_bundled_skill_example_path(relative)
                    || (bare
                        && relative
                            .split('/')
                            .next()
                            .is_some_and(|name| name.eq_ignore_ascii_case("examples")))
                    || check_relative_segments(&root, Path::new(relative), false).is_err()
                {
                    continue;
                }
                let original = abs.join(within_scope);
                if relative.ends_with(".prompt.md")
                    && (path.is_file()
                        || (project_mode
                            && scope.listing.is_some()
                            && fs::symlink_metadata(&path)
                                .is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound)))
                {
                    prompts
                        .entry(original.clone())
                        .or_insert_with(|| CollectedPrompt {
                            path: original,
                            rel_base: Some(abs.clone()),
                            project_root: root.clone(),
                        });
                } else if relative.ends_with(".prompt.svg") && path.is_file() {
                    scope.legacy_cards.insert(path);
                }
            }
        } else {
            let reason = if !abs
                .file_name()
                .is_some_and(|name| name.to_string_lossy().ends_with(".prompt.md"))
            {
                Some("not a .prompt.md file")
            } else if abs
                .strip_prefix(&root)
                .or_else(|_| abs.strip_prefix(cwd))
                .is_ok_and(is_hidden_or_skipped_dir)
            {
                Some("hidden, fixture or build folder")
            } else {
                None
            };
            if let Some(reason) = reason {
                skipped.push(SkippedPath {
                    path: abs,
                    reason: reason.to_owned(),
                });
            } else {
                prompts
                    .entry(abs.clone())
                    .or_insert_with(|| CollectedPrompt {
                        rel_base: abs.starts_with(cwd).then(|| cwd.to_path_buf()),
                        path: abs,
                        project_root: root,
                    });
            }
        }
    }
    Ok(DetailedCollect {
        prompts: prompts.into_values().collect(),
        projects,
        skipped,
    })
}

// Prompt: prompts/cli/prompt-draw.prompt.md

use std::path::{Component, Path, PathBuf};
use std::{fs, io};

pub(crate) fn join_normalized(base: &Path, relative: &Path) -> PathBuf {
    let mut path = PathBuf::new();
    // Split the relative path before appending it. A Windows verbatim base
    // does not interpret forward slashes in a relative string it receives.
    for component in base.components().chain(relative.components()) {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                if path.file_name().is_some() {
                    path.pop();
                } else if !path.has_root() {
                    path.push("..");
                }
            }
            Component::Prefix(prefix) => path = PathBuf::from(prefix.as_os_str()),
            other => path.push(other.as_os_str()),
        }
    }
    path
}

pub(crate) fn normalize_lexical(path: &Path) -> PathBuf {
    join_normalized(Path::new(""), path)
}

pub(crate) fn canonicalize(path: &Path) -> io::Result<PathBuf> {
    fs::canonicalize(path).map(ordinary_drive_path)
}

#[cfg(not(windows))]
pub(crate) fn ordinary_drive_path(path: PathBuf) -> PathBuf {
    path
}

#[cfg(windows)]
pub(crate) fn ordinary_drive_path(path: PathBuf) -> PathBuf {
    use std::path::Prefix;

    let mut components = path.components();
    let Some(Component::Prefix(prefix)) = components.next() else {
        return path;
    };
    let Prefix::VerbatimDisk(drive) = prefix.kind() else {
        return path;
    };
    if components.next() != Some(Component::RootDir) {
        return path;
    }

    let mut ordinary = PathBuf::from(format!("{}:\\", char::from(drive)));
    for component in components {
        let Component::Normal(name) = component else {
            return path;
        };
        ordinary.push(name);
    }
    // Keep the verbatim path if the ordinary spelling has a different
    // meaning on this system, for example a name with a trailing dot.
    if fs::canonicalize(&ordinary).is_ok_and(|resolved| resolved == path) {
        ordinary
    } else {
        path
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joins_components_before_resolving_relative_segments() {
        assert_eq!(
            join_normalized(
                Path::new("work/prompts/cli"),
                Path::new(".././other/foo.prompt.md")
            ),
            Path::new("work/prompts/other/foo.prompt.md")
        );
        assert_eq!(
            join_normalized(Path::new("prompts"), Path::new("../../other/foo.prompt.md")),
            Path::new("../other/foo.prompt.md")
        );
    }

    #[cfg(windows)]
    #[test]
    fn joins_markdown_paths_to_verbatim_bases() {
        let base = Path::new(r"\\?\C:\work\prompts\cli");
        assert_eq!(
            join_normalized(base, Path::new(".././other/foo.prompt.md")),
            Path::new(r"\\?\C:\work\prompts\other\foo.prompt.md")
        );
    }

    #[cfg(windows)]
    #[test]
    fn canonicalize_uses_ordinary_spelling_for_local_drives() {
        let directory = tempfile::tempdir().unwrap();
        let verbatim = fs::canonicalize(directory.path()).unwrap();
        if !matches!(verbatim.components().next(), Some(Component::Prefix(prefix)) if matches!(prefix.kind(), std::path::Prefix::VerbatimDisk(_)))
        {
            return;
        }
        let ordinary = canonicalize(directory.path()).unwrap();
        assert!(
            matches!(ordinary.components().next(), Some(Component::Prefix(prefix)) if matches!(prefix.kind(), std::path::Prefix::Disk(_)))
        );
        assert_eq!(fs::canonicalize(ordinary).unwrap(), verbatim);
    }
}

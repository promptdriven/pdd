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

/// Keep filesystem spelling without resolving symlinks beneath the project root.
pub(crate) fn resolve_below_root(root: &Path, relative: &Path) -> PathBuf {
    let mut resolved = root.to_path_buf();
    let mut parts = relative.iter();
    while let Some(part) = parts.next() {
        let candidate = resolved.join(part);
        let Ok(metadata) = fs::symlink_metadata(&candidate) else {
            resolved.push(part);
            resolved.extend(parts);
            break;
        };
        let actual = stored_name(&resolved, part, &metadata);
        resolved.push(actual);
        if metadata.is_symlink() {
            resolved.extend(parts);
            break;
        }
    }
    resolved
}

fn stored_name(
    parent: &Path,
    requested: &std::ffi::OsStr,
    metadata: &fs::Metadata,
) -> std::ffi::OsString {
    #[cfg(windows)]
    if !metadata.is_symlink() {
        if let Ok(path) = canonicalize(&parent.join(requested)) {
            if let Some(name) = path.file_name() {
                return name.to_owned();
            }
        }
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirEntryExt, MetadataExt};
        if let Ok(entries) = fs::read_dir(parent) {
            let mut found = None;
            for entry in entries.flatten() {
                let name = entry.file_name();
                if name == requested {
                    return name;
                }
                if entry.ino() == metadata.ino()
                    && entry.file_type().is_ok_and(|kind| !kind.is_symlink())
                {
                    found = Some(name);
                }
            }
            if let Some(name) = found {
                return name;
            }
        }
    }
    #[cfg(not(any(unix, windows)))]
    let _ = (parent, metadata);
    requested.to_owned()
}

pub(crate) fn output_key(path: &Path) -> PathBuf {
    // Probe the destination filesystem through its existing directories. Some
    // APFS volumes and Windows directories allow names differing only by case.
    let insensitive = path
        .ancestors()
        .skip(1)
        .filter(|dir| dir.is_dir())
        .find_map(case_insensitive_directory)
        .unwrap_or(false);
    if insensitive {
        PathBuf::from(path.to_string_lossy().to_lowercase())
    } else {
        path.to_path_buf()
    }
}

fn case_insensitive_directory(dir: &Path) -> Option<bool> {
    let names: Vec<_> = fs::read_dir(dir)
        .ok()?
        .flatten()
        .map(|entry| entry.file_name())
        .collect();
    for name in &names {
        let Some(text) = name.to_str() else { continue };
        let Some(index) = text.bytes().position(|byte| byte.is_ascii_alphabetic()) else {
            continue;
        };
        let mut alias = text.to_owned();
        let letter = text.as_bytes()[index];
        let flipped = if letter.is_ascii_uppercase() {
            letter.to_ascii_lowercase()
        } else {
            letter.to_ascii_uppercase()
        };
        alias.replace_range(index..=index, &char::from(flipped).to_string());
        return Some(
            !names.iter().any(|name| name == alias.as_str())
                && fs::symlink_metadata(dir.join(alias)).is_ok(),
        );
    }
    None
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

// Prompt: prompts/cli/project-setup.prompt.md

use crate::fs_safe::{open_options_nofollow, write_atomic_private};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

const ORIGINAL_IGNORE: &[u8] = b"*\n!/cards/\n!/cards/**\n";
const LOCAL_IGNORE: &[u8] = b"*\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n";
const PREVIOUS_PROJECT_IGNORE: &[u8] =
    b"*\n!/.gitignore\n!/autopilot/\n!/autopilot/**\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n";
const PROJECT_IGNORE: &[u8] =
    b"*\n!/.gitignore\n!/autopilot/\n!/autopilot/**\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n!/live-test.md\n";

/// Resolve a destination below .pdd without following links. The root must be canonical.
pub fn metadata_path(root: &Path, relative: &str, create_dirs: bool) -> io::Result<PathBuf> {
    if !crate::path::is_canonical_repo_path(relative) || !relative.starts_with(".pdd/") {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid .pdd path",
        ));
    }
    let mut path = root.to_path_buf();
    let mut parts = relative.split('/').peekable();
    while let Some(part) = parts.next() {
        if cfg!(windows) && (part.contains(':') || part.ends_with(['.', ' '])) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid Windows path",
            ));
        }
        path.push(part);
        let is_parent = parts.peek().is_some();
        let metadata = match fs::symlink_metadata(&path) {
            Ok(meta) => meta,
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                if !is_parent {
                    return Ok(path);
                }
                if !create_dirs {
                    return Err(err);
                }
                match fs::create_dir(&path) {
                    Ok(()) => {}
                    Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(err) => return Err(err),
                }
                fs::symlink_metadata(&path)?
            }
            Err(err) => return Err(err),
        };
        if (is_parent && !metadata.is_dir())
            || (!is_parent && !metadata.is_file())
            || !fs::canonicalize(&path)?.starts_with(root)
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "symlink or unexpected file type in .pdd path",
            ));
        }
    }
    Ok(path)
}

pub fn lock_metadata(root: &Path) -> io::Result<File> {
    let path = metadata_path(root, ".pdd/cache/verification-records.lock", true)?;
    let mut options = OpenOptions::new();
    options.read(true).write(true).create(true).truncate(false);
    open_options_nofollow(&mut options);
    let file = options.open(path)?;
    file.lock()?;
    Ok(file)
}

/// Promote only PDD's own ignore rules. Other .gitignore files belong to the project.
pub fn ensure_project_metadata_ignore(root: &Path) -> io::Result<bool> {
    let path = metadata_path(root, ".pdd/.gitignore", true)?;
    let old = match fs::read(&path) {
        Ok(old) => old,
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            return create_ignore(&path, PROJECT_IGNORE);
        }
        Err(err) => return Err(err),
    };
    let normalized = String::from_utf8_lossy(&old).replace("\r\n", "\n");
    if matches!(
        normalized.as_bytes(),
        b"*\n" | ORIGINAL_IGNORE | LOCAL_IGNORE | PREVIOUS_PROJECT_IGNORE
    ) {
        if fs::read(&path)? != old {
            return Ok(false);
        }
        write_atomic_private(&path, PROJECT_IGNORE, 0o755, 0o644).map_err(io::Error::other)?;
        return Ok(true);
    }
    Ok(false)
}

pub fn ensure_local_report_ignore(root: &Path) -> io::Result<()> {
    let path = metadata_path(root, ".pdd/.gitignore", true)?;
    create_ignore(&path, LOCAL_IGNORE).map(|_| ())
}

fn create_ignore(path: &Path, content: &[u8]) -> io::Result<bool> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    open_options_nofollow(&mut options);
    match options.open(path) {
        Ok(mut file) => {
            file.write_all(content)?;
            Ok(true)
        }
        Err(err) if err.kind() == io::ErrorKind::AlreadyExists => Ok(false),
        Err(err) => Err(err),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn upgrades_generated_ignore_rules_with_lf_or_crlf() {
        for previous in [
            b"*\n",
            ORIGINAL_IGNORE,
            LOCAL_IGNORE,
            PREVIOUS_PROJECT_IGNORE,
        ] {
            let text = std::str::from_utf8(previous).unwrap();
            for old in [text.to_string(), text.replace('\n', "\r\n")] {
                let project = tempfile::tempdir().unwrap();
                let root = project.path().canonicalize().unwrap();
                let path = metadata_path(&root, ".pdd/.gitignore", true).unwrap();
                fs::write(&path, old).unwrap();
                assert!(ensure_project_metadata_ignore(&root).unwrap());
                assert_eq!(fs::read(&path).unwrap(), PROJECT_IGNORE);
                assert!(!ensure_project_metadata_ignore(&root).unwrap());

                let custom = b"*\r\n!/custom/\r\n";
                fs::write(&path, custom).unwrap();
                assert!(!ensure_project_metadata_ignore(&root).unwrap());
                assert_eq!(fs::read(path).unwrap(), custom);
            }
        }
    }
}

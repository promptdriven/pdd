// Prompt: prompts/cli/project-setup.prompt.md

use crate::fs_safe::open_options_nofollow;
use crate::project_ignore::{upgrade_project_ignore, IgnoreUpgrade, LOCAL_IGNORE, PROJECT_IGNORE};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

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

/// Create or upgrade PDD's generated ignore rules. Custom .gitignore files stay untouched.
pub fn ensure_project_metadata_ignore(root: &Path) -> io::Result<bool> {
    let path = metadata_path(root, ".pdd/.gitignore", true)?;
    match fs::symlink_metadata(&path) {
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            create_ignore(&path, PROJECT_IGNORE.as_bytes())
        }
        Ok(_) => upgrade_project_ignore(root)
            .map(|status| status == IgnoreUpgrade::Updated)
            .map_err(io::Error::other),
        Err(err) => Err(err),
    }
}

pub fn ensure_local_report_ignore(root: &Path) -> io::Result<()> {
    let path = metadata_path(root, ".pdd/.gitignore", true)?;
    create_ignore(&path, LOCAL_IGNORE.as_bytes()).map(|_| ())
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
    fn creates_and_upgrades_generated_ignore_rules_with_lf_or_crlf() {
        let local = tempfile::tempdir().unwrap();
        let local_root = local.path().canonicalize().unwrap();
        ensure_local_report_ignore(&local_root).unwrap();
        assert_eq!(
            fs::read_to_string(local_root.join(".pdd/.gitignore")).unwrap(),
            LOCAL_IGNORE
        );
        assert!(ensure_project_metadata_ignore(&local_root).unwrap());
        assert_eq!(
            fs::read_to_string(local_root.join(".pdd/.gitignore")).unwrap(),
            PROJECT_IGNORE
        );

        let fresh = tempfile::tempdir().unwrap();
        let fresh_root = fresh.path().canonicalize().unwrap();
        assert!(ensure_project_metadata_ignore(&fresh_root).unwrap());
        assert_eq!(
            fs::read_to_string(fresh_root.join(".pdd/.gitignore")).unwrap(),
            PROJECT_IGNORE
        );
        assert!(!ensure_project_metadata_ignore(&fresh_root).unwrap());

        for previous in ["*\n", "*\n!/cards/\n!/cards/**\n", LOCAL_IGNORE] {
            for newline in ["\n", "\r\n"] {
                let project = tempfile::tempdir().unwrap();
                let root = project.path().canonicalize().unwrap();
                let path = metadata_path(&root, ".pdd/.gitignore", true).unwrap();
                fs::write(&path, previous.replace('\n', newline)).unwrap();
                assert!(ensure_project_metadata_ignore(&root).unwrap());
                assert_eq!(
                    fs::read_to_string(&path).unwrap(),
                    PROJECT_IGNORE.replace('\n', newline)
                );
                assert!(!ensure_project_metadata_ignore(&root).unwrap());

                let custom = b"*\r\n!/custom/\r\n";
                fs::write(&path, custom).unwrap();
                assert!(!ensure_project_metadata_ignore(&root).unwrap());
                assert_eq!(fs::read(path).unwrap(), custom);
            }
        }
    }
}

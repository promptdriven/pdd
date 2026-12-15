// Prompt: prompts/cli/project-setup.prompt.md

use crate::fs_safe::{
    metadata_mode, open_options_nofollow, read_regular_bytes, write_atomic_private, ReadStatus,
};
use std::fs::{self, OpenOptions};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};

pub const PROJECT_IGNORE: &str =
    "*\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n!/live-test.md\n!.gitignore\n";
const LOCAL_IGNORE: &str = "*\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n";

pub const CUSTOM_PROJECT_IGNORE_WARNING: &str =
    "Warning: .pdd/.gitignore has custom rules and was left unchanged.";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IgnoreUpgrade {
    Unchanged,
    Updated,
    Custom,
}

const LEGACY_IGNORES: &[&str] = &["*\n", "*\n!/cards/\n!/cards/**\n", LOCAL_IGNORE];

fn upgrade_target(bytes: &[u8]) -> Option<Option<String>> {
    if bytes == PROJECT_IGNORE.as_bytes()
        || bytes == PROJECT_IGNORE.replace('\n', "\r\n").as_bytes()
    {
        return Some(None);
    }
    for legacy in LEGACY_IGNORES {
        if bytes == legacy.as_bytes() {
            return Some(Some(PROJECT_IGNORE.to_owned()));
        }
        if bytes == legacy.replace('\n', "\r\n").as_bytes() {
            return Some(Some(PROJECT_IGNORE.replace('\n', "\r\n")));
        }
    }
    None
}

pub fn upgrade_project_ignore(root: &Path) -> Result<IgnoreUpgrade, String> {
    let dir = root.join(".pdd");
    match fs::symlink_metadata(&dir) {
        Ok(metadata) if metadata.is_dir() => {}
        Ok(_) => return Ok(IgnoreUpgrade::Custom),
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(IgnoreUpgrade::Unchanged),
        Err(err) => return Err(format!("cannot inspect .pdd: {err}")),
    };
    let path = dir.join(".gitignore");
    let metadata = match fs::symlink_metadata(&path) {
        Ok(metadata) if metadata.is_file() => metadata,
        Ok(_) => return Ok(IgnoreUpgrade::Custom),
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(IgnoreUpgrade::Unchanged),
        Err(err) => return Err(format!("cannot inspect .pdd/.gitignore: {err}")),
    };
    let read = || match read_regular_bytes(root, ".pdd/.gitignore", 256, false) {
        ReadStatus::Ok(bytes) => Some(bytes),
        _ => None,
    };
    let Some(bytes) = read() else {
        return Ok(IgnoreUpgrade::Custom);
    };
    let Some(updated) = upgrade_target(&bytes) else {
        return Ok(IgnoreUpgrade::Custom);
    };
    let Some(updated) = updated else {
        return Ok(IgnoreUpgrade::Unchanged);
    };
    if read().as_ref() != Some(&bytes) {
        return Ok(IgnoreUpgrade::Custom);
    }
    write_atomic_private(&path, updated.as_bytes(), 0o755, metadata_mode(&metadata))?;
    Ok(IgnoreUpgrade::Updated)
}

fn pdd_gitignore_path(root: &Path) -> io::Result<PathBuf> {
    let canonical_root = fs::canonicalize(root)?;
    let dir = canonical_root.join(".pdd");
    let dir_meta = match fs::symlink_metadata(&dir) {
        Ok(meta) => meta,
        Err(err) if err.kind() == ErrorKind::NotFound => {
            match fs::create_dir(&dir) {
                Ok(()) => {}
                Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
                Err(err) => return Err(err),
            }
            fs::symlink_metadata(&dir)?
        }
        Err(err) => return Err(err),
    };
    if !dir_meta.is_dir() || !fs::canonicalize(&dir)?.starts_with(&canonical_root) {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            "symlink or unexpected file type in .pdd path",
        ));
    }
    let path = dir.join(".gitignore");
    match fs::symlink_metadata(&path) {
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(path),
        Ok(meta) if meta.is_file() && fs::canonicalize(&path)?.starts_with(&canonical_root) => {
            Ok(path)
        }
        Ok(_) => Err(io::Error::new(
            ErrorKind::InvalidInput,
            "symlink or unexpected file type in .pdd path",
        )),
        Err(err) => Err(err),
    }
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
        Err(err) if err.kind() == ErrorKind::AlreadyExists => Ok(false),
        Err(err) => Err(err),
    }
}

/// Create or upgrade PDD's generated ignore rules. Custom .gitignore files stay untouched.
/// When `local_only` is true, creates a local-only ignore file (keeping `.pdd/.gitignore` itself
/// ignored so local test reports do not dirty clean working trees) and leaves any existing file
/// untouched.
pub fn ensure_project_ignore(root: &Path, local_only: bool) -> io::Result<bool> {
    let path = pdd_gitignore_path(root)?;
    if local_only {
        return create_ignore(&path, LOCAL_IGNORE.as_bytes());
    }
    match fs::symlink_metadata(&path) {
        Err(err) if err.kind() == ErrorKind::NotFound => {
            create_ignore(&path, PROJECT_IGNORE.as_bytes())
        }
        Ok(_) => upgrade_project_ignore(root)
            .map(|status| status == IgnoreUpgrade::Updated)
            .map_err(io::Error::other),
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
        assert!(ensure_project_ignore(&local_root, true).unwrap());
        assert_eq!(
            fs::read_to_string(local_root.join(".pdd/.gitignore")).unwrap(),
            LOCAL_IGNORE
        );
        assert!(!ensure_project_ignore(&local_root, true).unwrap());
        assert!(ensure_project_ignore(&local_root, false).unwrap());
        assert_eq!(
            fs::read_to_string(local_root.join(".pdd/.gitignore")).unwrap(),
            PROJECT_IGNORE
        );

        let fresh = tempfile::tempdir().unwrap();
        let fresh_root = fresh.path().canonicalize().unwrap();
        assert!(ensure_project_ignore(&fresh_root, false).unwrap());
        assert_eq!(
            fs::read_to_string(fresh_root.join(".pdd/.gitignore")).unwrap(),
            PROJECT_IGNORE
        );
        assert!(!ensure_project_ignore(&fresh_root, false).unwrap());

        for previous in ["*\n", "*\n!/cards/\n!/cards/**\n", LOCAL_IGNORE] {
            for newline in ["\n", "\r\n"] {
                let project = tempfile::tempdir().unwrap();
                let root = project.path().canonicalize().unwrap();
                let path = pdd_gitignore_path(&root).unwrap();
                fs::write(&path, previous.replace('\n', newline)).unwrap();
                assert!(ensure_project_ignore(&root, false).unwrap());
                assert_eq!(
                    fs::read_to_string(&path).unwrap(),
                    PROJECT_IGNORE.replace('\n', newline)
                );
                assert!(!ensure_project_ignore(&root, false).unwrap());

                let custom = b"*\r\n!/custom/\r\n";
                fs::write(&path, custom).unwrap();
                assert!(!ensure_project_ignore(&root, false).unwrap());
                assert_eq!(fs::read(path).unwrap(), custom);
            }
        }
    }
}

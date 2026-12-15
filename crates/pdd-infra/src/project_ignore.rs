// Prompt: prompts/cli/project-setup.prompt.md

use crate::fs_safe::{metadata_mode, read_regular_bytes, write_atomic_private, ReadStatus};
use std::fs;
use std::io::ErrorKind;
use std::path::Path;

pub const PROJECT_IGNORE: &str =
    "*\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n!/live-test.md\n!.gitignore\n";
pub const LOCAL_IGNORE: &str = "*\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n";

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

// Prompt: prompts/pdd-core/os-shell.prompt.md

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;

use crate::core::owner::{HEAD_MAX_BYTES, MAX_BINDINGS_BYTES};
use crate::core::paths::canonical_repo_path_checked;
use crate::core::status::{has_balanced_pdd_block, InstructionStatus};
use crate::core::update::{is_binary_prefix, FileReadOutcome};

pub(super) const MAX_INSTRUCTION_BYTES: usize = 262_144;
pub(super) const MAX_LINT_FILE_BYTES: usize = 2 * 1024 * 1024;
pub(super) const MAX_UPDATE_FILE_BYTES: usize = 10 * 1024 * 1024;

#[derive(Debug, Clone)]
pub(super) struct HeadRead {
    pub content: String,
}

fn check_no_symlink_ancestors(root: &Path, rel: &str) -> Result<PathBuf, FileReadOutcome> {
    let canon_rel = canonical_repo_path_checked(rel).map_err(|_| FileReadOutcome::Absent)?;
    let mut cur = root.to_path_buf();
    let segs: Vec<&str> = canon_rel.split('/').collect();
    for (idx, seg) in segs.iter().enumerate() {
        cur.push(seg);
        let meta = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Err(FileReadOutcome::Absent),
            Err(e) => return Err(FileReadOutcome::Unreadable(e.to_string())),
        };
        if meta.file_type().is_symlink() {
            return Err(FileReadOutcome::Symlink);
        }
        if idx + 1 < segs.len() {
            if !meta.is_dir() {
                return Err(FileReadOutcome::NonRegular);
            }
        } else if !meta.is_file() {
            return Err(FileReadOutcome::NonRegular);
        }
    }
    Ok(cur)
}

fn open_nofollow(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    opts.open(path)
}

fn read_bounded(file: &mut File, max_bytes: usize) -> io::Result<(Vec<u8>, bool)> {
    let mut buf = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit).read_to_end(&mut buf)?;
    let exceeded = buf.len() > max_bytes;
    if exceeded {
        buf.truncate(max_bytes);
    }
    Ok((buf, exceeded))
}

fn check_canonical_containment(root_canon: &Path, target: &Path) -> bool {
    match fs::canonicalize(target) {
        Ok(canon_target) => canon_target.starts_with(root_canon),
        Err(_) => false,
    }
}

pub(super) fn read_file_nofollow_checked(
    root: &Path,
    rel: &str,
    max_bytes: usize,
    reject_binary: bool,
) -> FileReadOutcome {
    let path = match check_no_symlink_ancestors(root, rel) {
        Ok(p) => p,
        Err(outcome) => return outcome,
    };
    let root_canon = match fs::canonicalize(root) {
        Ok(r) => r,
        Err(e) => return FileReadOutcome::Unreadable(e.to_string()),
    };
    if !check_canonical_containment(&root_canon, &path) {
        return FileReadOutcome::Symlink;
    }

    let mut file = match open_nofollow(&path) {
        Ok(f) => f,
        Err(e) => {
            #[cfg(unix)]
            if e.raw_os_error() == Some(libc::ELOOP) {
                return FileReadOutcome::Symlink;
            }
            if e.kind() == io::ErrorKind::NotFound {
                return FileReadOutcome::Absent;
            }
            return FileReadOutcome::Unreadable(e.to_string());
        }
    };

    if let Ok(meta) = file.metadata() {
        if !meta.is_file() {
            return FileReadOutcome::NonRegular;
        }
    }

    let (bytes, exceeded) = match read_bounded(&mut file, max_bytes) {
        Ok(res) => res,
        Err(e) => return FileReadOutcome::Unreadable(e.to_string()),
    };
    if exceeded {
        return FileReadOutcome::Oversized;
    }
    if reject_binary && is_binary_prefix(&bytes) {
        return FileReadOutcome::Binary;
    }
    match String::from_utf8(bytes) {
        Ok(s) => FileReadOutcome::Ok(s),
        Err(_) => {
            if reject_binary {
                FileReadOutcome::Binary
            } else {
                FileReadOutcome::Unreadable("file is not valid UTF-8".to_string())
            }
        }
    }
}

pub(super) fn read_file_nofollow_text(root: &Path, rel: &str, max_bytes: usize) -> Option<String> {
    match read_file_nofollow_checked(root, rel, max_bytes, false) {
        FileReadOutcome::Ok(s) => Some(s),
        _ => None,
    }
}

/// Read up to 4,097 bytes (4,096 + 1 probe) safely without following symlinks.
/// When > 4,096 bytes, drops the final potentially cut line so callers never see a partial header line.
pub(super) fn read_head_nofollow(root: &Path, rel: &str) -> Option<HeadRead> {
    let path = check_no_symlink_ancestors(root, rel).ok()?;
    let root_canon = fs::canonicalize(root).ok()?;
    if !check_canonical_containment(&root_canon, &path) {
        return None;
    }
    let mut file = open_nofollow(&path).ok()?;
    if !file.metadata().ok()?.is_file() {
        return None;
    }
    let (bytes, exceeded) = read_bounded(&mut file, HEAD_MAX_BYTES).ok()?;
    if is_binary_prefix(&bytes) {
        return None;
    }
    // Truncate cleanly at valid UTF-8 boundary if cut mid-codepoint
    let mut end = bytes.len();
    while end > 0 && std::str::from_utf8(&bytes[..end]).is_err() {
        end -= 1;
    }
    let raw = std::str::from_utf8(&bytes[..end]).ok()?;
    let content = if exceeded {
        match raw.rfind('\n') {
            Some(pos) => raw[..pos].to_string(),
            None => String::new(),
        }
    } else {
        raw.to_string()
    };
    Some(HeadRead { content })
}

/// Read repo-root `pdd-bindings.json` capped at 65,536 bytes (65,537 probe), refusing symlinks.
/// Returns `None` if absent, `Some(None)` if unreadable/symlink/oversized, `Some(Some(text))` if ok.
pub(super) fn read_bindings_nofollow(root: &Path) -> Option<Option<String>> {
    match read_file_nofollow_checked(root, "pdd-bindings.json", MAX_BINDINGS_BYTES, true) {
        FileReadOutcome::Absent => None,
        FileReadOutcome::Ok(s) => Some(Some(s)),
        _ => Some(None),
    }
}

/// Inspect repo-root `CLAUDE.md` then `AGENTS.md`, allowing in-repo symlinks resolving to
/// regular files strictly inside the canonical Git root (bounded to 262,144 bytes).
pub(super) fn read_instruction_status(root: &Path) -> InstructionStatus {
    let Ok(root_canon) = fs::canonicalize(root) else {
        return InstructionStatus {
            instruction_file: None,
            has_pdd_block: false,
        };
    };

    for name in ["CLAUDE.md", "AGENTS.md"] {
        let candidate = root.join(name);
        if fs::symlink_metadata(&candidate).is_err() {
            continue;
        }
        // Entry exists (regular file or symlink); stop at first existing entry!
        let Ok(canon_target) = fs::canonicalize(&candidate) else {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        };
        if !canon_target.starts_with(&root_canon) {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        }
        let Ok(meta) = fs::metadata(&canon_target) else {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        };
        if !meta.is_file() {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        }
        let Ok(mut file) = File::open(&canon_target) else {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        };
        let Ok((bytes, exceeded)) = read_bounded(&mut file, MAX_INSTRUCTION_BYTES) else {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        };
        if exceeded {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        }
        let Ok(text) = String::from_utf8(bytes) else {
            return InstructionStatus {
                instruction_file: Some(name.to_string()),
                has_pdd_block: false,
            };
        };
        return InstructionStatus {
            instruction_file: Some(name.to_string()),
            has_pdd_block: has_balanced_pdd_block(&text),
        };
    }

    InstructionStatus {
        instruction_file: None,
        has_pdd_block: false,
    }
}

pub(super) fn scan_shadow_binaries(root: &Path) -> Vec<String> {
    let mut found = Vec::new();
    for dir in ["node_modules/.bin", ".venv/bin", "venv/bin"] {
        let full = root.join(dir);
        if let Ok(entries) = fs::read_dir(&full) {
            for entry in entries.flatten() {
                if let Some(name) = entry.file_name().to_str() {
                    if !name.is_empty() && !name.starts_with('.') {
                        found.push(format!("{dir}/{name}"));
                    }
                }
            }
        }
    }
    found.sort();
    found.dedup();
    found
}

pub(super) fn list_root_entries(root: &Path) -> (Vec<String>, bool) {
    let mut entries = Vec::new();
    let mut has_src = false;
    if let Ok(rd) = fs::read_dir(root) {
        for item in rd.flatten() {
            if let Some(name) = item.file_name().to_str() {
                if name == "src" && item.file_type().map(|t| t.is_dir()).unwrap_or(false) {
                    has_src = true;
                }
                entries.push(name.to_string());
            }
        }
    }
    entries.sort();
    (entries, has_src)
}

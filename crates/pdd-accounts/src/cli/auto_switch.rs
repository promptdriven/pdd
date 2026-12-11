// Prompt: prompts/cli/accounts-cli.prompt.md

//! Shell auto-switch cleanup and status inspection for `pdd accounts auto off|status`.
//! PDD never writes shell wrappers or emits `unalias` / `functions -e` for stock commands.

use crate::cloud::state::resolve_home_dir;
use crate::config::claude_gateway::restore_local_claude_gateway_config;
use pdd_infra::fs_safe::{open_options_mode, open_options_nofollow, set_unix_mode};
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use uuid::Uuid;

fn metadata_mode(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0
    }
}

fn set_file_unix_mode(file: &File, mode: u32) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(mode))
    }
    #[cfg(not(unix))]
    {
        let _ = (file, mode);
        Ok(())
    }
}

fn write_atomic_preserving_symlink_and_mode(
    target_path: &Path,
    content: &[u8],
    default_mode: u32,
) -> Result<(PathBuf, u32), String> {
    let mut write_path = target_path.to_path_buf();
    let mut mode = default_mode;
    if let Ok(lstat) = fs::symlink_metadata(target_path) {
        if lstat.file_type().is_symlink() {
            if let Ok(real) = fs::canonicalize(target_path) {
                write_path = real;
            }
        }
        if let Ok(st) = fs::metadata(&write_path) {
            let m = metadata_mode(&st);
            if m != 0 {
                mode = m;
            }
        }
    }
    if let Some(parent) = write_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    let name = write_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("pdd");
    let tmp_path = write_path.with_file_name(format!(
        "{name}.{}.{}.tmp",
        std::process::id(),
        Uuid::new_v4()
    ));
    let write_res = (|| -> Result<(), String> {
        let mut fopts = OpenOptions::new();
        fopts.write(true).create_new(true);
        open_options_mode(&mut fopts, mode);
        open_options_nofollow(&mut fopts);
        let mut f = fopts
            .open(&tmp_path)
            .map_err(|e| format!("open {}: {e}", tmp_path.display()))?;
        std::io::Write::write_all(&mut f, content)
            .map_err(|e| format!("write {}: {e}", tmp_path.display()))?;
        let _ = set_file_unix_mode(&f, mode);
        drop(f);
        fs::rename(&tmp_path, &write_path).map_err(|e| {
            format!(
                "rename {} -> {}: {e}",
                tmp_path.display(),
                write_path.display()
            )
        })?;
        let _ = set_unix_mode(&write_path, mode);
        Ok(())
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    write_res?;
    Ok((write_path, mode))
}

pub const AUTO_BEGIN: &str = "# >>> pdd accounts auto >>>";
pub const AUTO_END: &str = "# <<< pdd accounts auto <<<";
pub const AUTO_ON_REMOVED_MESSAGE: &str = "pdd accounts auto on was removed. PDD does not override stock codex or claude commands; use pdd-codex or pdd-claude (or pdd codex / pdd claude) instead.";

fn line_body(line: &str) -> &str {
    line.strip_suffix("\r\n")
        .or_else(|| line.strip_suffix('\n'))
        .unwrap_or(line)
}

fn is_begin_line(line: &str) -> bool {
    line_body(line) == AUTO_BEGIN
}

fn is_end_line(line: &str) -> bool {
    line_body(line) == AUTO_END
}

pub fn has_auto_switch_block(text: &str) -> bool {
    let mut in_block = false;
    for line in text.split_inclusive('\n') {
        if is_begin_line(line) {
            in_block = true;
        } else if in_block && is_end_line(line) {
            return true;
        }
    }
    false
}

pub fn remove_auto_switch_block(existing_text: &str) -> String {
    if !has_auto_switch_block(existing_text) {
        return existing_text.to_string();
    }
    let mut out: Vec<&str> = Vec::new();
    let mut pending: Option<Vec<&str>> = None;
    for line in existing_text.split_inclusive('\n') {
        if is_begin_line(line) {
            if let Some(unclosed) = pending.take() {
                out.extend(unclosed);
            }
            pending = Some(vec![line]);
        } else if is_end_line(line) && pending.is_some() {
            pending = None;
        } else if let Some(buf) = pending.as_mut() {
            buf.push(line);
        } else {
            out.push(line);
        }
    }
    if let Some(unclosed) = pending {
        out.extend(unclosed);
    }
    out.concat()
}

pub struct ShellProfileEntry {
    path: PathBuf,
    shell: &'static str,
}

impl ShellProfileEntry {
    pub fn path(&self) -> &PathBuf {
        &self.path
    }

    pub fn shell(&self) -> &'static str {
        self.shell
    }
}

pub fn shell_profile_entries(
    env: &BTreeMap<String, String>,
    require_explicit_home: bool,
) -> Vec<ShellProfileEntry> {
    let explicit_home = env.get("HOME").map(|s| s.trim()).filter(|s| !s.is_empty());
    if require_explicit_home && !explicit_home.is_some_and(|h| Path::new(h).is_absolute()) {
        return Vec::new();
    }
    let home = resolve_home_dir(env);
    let xdg_config = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".config"));
    vec![
        ShellProfileEntry {
            path: home.join(".zshrc"),
            shell: "zsh",
        },
        ShellProfileEntry {
            path: home.join(".bashrc"),
            shell: "bash",
        },
        ShellProfileEntry {
            path: xdg_config.join("fish").join("config.fish"),
            shell: "fish",
        },
    ]
}

/// Remove any pre-existing marked `# >>> pdd accounts auto >>>` ... `# <<< pdd accounts auto <<<`
/// blocks from `~/.zshrc`, `~/.bashrc`, and `${XDG_CONFIG_HOME:-~/.config}/fish/config.fish`.
/// Runs fail-open, preserves dotfiles symlinks and file permissions, and never creates or touches
/// profiles that lack a marked block.
pub fn cleanup_installed_auto_switch_blocks(env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    cleanup_installed_auto_switch_blocks_avoiding_dir(env, None)
}

/// Like [`cleanup_installed_auto_switch_blocks`], but skips any symlinked profile whose resolved
/// target lies inside `avoid_dir` (so `pdd setup` never mutates files inside a user's workspace).
pub fn cleanup_installed_auto_switch_blocks_avoiding_dir(
    env: &BTreeMap<String, String>,
    avoid_dir: Option<&Path>,
) -> Vec<PathBuf> {
    let canonical_avoid = avoid_dir.and_then(|d| fs::canonicalize(d).ok());
    let entries = shell_profile_entries(env, true);
    let mut removed = Vec::new();
    for entry in entries {
        if let Some(ref avoid_root) = canonical_avoid {
            let is_symlink = fs::symlink_metadata(&entry.path)
                .map(|m| m.file_type().is_symlink())
                .unwrap_or(false);
            if is_symlink {
                if let Ok(real_target) = fs::canonicalize(&entry.path) {
                    if real_target.starts_with(avoid_root) {
                        continue;
                    }
                }
            }
        }
        let Ok(existing) = fs::read_to_string(&entry.path) else {
            continue;
        };
        if !has_auto_switch_block(&existing) {
            continue;
        }
        let next = remove_auto_switch_block(&existing);
        if next == existing {
            continue;
        }
        if write_atomic_preserving_symlink_and_mode(&entry.path, next.as_bytes(), 0o644).is_ok() {
            removed.push(entry.path);
        }
    }
    removed
}

pub fn format_auto_switch_cleanup_notice(removed: &[PathBuf]) -> Option<String> {
    if removed.is_empty() {
        return None;
    }
    let paths: Vec<String> = removed.iter().map(|p| p.display().to_string()).collect();
    Some(format!(
        "Removed PDD shell auto-switch block from {}. Use pdd-codex or pdd-claude for PDD Cloud seats.",
        paths.join(", ")
    ))
}

pub fn run_auto_command(mode: Option<&str>, env: &BTreeMap<String, String>) -> (i32, String) {
    let targets = shell_profile_entries(env, false);
    match mode {
        Some("status") => {
            let active: Vec<String> = targets
                .iter()
                .filter(|e| {
                    fs::read_to_string(&e.path)
                        .map(|s| has_auto_switch_block(&s))
                        .unwrap_or(false)
                })
                .map(|e| e.path.display().to_string())
                .collect();
            if active.is_empty() {
                (0, "Terminal auto-switch: off (default).".to_string())
            } else {
                (
                    0,
                    format!(
                        "Terminal auto-switch: on ({}). Run `pdd accounts auto off` to remove it.",
                        active.join(", ")
                    ),
                )
            }
        }
        Some("on") => (2, AUTO_ON_REMOVED_MESSAGE.to_string()),
        Some("off") => {
            for entry in targets {
                let current = match fs::read_to_string(&entry.path) {
                    Ok(s) => s,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    Err(e) => {
                        return (1, format!("Failed to read {}: {e}", entry.path.display()));
                    }
                };
                let updated = remove_auto_switch_block(&current);
                if updated != current {
                    if let Err(e) = write_atomic_preserving_symlink_and_mode(
                        &entry.path,
                        updated.as_bytes(),
                        0o644,
                    ) {
                        return (1, format!("Failed to update {}: {e}", entry.path.display()));
                    }
                }
            }
            let _ = restore_local_claude_gateway_config(env, None, true);
            (
                0,
                "Removed terminal auto-switch wrapper from ~/.zshrc, ~/.bashrc, and ~/.config/fish/config.fish.".to_string(),
            )
        }
        _ => (2, "Use pdd accounts auto off|status.".to_string()),
    }
}

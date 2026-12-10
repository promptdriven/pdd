//! Shell auto-switch cleanup and status inspection for `pdd accounts auto off|status`.
//! PDD never writes shell wrappers or emits `unalias` / `functions -e` for stock commands.

use crate::cloud::state::resolve_home_dir;
use crate::config::claude_gateway::restore_local_claude_gateway_config;
use pdd_infra::fs_safe::write_atomic_preserving_symlink_and_mode;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

pub const AUTO_BEGIN: &str = "# >>> pdd accounts auto >>>";
pub const AUTO_END: &str = "# <<< pdd accounts auto <<<";
pub const AUTO_ON_REMOVED_MESSAGE: &str = "pdd accounts auto on was removed. PDD does not override stock codex or claude commands; use pdd-codex or pdd-claude (or pdd codex / pdd claude) instead.";

pub fn has_auto_switch_block(text: &str) -> bool {
    let Some(begin_idx) = text.find(AUTO_BEGIN) else {
        return false;
    };
    text[begin_idx + AUTO_BEGIN.len()..].contains(AUTO_END)
}

pub fn remove_auto_switch_block(existing_text: &str) -> String {
    if !has_auto_switch_block(existing_text) {
        return existing_text.to_string();
    }
    let mut text = existing_text.to_string();
    while let Some(start) = text.find(AUTO_BEGIN) {
        let Some(rel_end) = text[start + AUTO_BEGIN.len()..].find(AUTO_END) else {
            break;
        };
        let mut end = start + AUTO_BEGIN.len() + rel_end + AUTO_END.len();
        if text.as_bytes().get(end) == Some(&b'\r') && text.as_bytes().get(end + 1) == Some(&b'\n')
        {
            end += 2;
        } else if text.as_bytes().get(end) == Some(&b'\n') {
            end += 1;
        }
        let prefix_end = if start >= 4 && &text[start - 4..start] == "\r\n\r\n" {
            start - 2
        } else if start >= 2 && &text[start - 2..start] == "\n\n" {
            start - 1
        } else if start == 2 && &text[..2] == "\r\n" {
            0
        } else if start == 1 && &text[..1] == "\n" {
            0
        } else {
            start
        };
        let mut next = String::with_capacity(prefix_end + (text.len() - end));
        next.push_str(&text[..prefix_end]);
        next.push_str(&text[end..]);
        text = next;
    }
    text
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
    let explicit_home = env
        .get("HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty());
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
    let entries = shell_profile_entries(env, true);
    let mut removed = Vec::new();
    for entry in entries {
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

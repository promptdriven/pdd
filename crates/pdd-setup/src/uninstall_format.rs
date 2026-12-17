// Prompt: prompts/cli/doctor.prompt.md

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

pub(crate) fn format_bytes(bytes: u64) -> String {
    const KB: f64 = 1024.0;
    const MB: f64 = 1024.0 * 1024.0;
    const GB: f64 = 1024.0 * 1024.0 * 1024.0;
    if bytes < 1024 {
        format!("{bytes} B")
    } else if (bytes as f64) < MB {
        format!("{:.1} KB", bytes as f64 / KB)
    } else if (bytes as f64) < GB {
        format!("{:.1} MB", bytes as f64 / MB)
    } else {
        format!("{:.1} GB", bytes as f64 / GB)
    }
}

fn plural(count: usize, singular: &'static str, plural: &'static str) -> &'static str {
    if count == 1 {
        singular
    } else {
        plural
    }
}

/// Counts files (without following symlinks) and sums byte sizes under `root`.
pub(crate) fn path_file_stats(root: &Path) -> (usize, u64) {
    let Ok(meta) = fs::symlink_metadata(root) else {
        return (0, 0);
    };
    if !meta.file_type().is_dir() {
        return (1, meta.len());
    }
    let mut files = 0usize;
    let mut bytes = 0u64;
    let mut queue = VecDeque::new();
    queue.push_back(root.to_path_buf());
    while let Some(dir) = queue.pop_front() {
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            let Ok(m) = fs::symlink_metadata(&p) else {
                continue;
            };
            if m.file_type().is_dir() {
                queue.push_back(p);
            } else {
                files += 1;
                bytes = bytes.saturating_add(m.len());
            }
        }
    }
    (files, bytes)
}

#[derive(Default)]
struct GroupSummary {
    files: usize,
    bytes: u64,
    runner_dirs: HashSet<OsString>,
    entry_count: usize,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn write_managed_uninstall_section<W, F>(
    stdout: &mut W,
    dir_label: &str,
    entry_label: &str,
    whole_dir: Option<&Path>,
    entries: &[PathBuf],
    base_dir: Option<&Path>,
    verbose: bool,
    show_path: &F,
) -> bool
where
    W: Write,
    F: Fn(&Path) -> String,
{
    if let Some(dir) = whole_dir {
        let (files, bytes) = path_file_stats(dir);
        let _ = writeln!(
            stdout,
            "  • {dir_label}: {} ({files} {}, {})",
            show_path(dir),
            plural(files, "file", "files"),
            format_bytes(bytes)
        );
        return false;
    }
    if entries.is_empty() {
        return false;
    }
    if verbose {
        for entry in entries {
            let _ = writeln!(stdout, "  • {entry_label}: {}", show_path(entry));
        }
        return false;
    }

    let mut direct_items: Vec<&PathBuf> = Vec::new();
    let mut groups: BTreeMap<PathBuf, GroupSummary> = BTreeMap::new();

    for entry in entries {
        if let Some(base) = base_dir {
            if let Ok(rel) = entry.strip_prefix(base) {
                let mut comps = rel.components();
                let first = comps.next();
                let second = comps.next();
                match (first, second) {
                    (Some(first_c), Some(second_c)) => {
                        let group_dir = base.join(first_c.as_os_str());
                        let stats = groups.entry(group_dir).or_default();
                        let (files, bytes) = path_file_stats(entry);
                        stats.files += files;
                        stats.bytes = stats.bytes.saturating_add(bytes);
                        stats.entry_count += 1;
                        if first_c.as_os_str() == "runners" {
                            stats
                                .runner_dirs
                                .insert(second_c.as_os_str().to_os_string());
                        }
                        continue;
                    }
                    (Some(_), None) => {
                        direct_items.push(entry);
                        continue;
                    }
                    _ => {}
                }
            }
        }
        if let Some(parent) = entry.parent() {
            let stats = groups.entry(parent.to_path_buf()).or_default();
            let (files, bytes) = path_file_stats(entry);
            stats.files += files;
            stats.bytes = stats.bytes.saturating_add(bytes);
            stats.entry_count += 1;
        } else {
            direct_items.push(entry);
        }
    }

    let mut collapsed = false;
    for entry in direct_items {
        let is_dir = fs::symlink_metadata(entry).is_ok_and(|m| m.file_type().is_dir());
        let (files, bytes) = path_file_stats(entry);
        if is_dir {
            let _ = writeln!(
                stdout,
                "  • {dir_label}: {} ({files} {}, {})",
                show_path(entry),
                plural(files, "file", "files"),
                format_bytes(bytes)
            );
        } else {
            let _ = writeln!(
                stdout,
                "  • {entry_label}: {} ({})",
                show_path(entry),
                format_bytes(bytes)
            );
        }
    }
    for (group_dir, stats) in groups {
        collapsed = true;
        if !stats.runner_dirs.is_empty() {
            let dirs = stats.runner_dirs.len();
            let _ = writeln!(
                stdout,
                "  • {dir_label}: {} ({dirs} runner {}, {} {}, {})",
                show_path(&group_dir),
                plural(dirs, "dir", "dirs"),
                stats.files,
                plural(stats.files, "file", "files"),
                format_bytes(stats.bytes)
            );
        } else {
            let _ = writeln!(
                stdout,
                "  • {dir_label}: {} ({} {}, {})",
                show_path(&group_dir),
                stats.files,
                plural(stats.files, "file", "files"),
                format_bytes(stats.bytes)
            );
        }
    }
    collapsed
}

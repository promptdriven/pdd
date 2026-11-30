// Prompt: prompts/pdd-core/lint.prompt.md

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::core::paths::{format_teaching_diagnostic, is_test_owned_path, is_test_prompt_path};

pub const SHADOW_RUNTIME_BINS: &[&str] = &[
    "node", "npm", "python", "python3", "pytest", "go", "cargo", "sh", "bash",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowBinaryHit {
    pub path: String,
    pub source: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowBinMatch {
    pub prefix: String,
    pub root_dir: String,
    pub ignore_dir: String,
    pub is_venv: bool,
    pub binary_name: String,
}

pub fn match_shadow_bin_path(rel_path: &str) -> Option<ShadowBinMatch> {
    if rel_path.is_empty() {
        return None;
    }
    let parts: Vec<&str> = rel_path.split('/').collect();
    if parts.len() < 3 {
        return None;
    }
    for i in 0..parts.len() - 2 {
        let a = parts[i];
        let b = parts[i + 1];
        if (a == "node_modules" && b == ".bin") || ((a == ".venv" || a == "venv") && b == "bin") {
            let rest = &parts[i + 2..];
            let binary_name = rest.iter().rev().copied().find(|s| !s.is_empty())?;
            return Some(ShadowBinMatch {
                prefix: format!("{}/", parts[..=i + 1].join("/")),
                root_dir: format!("{}/", parts[..=i].join("/")),
                ignore_dir: format!("{a}/"),
                is_venv: a != "node_modules",
                binary_name: binary_name.to_string(),
            });
        }
    }
    None
}

pub fn format_shadow_binary_error(sb: &str, source: &str) -> String {
    let matched = match_shadow_bin_path(sb);
    let prefix = matched
        .as_ref()
        .map(|m| m.prefix.as_str())
        .unwrap_or("shadow binary path");
    let ignore_dir = matched
        .as_ref()
        .map(|m| m.ignore_dir.as_str())
        .unwrap_or("");
    let root_dir = matched
        .as_ref()
        .map(|m| m.root_dir.as_str())
        .unwrap_or(ignore_dir);
    let is_venv = matched.as_ref().is_some_and(|m| m.is_venv);
    let bin_name = matched
        .as_ref()
        .map(|m| m.binary_name.as_str())
        .filter(|s| !s.is_empty())
        .unwrap_or(sb);
    let is_core_runtime_bin =
        matched.as_ref().is_some_and(|m| !m.is_venv) && SHADOW_RUNTIME_BINS.contains(&bin_name);
    let cached_rm_arg = if root_dir
        .bytes()
        .any(|b| b.is_ascii_whitespace() || matches!(b, b'"' | b'\'' | b'$' | b'`' | b'\\'))
    {
        format!("'{}'", root_dir.replace('\'', "'\\''"))
    } else {
        root_dir.to_string()
    };

    let (invariant, fix) = if is_venv {
        if source == "untracked" {
            (
                format!("Untracked shadow binary \"{sb}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore for a local Python virtual environment, or remove \"{sb}\" so host toolchain binaries are not shadowed"),
            )
        } else if source == "tracked" {
            (
                format!("Git-tracked shadow binary \"{sb}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Remove \"{sb}\" from git tracking (for example `git rm -r --cached {cached_rm_arg}`) and add \"{ignore_dir}\" to .gitignore"),
            )
        } else {
            (
                format!("Shadow binary \"{sb}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore if this is an untracked local Python virtual environment, or remove \"{sb}\" so host toolchain binaries are not shadowed"),
            )
        }
    } else if source == "on-disk" {
        (
            format!("Shadow binary \"{sb}\" under {prefix} shadows core runtime binary \"{bin_name}\" on PATH during test commands"),
            format!("Remove \"{sb}\" so repository commands execute the authentic host toolchain"),
        )
    } else if source == "untracked" {
        (
            format!("Untracked shadow binary \"{sb}\" under {prefix} can intercept repository test commands"),
            if is_core_runtime_bin || ignore_dir.is_empty() {
                format!("Remove \"{sb}\" so repository commands execute the authentic host toolchain")
            } else {
                format!("Add \"{ignore_dir}\" to .gitignore for local dependencies, or remove \"{sb}\" so host toolchain binaries are not shadowed")
            },
        )
    } else if source == "tracked" {
        (
            format!("Git-tracked shadow binary \"{sb}\" under {prefix} can intercept repository test commands"),
            if is_core_runtime_bin || ignore_dir.is_empty() {
                format!("Remove \"{sb}\" from git tracking and disk so repository commands execute the authentic host toolchain")
            } else {
                format!("Remove \"{sb}\" from git tracking (for example `git rm -r --cached {cached_rm_arg}`) and add \"{ignore_dir}\" to .gitignore")
            },
        )
    } else {
        (
            format!("Shadow binary \"{sb}\" under {prefix} can intercept repository test commands"),
            format!("Remove \"{sb}\" so host toolchain binaries are not shadowed"),
        )
    };
    format_teaching_diagnostic(
        "error",
        "diff gate",
        sb,
        1,
        "diff-shadow-bin",
        &invariant,
        &fix,
        "pdd lint --diff",
    )
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffChangedEntry {
    pub status: String,
    #[serde(rename = "oldPath")]
    pub old_path: String,
    #[serde(rename = "newPath")]
    pub new_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffSpotlightResult {
    pub ok: bool,
    #[serde(rename = "baseRef")]
    pub base_ref: Option<String>,
    #[serde(default)]
    pub base_sha: Option<String>,
    #[serde(rename = "touchedFiles")]
    pub touched_files: Vec<String>,
    #[serde(default)]
    pub changed_entries: Vec<DiffChangedEntry>,
    pub errors: Vec<String>,
    pub advisories: Vec<String>,
    #[serde(default)]
    pub deleted_files: Vec<String>,
    #[serde(default)]
    pub old_paths: Vec<String>,
    #[serde(default)]
    pub test_integrity_issues: Vec<String>,
}

fn is_doc_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.ends_with(".md")
        || lower.ends_with(".mdx")
        || lower.ends_with(".txt")
        || lower.starts_with("docs/")
        || lower.starts_with("prompts/")
        || lower.starts_with("user_stories/")
}

fn is_comment_line(trimmed: &str) -> bool {
    trimmed.starts_with("//")
        || trimmed.starts_with('#')
        || trimmed.starts_with("/*")
        || trimmed.starts_with('*')
        || trimmed.starts_with("--")
}

fn strip_quoted_literals_on_line(line: &str) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let q = b;
            out.push(' ');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == q {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
        } else {
            let ch = line[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn has_focus_only_marker(line: &str) -> bool {
    let trimmed = line.trim();
    if is_comment_line(trimmed) {
        return false;
    }
    let code = strip_quoted_literals_on_line(trimmed);
    code.contains(".only(")
        || code.starts_with("fit(")
        || code.contains(" fit(")
        || code.starts_with("fdescribe(")
        || code.contains(" fdescribe(")
        || code.contains("@pytest.mark.only")
}

fn is_conflict_marker(line: &str) -> bool {
    line.starts_with("<<<<<<<") || line.starts_with("=======") || line.starts_with(">>>>>>>")
}

#[allow(clippy::too_many_arguments)]
pub fn analyze_diff_spotlight(
    base_ref: Option<String>,
    touched_files: Vec<String>,
    deleted_files: Vec<String>,
    old_paths: Vec<String>,
    file_contents: &BTreeMap<String, String>,
    added_lines_by_file: &BTreeMap<String, Vec<(usize, String)>>,
    removed_lines_by_file: &BTreeMap<String, Vec<(usize, String)>>,
    shadow_bins: &[String],
) -> DiffSpotlightResult {
    let hits: Vec<ShadowBinaryHit> = shadow_bins
        .iter()
        .map(|path| ShadowBinaryHit {
            path: path.clone(),
            source: "untracked".to_string(),
        })
        .collect();
    analyze_diff_spotlight_with_hits(
        base_ref,
        touched_files,
        deleted_files,
        old_paths,
        file_contents,
        added_lines_by_file,
        removed_lines_by_file,
        &hits,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn analyze_diff_spotlight_with_hits(
    base_ref: Option<String>,
    touched_files: Vec<String>,
    deleted_files: Vec<String>,
    old_paths: Vec<String>,
    file_contents: &BTreeMap<String, String>,
    added_lines_by_file: &BTreeMap<String, Vec<(usize, String)>>,
    removed_lines_by_file: &BTreeMap<String, Vec<(usize, String)>>,
    shadow_hits: &[ShadowBinaryHit],
) -> DiffSpotlightResult {
    let mut errors = Vec::new();
    let mut advisories = Vec::new();
    let mut test_integrity_issues = Vec::new();

    for hit in shadow_hits {
        errors.push(format_shadow_binary_error(&hit.path, &hit.source));
    }

    for path in &touched_files {
        if is_test_prompt_path(path) {
            errors.push(format_teaching_diagnostic(
                "error",
                "diff",
                path,
                1,
                "misplaced-test-prompt",
                "Tests must not have .prompt.md owners",
                "remove the misplaced test prompt and verify tests directly",
                "pdd-core lint --diff",
            ));
        }

        // Check focus-only markers and conflict markers in touched files
        if let Some(added) = added_lines_by_file.get(path) {
            for (line_no, text) in added {
                if is_test_owned_path(path) && has_focus_only_marker(text) {
                    errors.push(format_teaching_diagnostic(
                        "error",
                        "diff",
                        path,
                        *line_no,
                        "diff-focus-only",
                        "Focused test marker `.only` found in diff",
                        "remove `.only` / `fit` / `fdescribe` / `@pytest.mark.only`",
                        "pdd-core lint --diff",
                    ));
                }
                if !is_doc_path(path) && is_conflict_marker(text) {
                    errors.push(format_teaching_diagnostic(
                        "error",
                        "diff",
                        path,
                        *line_no,
                        "diff-conflict-marker",
                        "Unresolved merge conflict marker found in diff",
                        "resolve the merge conflict markers cleanly",
                        "pdd-core lint --diff",
                    ));
                }
            }
        } else if let Some(content) = file_contents.get(path) {
            for (idx, line) in content.lines().enumerate() {
                let line_no = idx + 1;
                if is_test_owned_path(path) && has_focus_only_marker(line) {
                    errors.push(format_teaching_diagnostic(
                        "error",
                        "diff",
                        path,
                        line_no,
                        "diff-focus-only",
                        "Focused test marker `.only` found in diff",
                        "remove `.only` / `fit` / `fdescribe` / `@pytest.mark.only`",
                        "pdd-core lint --diff",
                    ));
                }
                if !is_doc_path(path) && is_conflict_marker(line) {
                    errors.push(format_teaching_diagnostic(
                        "error",
                        "diff",
                        path,
                        line_no,
                        "diff-conflict-marker",
                        "Unresolved merge conflict marker found in diff",
                        "resolve the merge conflict markers cleanly",
                        "pdd-core lint --diff",
                    ));
                }
            }
        }

        // Test integrity checks for prove
        if is_test_owned_path(path) {
            let added = added_lines_by_file.get(path);
            let removed = removed_lines_by_file.get(path);
            if let Some(add_lines) = added {
                for (ln, line) in add_lines {
                    let t = line.trim();
                    let code = strip_quoted_literals_on_line(t);
                    if !is_comment_line(t)
                        && (code.contains("#[ignore")
                            || code.contains(".skip(")
                            || code.contains("@pytest.mark.skip")
                            || code.contains("t.Skip("))
                    {
                        let msg = format!("{path}:{ln}: [newSkips] newly skipped/ignored test");
                        advisories.push(msg.clone());
                        test_integrity_issues.push(msg);
                    }
                }
            }
            if let Some(rem_lines) = removed {
                let empty: &[(usize, String)] = &[];
                let add_lines = added.map(Vec::as_slice).unwrap_or(empty);
                let count_asserts = |lines: &[(usize, String)]| -> usize {
                    lines
                        .iter()
                        .filter(|(_, l)| {
                            let t = l.trim();
                            !is_comment_line(t)
                                && (t.contains("assert!")
                                    || t.contains("assert_eq!")
                                    || t.contains("assert_ne!")
                                    || t.contains("expect(")
                                    || t.starts_with("assert "))
                        })
                        .count()
                };
                let rem_a = count_asserts(rem_lines);
                let add_a = count_asserts(add_lines);
                if rem_a > add_a + 1 {
                    let msg = format!(
                        "{path}: [assertionDrops] removed {rem_a} assertions while adding only {add_a}"
                    );
                    advisories.push(msg.clone());
                    test_integrity_issues.push(msg);
                }
            }
        }
    }

    for del in &deleted_files {
        if is_test_owned_path(del) {
            let msg = format!("{del}: [removedTests] test file deleted in diff");
            advisories.push(msg.clone());
            test_integrity_issues.push(msg);
        }
    }

    errors.sort();
    errors.dedup();
    advisories.sort();
    advisories.dedup();
    test_integrity_issues.sort();
    test_integrity_issues.dedup();

    let changed_entries: Vec<DiffChangedEntry> = touched_files
        .iter()
        .map(|p| DiffChangedEntry {
            status: "M".to_string(),
            old_path: p.clone(),
            new_path: p.clone(),
        })
        .collect();
    DiffSpotlightResult {
        base_sha: None,
        ok: errors.is_empty(),
        base_ref,
        touched_files,
        changed_entries,
        errors,
        advisories,
        deleted_files,
        old_paths,
        test_integrity_issues,
    }
}

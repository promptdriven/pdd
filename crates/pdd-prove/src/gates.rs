// Prompt: prompts/cli/prove.prompt.md

use pdd_infra::git::{git_exec, split_null_tokens};
use pdd_infra::redact::format_teaching_detail;
use serde_json::Value;
use std::collections::HashSet;
use std::fs;
use std::path::Path;

const SHADOW_RUNTIME_BINS: &[&str] = &[
    "node", "npm", "python", "python3", "pytest", "go", "cargo", "sh", "bash",
];

const SHADOW_BIN_ALL_PATHSPECS: &[&str] = &[
    ":(glob)**/node_modules/.bin/**",
    ":(glob)**/.venv/bin/**",
    ":(glob)**/venv/bin/**",
];
const SHADOW_BIN_VENV_PATHSPECS: &[&str] = &[":(glob)**/.venv/bin/**", ":(glob)**/venv/bin/**"];

#[derive(Clone, Copy, PartialEq, Eq)]
enum BinarySource {
    Tracked,
    Untracked,
    OnDisk,
    Diff,
}

struct ShadowPath<'a> {
    prefix: String,
    root_dir: String,
    ignore_dir: String,
    is_venv: bool,
    binary_name: &'a str,
}

fn match_shadow_path(rel_path: &str) -> Option<ShadowPath<'_>> {
    let parts: Vec<_> = rel_path.split('/').collect();
    let (position, pair) = parts
        .windows(2)
        .take(parts.len().saturating_sub(2))
        .enumerate()
        .find(|(_, pair)| matches!(pair, ["node_modules", ".bin"] | [".venv" | "venv", "bin"]))?;
    let binary_name = parts[position + 2..].iter().rev().find(|s| !s.is_empty())?;
    let dir = pair[0];
    Some(ShadowPath {
        prefix: format!("{}/", parts[..=position + 1].join("/")),
        root_dir: format!("{}/", parts[..=position].join("/")),
        ignore_dir: format!("{dir}/"),
        is_venv: dir != "node_modules",
        binary_name,
    })
}

fn format_shadow_binary_error(
    rel_path: &str,
    matched: &ShadowPath<'_>,
    source: BinarySource,
) -> String {
    let prefix = &matched.prefix;
    let ignore_dir = &matched.ignore_dir;
    let root_dir = &matched.root_dir;
    let cached_rm_arg = if root_dir
        .chars()
        .any(|c| c.is_whitespace() || matches!(c, '"' | '\'' | '$' | '`' | '\\'))
    {
        format!("'{}'", root_dir.replace('\'', "'\\''"))
    } else {
        root_dir.clone()
    };
    let is_venv = matched.is_venv;
    let is_core_runtime_bin =
        !matched.is_venv && SHADOW_RUNTIME_BINS.contains(&matched.binary_name);

    let (invariant, fix) = if is_venv {
        match source {
            BinarySource::Untracked => (
                format!("Untracked shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore for a local Python virtual environment, or remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
            ),
            BinarySource::Tracked => (
                format!("Git-tracked shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Remove \"{rel_path}\" from git tracking (for example `git rm -r --cached {cached_rm_arg}`) and add \"{ignore_dir}\" to .gitignore"),
            ),
            _ => (
                format!("Shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore if this is an untracked local Python virtual environment, or remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
            ),
        }
    } else if source == BinarySource::OnDisk {
        let bin_label = matched.binary_name;
        (
            format!("Shadow binary \"{rel_path}\" under {prefix} shadows core runtime binary \"{bin_label}\" on PATH during test commands"),
            format!("Remove \"{rel_path}\" so repository commands execute the authentic host toolchain"),
        )
    } else if source == BinarySource::Untracked {
        let fix = if is_core_runtime_bin {
            format!(
                "Remove \"{rel_path}\" so repository commands execute the authentic host toolchain"
            )
        } else {
            format!("Add \"{ignore_dir}\" to .gitignore for local dependencies, or remove \"{rel_path}\" so host toolchain binaries are not shadowed")
        };
        (
            format!("Untracked shadow binary \"{rel_path}\" under {prefix} can intercept repository test commands"),
            fix,
        )
    } else if source == BinarySource::Tracked {
        let fix = if is_core_runtime_bin {
            format!("Remove \"{rel_path}\" from git tracking and disk so repository commands execute the authentic host toolchain")
        } else {
            format!("Remove \"{rel_path}\" from git tracking (for example `git rm -r --cached {cached_rm_arg}`) and add \"{ignore_dir}\" to .gitignore")
        };
        (
            format!("Git-tracked shadow binary \"{rel_path}\" under {prefix} can intercept repository test commands"),
            fix,
        )
    } else {
        (
            format!("Shadow binary \"{rel_path}\" under {prefix} can intercept repository test commands"),
            format!("Remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
        )
    };

    let detail = format_teaching_detail(&invariant, &fix, "pdd prove");
    format!("Error: diff gate: {rel_path}:1 [diff-shadow-bin] {detail}")
}

pub(crate) fn shadow_binary_errors(
    root: &Path,
    touched_files: &[String],
    base_sha: &str,
) -> Vec<String> {
    let mut errors = Vec::new();
    let mut seen = HashSet::new();
    let mut add_hit = |rel_path: &str, source: BinarySource| {
        if let Some(matched) = match_shadow_path(rel_path) {
            if seen.insert(rel_path.to_owned()) {
                errors.push(format_shadow_binary_error(rel_path, &matched, source));
            }
        }
    };

    for (source, args, paths) in [
        (
            BinarySource::Tracked,
            &["ls-files", "-z", "--"][..],
            SHADOW_BIN_VENV_PATHSPECS,
        ),
        (
            BinarySource::Tracked,
            &[
                "diff",
                "--diff-filter=d",
                "--name-only",
                "-z",
                base_sha,
                "--",
            ],
            SHADOW_BIN_ALL_PATHSPECS,
        ),
        (
            BinarySource::Untracked,
            &["ls-files", "--others", "--exclude-standard", "-z", "--"],
            SHADOW_BIN_ALL_PATHSPECS,
        ),
    ] {
        let args = [args, paths].concat();
        let found = git_exec(root, &args);
        if found.ok() {
            for rel_path in split_null_tokens(&found.stdout_utf8()) {
                add_hit(&rel_path, source);
            }
        }
    }

    for bin in SHADOW_RUNTIME_BINS {
        let rel_path = format!("node_modules/.bin/{bin}");
        if fs::symlink_metadata(root.join(&rel_path))
            .is_ok_and(|meta| meta.file_type().is_file() || meta.file_type().is_symlink())
        {
            add_hit(&rel_path, BinarySource::OnDisk);
        }
    }

    for rel_path in touched_files {
        add_hit(rel_path, BinarySource::Diff);
    }

    errors
}

pub(crate) fn untrusted_lint_config_reason(
    base_raw: Option<&str>,
    worktree_raw: Option<&str>,
    ignored_overrides: &[String],
) -> Option<String> {
    fn lint_section(raw: Option<&str>) -> Option<Value> {
        let mut config = serde_json::from_str::<Value>(raw?).ok()?;
        let lint = config.as_object_mut()?.remove("lint")?;
        (!lint.is_null()).then_some(lint)
    }

    if lint_section(base_raw) == lint_section(worktree_raw) && ignored_overrides.is_empty() {
        return None;
    }
    let details = if ignored_overrides.is_empty() {
        String::new()
    } else {
        format!(" ({})", ignored_overrides.join(", "))
    };
    Some(format!(
        "[lint-config-untrusted] Working-tree/branch lint overrides{details} differ from the merge base; human review required before execution."
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinguishes_tracked_and_untracked_venvs_once_each() {
        let repo = tempfile::tempdir().unwrap();
        let root = repo.path();
        assert!(git_exec(root, &["init", "-q"]).ok());
        let tracked = ".venv/bin/pytest";
        let untracked = "services/api/venv/bin/python";
        for path in [tracked, untracked] {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();
        }
        assert!(git_exec(root, &["add", "--force", "--", tracked]).ok());
        assert!(git_exec(
            root,
            &[
                "-c",
                "user.name=Tester",
                "-c",
                "user.email=test@example.com",
                "commit",
                "-qm",
                "Add tracked virtualenv",
            ],
        )
        .ok());

        let errors = shadow_binary_errors(root, &[untracked.to_owned()], "HEAD");
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors[0].contains("[diff-shadow-bin] Git-tracked shadow binary"));
        assert!(errors[0].contains("git rm -r --cached .venv/"));
        assert!(errors[1].contains("[diff-shadow-bin] Untracked shadow binary"));
        assert!(errors[1].contains("under services/api/venv/bin/"));
        assert!(errors[1].contains("Add \"venv/\" to .gitignore"));
    }

    #[test]
    fn strict_trust_compares_lint_settings_with_or_without_ignored_overrides() {
        let base =
            Some(r#"{"lint":{"deny":["truncated-markdown-table"]},"verify":{"test":"true"}}"#);
        let verify_edit =
            Some(r#"{"verify":{"test":"false"}, "lint": {"deny": ["truncated-markdown-table"]}}"#);
        assert!(untrusted_lint_config_reason(base, verify_edit, &[]).is_none());

        let removed = Some(r#"{"verify":{"test":"true"}}"#);
        assert!(untrusted_lint_config_reason(base, removed, &[])
            .unwrap()
            .contains("[lint-config-untrusted]"));

        let overrides = ["lint.disable:truncated-markdown-table".to_string()];
        let changed = Some(r#"{"lint":{"disable":["truncated-markdown-table"]}}"#);
        assert!(untrusted_lint_config_reason(base, changed, &overrides)
            .unwrap()
            .contains(&overrides[0]));
    }
}

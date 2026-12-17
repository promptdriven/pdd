// Prompt: prompts/cli/runtime-upload-scope.prompt.md

use pdd_core::discovery::story_plan::StoryPlan;
use pdd_core::runtime_scope::{
    check_regular_no_symlink, load_runtime_upload_policy, RuntimeScopeError, RuntimeUploadPolicy,
};
use pdd_infra::git::git_root;
use pdd_infra::path::{is_canonical_repo_path, rel_posix};
use pdd_infra::subprocess::write_stdout_epipe_safe;
use serde_json::json;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

fn write_scope_err(text: &str) {
    let mut err = io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.flush();
}

pub(crate) fn write_runtime_scope_error(err: &RuntimeScopeError, as_json: bool) -> i32 {
    if as_json {
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            json!({
                "exit_code": err.exit_code(),
                "ok": false,
                "rows": [],
                "problems": [{
                    "path": "pdd.json",
                    "code": err.code(),
                    "section": "runtime",
                    "message": err.message(),
                }],
            })
        ));
    } else {
        write_scope_err(&format!("{}\n", err.message()));
    }
    err.exit_code()
}

pub(crate) fn load_runtime_policy_for_cwd(
    cwd: &Path,
) -> Result<(PathBuf, RuntimeUploadPolicy), RuntimeScopeError> {
    let root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let real_root = fs::canonicalize(&root).unwrap_or(root);
    let policy = load_runtime_upload_policy(&real_root)?;
    Ok((real_root, policy))
}

fn normalize_path_lexical(base: &Path, word: &str) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in base.join(word).components() {
        match comp {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn looks_like_explicit_path(word: &str, cwd: &Path, root: &Path) -> bool {
    if word.is_empty() || word == "." || word == "./" {
        return false;
    }
    if word.contains('/')
        || word.contains('\\')
        || word.starts_with('.')
        || word.starts_with('~')
        || word.ends_with(".md")
        || word.ends_with(".json")
        || word.ends_with(".svg")
    {
        return true;
    }
    fs::symlink_metadata(cwd.join(word)).is_ok() || fs::symlink_metadata(root.join(word)).is_ok()
}

fn check_dir_no_symlink_ancestors(
    real_root: &Path,
    rel_dir: &str,
) -> Result<(), RuntimeScopeError> {
    let mut cur = real_root.to_path_buf();
    for part in rel_dir.split('/').filter(|s| !s.is_empty()) {
        cur.push(part);
        let meta = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(_) => return Ok(()),
        };
        if meta.file_type().is_symlink() {
            return Err(RuntimeScopeError::new(
                "runtime-upload-symlink",
                format!(
                    "{rel_dir}: symlinks are not allowed when pdd.json runtime upload scoping is configured."
                ),
            ));
        }
    }
    Ok(())
}

pub(crate) fn validate_explicit_words_against_runtime_policy(
    real_root: &Path,
    cwd: &Path,
    words: &[String],
    policy: &RuntimeUploadPolicy,
) -> Result<(), RuntimeScopeError> {
    if !policy.is_configured() {
        return Ok(());
    }
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| real_root.to_path_buf());
    for raw in words {
        let word = raw.trim();
        if !looks_like_explicit_path(word, &real_cwd, real_root) {
            continue;
        }
        if word.starts_with('~') || word.contains('\\') {
            return Err(RuntimeScopeError::new(
                "runtime-upload-outside-allowlist",
                format!("{word}: blocked by pdd.json runtime upload policy."),
            ));
        }
        let abs = normalize_path_lexical(&real_cwd, word);
        let Some(rel_raw) = rel_posix(real_root, &abs) else {
            return Err(RuntimeScopeError::new(
                "runtime-upload-outside-allowlist",
                format!("{word}: path escapes repository root and is blocked by pdd.json runtime upload policy."),
            ));
        };
        let rel = rel_raw
            .strip_prefix("./")
            .unwrap_or(&rel_raw)
            .trim_end_matches('/');
        if rel.is_empty() {
            continue;
        }
        if !is_canonical_repo_path(rel) {
            return Err(RuntimeScopeError::new(
                "runtime-upload-outside-allowlist",
                format!("{word}: path is blocked by pdd.json runtime upload policy."),
            ));
        }
        let full = real_root.join(rel);
        if let Ok(meta) = fs::symlink_metadata(&full) {
            if meta.file_type().is_symlink() {
                return Err(RuntimeScopeError::new(
                    "runtime-upload-symlink",
                    format!(
                        "{rel}: symlinks are not allowed when pdd.json runtime upload scoping is configured."
                    ),
                ));
            }
            if meta.file_type().is_dir() {
                check_dir_no_symlink_ancestors(real_root, rel)?;
                let dir_prefix = format!("{rel}/");
                if let Some(root_prefix) = policy.root() {
                    if !dir_prefix.starts_with(root_prefix) && !root_prefix.starts_with(&dir_prefix)
                    {
                        return Err(RuntimeScopeError::new(
                            "runtime-upload-outside-allowlist",
                            format!(
                                "{rel}: directory is outside pdd.json runtime.root ({root_prefix})."
                            ),
                        ));
                    }
                }
                continue;
            }
        }
        check_regular_no_symlink(real_root, rel)?;
        if let Err(reason) = policy.check_path(rel, None) {
            return Err(RuntimeScopeError::new(
                "runtime-upload-outside-allowlist",
                format!("{rel}: blocked by pdd.json runtime upload policy ({reason})."),
            ));
        }
    }
    Ok(())
}

pub(crate) fn warn_dropped_negative_probes(plan: &StoryPlan<'_>) {
    for (story_path, planned) in &plan.stories {
        if !plan.has_selected_prompt_pr(story_path) {
            continue;
        }
        let dropped = plan.dropped_negative_probes(story_path);
        if dropped.is_empty() {
            continue;
        }
        let selected_delta = planned
            .members
            .iter()
            .find(|m| {
                let f = &plan.files[*m];
                f.selected && f.phase.is_prompt_pr()
            })
            .map(String::as_str)
            .unwrap_or(story_path.as_str());
        let summary: Vec<String> = dropped
            .iter()
            .map(|src| {
                if !src.criteria.is_empty() {
                    format!("{} [{}]", src.scenario_path, src.criteria.join(", "))
                } else {
                    format!("{} [{}]", src.scenario_path, src.step_ids.join(", "))
                }
            })
            .collect();
        write_scope_err(&format!(
            "Warning: selecting prompt-pr companion {selected_delta} alone omits baseline negative probes for {story_path}: {}. Run `pdd test {story_path}` to verify the full Story union.\n",
            summary.join("; ")
        ));
    }
}

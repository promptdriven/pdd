// Prompt: prompts/cli/pdd-cli.prompt.md

//! Root `pdd.json` `"entry"` resolution and whole-project `.` UI-root fallback.

use crate::runtime_scope::load_runtime_upload_policy;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus};
use pdd_infra::path::rel_posix;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::Path;
use std::sync::OnceLock;

const MAX_PDD_JSON_BYTES: usize = 1_048_576;
const MAX_PROMPT_SCAN_BYTES: usize = 524_288;
const MAX_SCAN_FILES: usize = 500;
const MAX_SCAN_DEPTH: usize = 6;

const SKIP_SCAN_DIRS: &[&str] = &[
    ".git",
    ".pdd",
    "node_modules",
    "target",
    "dist",
    "build",
    "coverage",
    ".next",
    ".cache",
    "vendor",
    "fixtures",
    "__fixtures__",
    "mocks",
    "__mocks__",
    "snapshots",
    "__snapshots__",
    "testdata",
    "golden",
    "cassettes",
    "examples",
];

const NON_SCENARIO_TEST_DIRS: &[&str] = &[
    "fixtures",
    "__fixtures__",
    "mocks",
    "__mocks__",
    "snapshots",
    "__snapshots__",
    "data",
    "testdata",
    "golden",
    "cassettes",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectEntryResolution {
    pub present: bool,
    pub valid: bool,
    pub entry: Option<String>,
    pub error: Option<String>,
}

impl ProjectEntryResolution {
    pub fn absent() -> Self {
        Self {
            present: false,
            valid: true,
            entry: None,
            error: None,
        }
    }

    pub fn ok(entry: String) -> Self {
        Self {
            present: true,
            valid: true,
            entry: Some(entry),
            error: None,
        }
    }

    pub fn invalid(error: impl Into<String>) -> Self {
        Self {
            present: true,
            valid: false,
            entry: None,
            error: Some(error.into()),
        }
    }
}

fn has_windows_drive_prefix(path: &str) -> bool {
    let bytes = path.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':'
}

fn is_supported_entry_target(normalized: &str) -> bool {
    let prompt_ok = normalized
        .rsplit('/')
        .next()
        .unwrap_or(normalized)
        .strip_suffix(".prompt.md")
        .is_some_and(|stem| !stem.trim().is_empty());
    if prompt_ok {
        return true;
    }
    normalized
        .strip_prefix("user_stories/")
        .is_some_and(|rest| {
            rest.rsplit('/')
                .next()
                .unwrap_or(rest)
                .strip_suffix(".md")
                .is_some_and(|stem| !stem.trim().is_empty())
        })
}

/// Pure implementation of `resolveProjectEntry` from `prompts/cli/pdd-cli.prompt.md`.
pub fn resolve_project_entry(
    pdd_json_text: Option<&str>,
    existing_paths: Option<&[String]>,
) -> ProjectEntryResolution {
    let Some(raw_text) = pdd_json_text.filter(|t| !t.trim().is_empty()) else {
        return ProjectEntryResolution::absent();
    };

    let parsed: Value = match serde_json::from_str(raw_text) {
        Ok(val) => val,
        Err(_) => {
            return ProjectEntryResolution::invalid(
                "Invalid pdd.json: expected a valid JSON object.",
            );
        }
    };
    let Some(obj) = parsed.as_object() else {
        return ProjectEntryResolution::invalid("Invalid pdd.json: expected a valid JSON object.");
    };

    let Some(entry_val) = obj.get("entry") else {
        return ProjectEntryResolution::absent();
    };
    if entry_val.is_null() {
        return ProjectEntryResolution::absent();
    }

    let Some(entry_raw) = entry_val.as_str() else {
        return ProjectEntryResolution::invalid(
            "Invalid pdd.json \"entry\": expected a non-blank repo-relative .prompt.md or user_stories/*.md path.",
        );
    };
    let trimmed = entry_raw.trim();
    if trimmed.is_empty() {
        return ProjectEntryResolution::invalid(
            "Invalid pdd.json \"entry\": expected a non-blank repo-relative .prompt.md or user_stories/*.md path.",
        );
    }

    let normalized = trimmed.strip_prefix("./").unwrap_or(trimmed);
    let unsafe_path = normalized.contains('\\')
        || normalized
            .chars()
            .any(|c| (c as u32) <= 0x1f || (0x7f..=0x9f).contains(&(c as u32)))
        || normalized.starts_with('/')
        || has_windows_drive_prefix(normalized)
        || (!normalized.is_empty()
            && normalized.split('/').any(|seg| {
                seg == ".." || seg == "." || seg.is_empty() || seg.eq_ignore_ascii_case(".git")
            }));
    if unsafe_path {
        return ProjectEntryResolution::invalid(
            "Invalid pdd.json \"entry\": path must stay inside the repository without traversal or backslashes.",
        );
    }

    if !is_supported_entry_target(normalized) {
        return ProjectEntryResolution::invalid(
            "Invalid pdd.json \"entry\": target must be a .prompt.md prompt or user_stories/*.md Story.",
        );
    }

    if let Some(existing) = existing_paths {
        if !existing.iter().any(|p| p == normalized) {
            return ProjectEntryResolution::invalid(format!(
                "Invalid pdd.json \"entry\": target file \"{normalized}\" was not found."
            ));
        }
    }

    ProjectEntryResolution::ok(normalized.to_string())
}

/// Read root `pdd.json` from `root` and validate `"entry"` against disk safely.
pub fn resolve_project_entry_in_dir(root: &Path) -> ProjectEntryResolution {
    let pdd_json = root.join("pdd.json");
    match fs::symlink_metadata(&pdd_json) {
        Err(err) if err.kind() == ErrorKind::NotFound => return ProjectEntryResolution::absent(),
        Err(_) => {
            return ProjectEntryResolution::invalid(
                "Invalid pdd.json: expected a valid JSON object.",
            );
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return ProjectEntryResolution::invalid(
                    "Invalid pdd.json: expected a regular file.",
                );
            }
        }
    }

    let bytes = match read_regular_bytes(root, "pdd.json", MAX_PDD_JSON_BYTES, false) {
        ReadStatus::Ok(b) => b,
        ReadStatus::Missing => return ProjectEntryResolution::absent(),
        ReadStatus::TooLarge | ReadStatus::Symlink | ReadStatus::NonFile => {
            return ProjectEntryResolution::invalid("Invalid pdd.json: expected a regular file.");
        }
        ReadStatus::IoError(_) => {
            return ProjectEntryResolution::invalid(
                "Invalid pdd.json: expected a valid JSON object.",
            );
        }
    };
    let Ok(text) = String::from_utf8(bytes) else {
        return ProjectEntryResolution::invalid("Invalid pdd.json: expected a valid JSON object.");
    };

    let parsed = resolve_project_entry(Some(&text), None);
    if !parsed.present || !parsed.valid {
        return parsed;
    }
    let Some(entry) = parsed.entry else {
        return ProjectEntryResolution::absent();
    };

    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let mut cur = real_root.clone();
    let segments: Vec<&str> = entry.split('/').collect();
    for (idx, seg) in segments.iter().enumerate() {
        if seg.eq_ignore_ascii_case(".git") {
            return ProjectEntryResolution::invalid(
                "Invalid pdd.json \"entry\": path must stay inside the repository without traversal or backslashes.",
            );
        }
        cur.push(seg);
        let is_last = idx + 1 == segments.len();
        match fs::symlink_metadata(&cur) {
            Err(err) if err.kind() == ErrorKind::NotFound => {
                return ProjectEntryResolution::invalid(format!(
                    "Invalid pdd.json \"entry\": target file \"{entry}\" was not found."
                ));
            }
            Err(_) => {
                return ProjectEntryResolution::invalid(format!(
                    "Invalid pdd.json \"entry\": target file \"{entry}\" cannot be safely inspected."
                ));
            }
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return ProjectEntryResolution::invalid(
                        "Invalid pdd.json \"entry\": symlinks are not allowed in the entry path.",
                    );
                }
                if is_last {
                    if !meta.file_type().is_file() {
                        return ProjectEntryResolution::invalid(format!(
                            "Invalid pdd.json \"entry\": target file \"{entry}\" was not found."
                        ));
                    }
                } else if !meta.file_type().is_dir() {
                    return ProjectEntryResolution::invalid(format!(
                        "Invalid pdd.json \"entry\": target file \"{entry}\" was not found."
                    ));
                }
            }
        }
    }
    let Ok(real_target) = fs::canonicalize(&cur) else {
        return ProjectEntryResolution::invalid(format!(
            "Invalid pdd.json \"entry\": target file \"{entry}\" was not found."
        ));
    };
    match rel_posix(&real_root, &real_target) {
        Some(rel) if !rel.is_empty() && rel != ".." && !rel.starts_with("../") => {
            ProjectEntryResolution::ok(entry)
        }
        _ => ProjectEntryResolution::invalid(
            "Invalid pdd.json \"entry\": path must stay inside the repository without traversal or backslashes.",
        ),
    }
}

fn walk_rel_files(root: &Path, suffix: &str, skip_dirs: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![(String::new(), 0usize)];
    while let Some((rel_dir, depth)) = stack.pop() {
        if depth > MAX_SCAN_DEPTH || out.len() >= MAX_SCAN_FILES {
            continue;
        }
        let abs_dir = if rel_dir.is_empty() {
            root.to_path_buf()
        } else {
            root.join(&rel_dir)
        };
        let Ok(entries) = fs::read_dir(&abs_dir) else {
            continue;
        };
        let mut sorted: Vec<_> = entries.flatten().collect();
        sorted.sort_by_key(|e| e.file_name());
        for entry in sorted {
            if out.len() >= MAX_SCAN_FILES {
                break;
            }
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if ft.is_symlink() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            let rel = if rel_dir.is_empty() {
                name.clone()
            } else {
                format!("{rel_dir}/{name}")
            };
            if ft.is_dir() {
                let lower = name.to_ascii_lowercase();
                if !name.starts_with('.')
                    && !skip_dirs
                        .iter()
                        .any(|s| s.eq_ignore_ascii_case(&name) || *s == lower)
                {
                    stack.push((rel, depth + 1));
                }
            } else if ft.is_file() && name.ends_with(suffix) {
                out.push(rel);
            }
        }
    }
    out.sort();
    out
}

fn is_plain_http_prompt(text: &str) -> bool {
    static HTTP_RE: OnceLock<Regex> = OnceLock::new();
    HTTP_RE
        .get_or_init(|| {
            Regex::new(r"\bHTTP\s+(?:GET|POST|PUT|PATCH|DELETE|HEAD|OPTIONS)\s+/").expect("re")
        })
        .is_match(text)
}

fn is_ui_screen_prompt(text: &str) -> bool {
    static UI_LINK_RE: OnceLock<Regex> = OnceLock::new();
    static UI_OP_RE: OnceLock<Regex> = OnceLock::new();
    if UI_LINK_RE
        .get_or_init(|| Regex::new(r"\]\([^)\n]*\.ui\.svg(?:#[^)\n]*)?\)").expect("re"))
        .is_match(text)
    {
        return true;
    }
    if UI_OP_RE
        .get_or_init(|| {
            Regex::new(r"(?m)(?:^###\s+`(?:render|handle_event)`\s*$|^\|[ \t]*`(?:render|handle_event)`[ \t]*\||`[^`\n]*\b(?:render|handle_event)\s*\()")
                .expect("re")
        })
        .is_match(text)
    {
        return true;
    }
    let low = text.to_ascii_lowercase();
    low.contains("<main") || low.contains("data-pdd-op")
}

fn scenario_has_cli_step(doc: &Value) -> bool {
    let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
        return false;
    };
    for step in steps {
        let Some(obj) = step.as_object() else {
            continue;
        };
        if obj
            .get("input")
            .and_then(|v| v.get("argv"))
            .and_then(Value::as_array)
            .is_some_and(|arr| arr.iter().all(Value::is_string))
        {
            return true;
        }
        if let Some(checks) = obj.get("checks") {
            let check_lists: Vec<&Vec<Value>> = match checks {
                Value::Array(arr) => vec![arr],
                Value::Object(map) => map.values().filter_map(Value::as_array).collect(),
                _ => Vec::new(),
            };
            for list in check_lists {
                for chk in list {
                    if let Some(arr) = chk.as_array() {
                        if arr.iter().any(|item| {
                            matches!(item.as_str(), Some("/stdout" | "/stderr" | "/exit_code"))
                        }) {
                            return true;
                        }
                    } else if let Some(chk_obj) = chk.as_object() {
                        if matches!(
                            chk_obj.get("path").and_then(Value::as_str),
                            Some("/stdout" | "/stderr" | "/exit_code")
                        ) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn repo_has_cli_scenario(root: &Path) -> bool {
    for dir in ["tests", "test"] {
        let test_dir = root.join(dir);
        if !test_dir.is_dir() {
            continue;
        }
        let files = walk_rel_files(&test_dir, ".json", NON_SCENARIO_TEST_DIRS);
        for rel in files {
            let rel_from_root = format!("{dir}/{rel}");
            let ReadStatus::Ok(bytes) =
                read_regular_bytes(root, &rel_from_root, MAX_PROMPT_SCAN_BYTES, false)
            else {
                continue;
            };
            let Ok(doc) = serde_json::from_slice::<Value>(&bytes) else {
                continue;
            };
            if scenario_has_cli_step(&doc) {
                return true;
            }
        }
    }
    false
}

fn normalize_rel_link(from_prompt: &str, raw_target: &str) -> Option<String> {
    let target = raw_target
        .split('#')
        .next()
        .unwrap_or(raw_target)
        .trim()
        .replace('\\', "/");
    if target.is_empty()
        || target.starts_with('/')
        || target.contains("://")
        || !target.ends_with(".prompt.md")
    {
        return None;
    }
    let mut parts: Vec<&str> = from_prompt.split('/').collect();
    parts.pop(); // drop filename
    for seg in target.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            other => parts.push(other),
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("/"))
    }
}

fn prompt_md_links(from_prompt: &str, text: &str) -> Vec<String> {
    static LINK_RE: OnceLock<Regex> = OnceLock::new();
    let re = LINK_RE
        .get_or_init(|| Regex::new(r"\]\(([^)\n]+?\.prompt\.md(?:#[^)\n]*)?)\)").expect("re"));
    re.captures_iter(text)
        .filter_map(|cap| normalize_rel_link(from_prompt, &cap[1]))
        .collect()
}

fn root_ui_rank(path: &str) -> (usize, usize, &str) {
    let depth = path.matches('/').count();
    let stem = path
        .rsplit('/')
        .next()
        .unwrap_or(path)
        .strip_suffix(".prompt.md")
        .unwrap_or(path)
        .to_ascii_lowercase();
    let name_rank = match stem.as_str() {
        "app" | "index" | "main" | "home" | "root" => 0,
        _ => 1,
    };
    (depth, name_rank, path)
}

/// Prefer a root UI screen prompt when running `pdd .` without a declared `pdd.json` `"entry"`.
/// Returns `None` when `app-map.json` exists, when CLI or HTTP programs exist (mixed projects),
/// or when no UI screen prompt is found.
pub fn select_root_ui_prompt_in_dir(root: &Path) -> Option<String> {
    let Ok(upload_policy) = load_runtime_upload_policy(root) else {
        return None;
    };
    if root.join("app-map.json").is_file() || root.join("app/app-map.json").is_file() {
        return None;
    }
    if repo_has_cli_scenario(root) {
        return None;
    }

    let prompt_files: Vec<String> = walk_rel_files(root, ".prompt.md", SKIP_SCAN_DIRS)
        .into_iter()
        .filter(|rel| upload_policy.allows(rel))
        .collect();
    if prompt_files.is_empty() {
        return None;
    }

    let mut texts: BTreeMap<String, String> = BTreeMap::new();
    let mut ui_prompts: Vec<String> = Vec::new();
    for rel in &prompt_files {
        let ReadStatus::Ok(bytes) = read_regular_bytes(root, rel, MAX_PROMPT_SCAN_BYTES, false)
        else {
            continue;
        };
        let Ok(text) = String::from_utf8(bytes) else {
            continue;
        };
        if is_plain_http_prompt(&text) {
            return None;
        }
        if is_ui_screen_prompt(&text) {
            ui_prompts.push(rel.clone());
        }
        texts.insert(rel.clone(), text);
    }

    if ui_prompts.is_empty() {
        return None;
    }

    let mut depended_on: BTreeSet<String> = BTreeSet::new();
    for (src, text) in &texts {
        for dep in prompt_md_links(src, text) {
            if dep != *src {
                depended_on.insert(dep);
            }
        }
    }

    let mut candidates: Vec<&String> = ui_prompts
        .iter()
        .filter(|p| !depended_on.contains(p.as_str()))
        .collect();
    if candidates.is_empty() {
        candidates = ui_prompts.iter().collect();
    }
    candidates.sort_by_key(|p| root_ui_rank(p));
    candidates.first().map(|s| (*s).clone())
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn resolve_project_entry_accepts_prompt_and_story_and_normalizes_dot_slash() {
        let existing = vec![
            "prompts/inbox.prompt.md".to_string(),
            "user_stories/inbox.md".to_string(),
        ];
        let prompt = resolve_project_entry(
            Some(r#"{"entry": "./prompts/inbox.prompt.md"}"#),
            Some(&existing),
        );
        assert_eq!(
            prompt,
            ProjectEntryResolution::ok("prompts/inbox.prompt.md".to_string())
        );

        let story = resolve_project_entry(
            Some(r#"{"entry": "  ./user_stories/inbox.md  "}"#),
            Some(&existing),
        );
        assert_eq!(
            story,
            ProjectEntryResolution::ok("user_stories/inbox.md".to_string())
        );
    }

    #[test]
    fn resolve_project_entry_handles_absent_and_null() {
        assert_eq!(
            resolve_project_entry(None, None),
            ProjectEntryResolution::absent()
        );
        assert_eq!(
            resolve_project_entry(Some("   "), None),
            ProjectEntryResolution::absent()
        );
        assert_eq!(
            resolve_project_entry(Some(r#"{"verify": {"test": "cargo test"}}"#), None),
            ProjectEntryResolution::absent()
        );
        assert_eq!(
            resolve_project_entry(Some(r#"{"entry": null}"#), None),
            ProjectEntryResolution::absent()
        );
    }

    #[test]
    fn resolve_project_entry_fails_closed_on_all_invalid_shapes() {
        for (input, needle) in [
            ("{not valid json", "pdd.json"),
            ("[]", "pdd.json"),
            (r#"{"entry": ""}"#, "\"entry\""),
            (r#"{"entry": "   "}"#, "\"entry\""),
            (r#"{"entry": 42}"#, "\"entry\""),
            (r#"{"entry": "../secrets.prompt.md"}"#, "traversal"),
            (r#"{"entry": "prompts\\inbox.prompt.md"}"#, "backslashes"),
            (r#"{"entry": "/etc/passwd.prompt.md"}"#, "repository"),
            (r#"{"entry": "C:prompts/inbox.prompt.md"}"#, "repository"),
            (r#"{"entry": "prompts/a\u0000.prompt.md"}"#, "repository"),
            (r#"{"entry": "prompts/a\u0085.prompt.md"}"#, "repository"),
            (r#"{"entry": "prompts/a\u009b.prompt.md"}"#, "repository"),
            (r#"{"entry": ".git/hooks/evil.prompt.md"}"#, "repository"),
            (r#"{"entry": "src/app.ts"}"#, ".prompt.md"),
            (r#"{"entry": ".prompt.md"}"#, ".prompt.md"),
            (r#"{"entry": "user_stories/.md"}"#, "user_stories/*.md"),
        ] {
            let res = resolve_project_entry(Some(input), None);
            assert!(res.present, "{input}");
            assert!(!res.valid, "{input}: {res:?}");
            assert!(
                res.error.as_deref().unwrap_or("").contains(needle),
                "{input}: {:?}",
                res.error
            );
        }

        let missing = resolve_project_entry(
            Some(r#"{"entry": "prompts/missing.prompt.md"}"#),
            Some(&["prompts/inbox.prompt.md".to_string()]),
        );
        assert!(missing.present && !missing.valid);
        assert!(missing
            .error
            .as_deref()
            .unwrap_or("")
            .contains("prompts/missing.prompt.md"));
    }

    #[test]
    fn select_root_ui_prompt_prefers_root_ui_over_bridge_and_skips_mixed_or_app_map() {
        let dir = tempdir().unwrap();
        fs::create_dir_all(dir.path().join("prompts")).unwrap();
        fs::create_dir_all(dir.path().join("tests")).unwrap();
        fs::write(
            dir.path().join("prompts/bridge.prompt.md"),
            "# Bridge\n\n## Interface\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `sync` | `{}` | `{}` | — | — |\n",
        )
        .unwrap();
        fs::write(
            dir.path().join("prompts/inbox.prompt.md"),
            "# Inbox\n\n![Inbox](inbox.ui.svg)\n\n## Dependencies\n- [Bridge](bridge.prompt.md)\n\n### `render`\nRender inbox screen.\n",
        )
        .unwrap();
        fs::write(
            dir.path().join("tests/bridge.json"),
            r#"{"entry_path":"prompts/bridge.prompt.md","steps":[{"id":"s1","op":"sync","input":{},"checks":[["c1","result","/ok","=",true]]}]}"#,
        )
        .unwrap();

        assert_eq!(
            select_root_ui_prompt_in_dir(dir.path()).as_deref(),
            Some("prompts/inbox.prompt.md")
        );

        // Adding a CLI scenario makes it mixed CLI+UI -> must return None.
        fs::write(
            dir.path().join("tests/tool.json"),
            r#"{"entry_path":"prompts/tool.prompt.md","steps":[{"id":"s1","op":"main","input":{"argv":[]},"checks":[["c1","result","/stdout","=","ok"]]}]}"#,
        )
        .unwrap();
        assert_eq!(select_root_ui_prompt_in_dir(dir.path()), None);

        // Removing CLI scenario and adding app-map.json -> must return None.
        fs::remove_file(dir.path().join("tests/tool.json")).unwrap();
        fs::write(dir.path().join("app-map.json"), "{}").unwrap();
        assert_eq!(select_root_ui_prompt_in_dir(dir.path()), None);
    }

    #[test]
    fn select_root_ui_prompt_respects_runtime_upload_scope() {
        let dir = tempdir().unwrap();
        fs::create_dir_all(dir.path().join("prompts")).unwrap();
        fs::create_dir_all(dir.path().join("runtime/prompts")).unwrap();
        fs::write(
            dir.path().join("prompts/app.prompt.md"),
            "# Outside\n\n### `render`\nRender outside scope.\n",
        )
        .unwrap();
        fs::write(
            dir.path().join("runtime/prompts/inbox.prompt.md"),
            "# Scoped Inbox\n\n### `render`\nRender inside scope.\n",
        )
        .unwrap();
        fs::write(
            dir.path().join("pdd.json"),
            r#"{"runtime": {"root": "runtime"}}"#,
        )
        .unwrap();

        assert_eq!(
            select_root_ui_prompt_in_dir(dir.path()).as_deref(),
            Some("runtime/prompts/inbox.prompt.md")
        );

        // Invalid runtime config returns None so run_try_ext reports the exit-4 scope error.
        fs::write(
            dir.path().join("pdd.json"),
            r#"{"runtime": {"root": "../escape"}}"#,
        )
        .unwrap();
        assert_eq!(select_root_ui_prompt_in_dir(dir.path()), None);
    }

    #[cfg(unix)]
    #[test]
    fn resolve_project_entry_in_dir_rejects_symlinks_in_config_or_entry_path() {
        use std::os::unix::fs::symlink;

        // 1. In-repo symlink leaf (e.g. prompts/leak.prompt.md -> ../.env)
        let dir = tempdir().unwrap();
        fs::create_dir_all(dir.path().join("prompts")).unwrap();
        fs::write(dir.path().join(".env"), "SECRET=1\n").unwrap();
        symlink("../.env", dir.path().join("prompts/leak.prompt.md")).unwrap();
        fs::write(
            dir.path().join("pdd.json"),
            r#"{"entry": "prompts/leak.prompt.md"}"#,
        )
        .unwrap();
        let in_repo_link = resolve_project_entry_in_dir(dir.path());
        assert!(
            in_repo_link.present && !in_repo_link.valid,
            "{in_repo_link:?}"
        );
        assert!(
            in_repo_link
                .error
                .as_deref()
                .unwrap_or("")
                .contains("symlink"),
            "{in_repo_link:?}"
        );

        // 2. Out-of-repo symlink leaf
        let outside = tempdir().unwrap();
        let outside_prompt = outside.path().join("ext.prompt.md");
        fs::write(&outside_prompt, "# Ext\n").unwrap();
        symlink(&outside_prompt, dir.path().join("prompts/ext.prompt.md")).unwrap();
        fs::write(
            dir.path().join("pdd.json"),
            r#"{"entry": "prompts/ext.prompt.md"}"#,
        )
        .unwrap();
        let out_link = resolve_project_entry_in_dir(dir.path());
        assert!(out_link.present && !out_link.valid, "{out_link:?}");

        // 3. Symlinked parent directory inside entry path
        fs::create_dir_all(outside.path().join("dir")).unwrap();
        fs::write(outside.path().join("dir/a.prompt.md"), "# A\n").unwrap();
        symlink(outside.path().join("dir"), dir.path().join("prompts/sub")).unwrap();
        fs::write(
            dir.path().join("pdd.json"),
            r#"{"entry": "prompts/sub/a.prompt.md"}"#,
        )
        .unwrap();
        let dir_link = resolve_project_entry_in_dir(dir.path());
        assert!(dir_link.present && !dir_link.valid, "{dir_link:?}");

        // 4. Symlinked pdd.json
        let dir2 = tempdir().unwrap();
        let ext_cfg = outside.path().join("ext-pdd.json");
        fs::write(&ext_cfg, r#"{"entry": "prompts/inbox.prompt.md"}"#).unwrap();
        symlink(&ext_cfg, dir2.path().join("pdd.json")).unwrap();
        let cfg_link = resolve_project_entry_in_dir(dir2.path());
        assert!(cfg_link.present && !cfg_link.valid, "{cfg_link:?}");
        assert!(
            cfg_link.error.as_deref().unwrap_or("").contains("pdd.json"),
            "{cfg_link:?}"
        );
    }
}

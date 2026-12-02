mod inventory;

pub use inventory::{
    detect_shadow_binaries, find_conflict_markers, find_executable_only_markers,
    format_shadow_binary_error_parts, match_shadow_bin_path, ConflictHit, FocusHit, ShadowBinMatch,
    ShadowBinaryHit, SHADOW_RUNTIME_BINS,
};

use crate::rules::scope::DiffEntryLite;
use inventory::doc_or_fixture_re;
use pdd_core::ownership::is_test_prompt_path;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{
    git_exec, git_show, merge_base, resolve_commit, resolve_default_base_ref, split_null_tokens,
};
use pdd_infra::redact::{cause_text, format_teaching_detail};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

#[derive(Debug, Clone)]
pub struct DiffSpotlightEntry {
    pub status: String,
    pub old_path: String,
    pub new_path: String,
    pub before: String,
    pub after: String,
    pub untracked: Option<bool>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DiffErrorItem {
    path: String,
    line: usize,
    code: String,
    formatted: String,
}

impl DiffErrorItem {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn formatted(&self) -> &str {
        &self.formatted
    }
}

pub fn format_shadow_binary_error(
    rel_path: &str,
    source: Option<&str>,
    rerun: &str,
) -> DiffErrorItem {
    let (path, formatted) = format_shadow_binary_error_parts(rel_path, source, rerun);
    DiffErrorItem {
        path,
        line: 1,
        code: "diff-shadow-bin".to_string(),
        formatted,
    }
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DiffSpotlightResult {
    ok: bool,
    base_available: bool,
    base_ref: Option<String>,
    base_sha: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    base_error: Option<String>,
    touched_files: Vec<String>,
    changed_entries: Vec<DiffEntryLite>,
    deleted_paths: Vec<String>,
    errors: Vec<DiffErrorItem>,
    advisories: Vec<String>,
    removed_tests: Vec<Value>,
    moved_tests: Vec<Value>,
    added_tests: Vec<Value>,
    new_skips: Vec<Value>,
    assertion_drops: Vec<Value>,
    table_drops: Vec<Value>,
    snapshot_edits: Vec<String>,
    harness_edits: Vec<String>,
    mock_only_boundary_tests: Vec<Value>,
}

impl DiffSpotlightResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn base_available(&self) -> bool {
        self.base_available
    }

    pub fn base_ref(&self) -> Option<&str> {
        self.base_ref.as_deref()
    }

    pub fn base_sha(&self) -> Option<&str> {
        self.base_sha.as_deref()
    }

    pub fn base_error(&self) -> Option<&str> {
        self.base_error.as_deref()
    }

    pub fn touched_files(&self) -> &[String] {
        &self.touched_files
    }

    pub fn changed_entries(&self) -> &[DiffEntryLite] {
        &self.changed_entries
    }

    pub fn deleted_paths(&self) -> &[String] {
        &self.deleted_paths
    }

    pub fn errors(&self) -> &[DiffErrorItem] {
        &self.errors
    }

    pub fn advisories(&self) -> &[String] {
        &self.advisories
    }

    pub fn snapshot_edits(&self) -> &[String] {
        &self.snapshot_edits
    }

    pub fn harness_edits(&self) -> &[String] {
        &self.harness_edits
    }
}

fn snapshot_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)\.snap$|(?:^|/)__snapshots__/").expect("re"))
}

fn harness_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:^|/)(?:pdd\.json|rules/lint/[^/]+\.json|package\.json|vitest\.config\.[^/]+|jest\.config\.[^/]+|pytest\.ini|pyproject\.toml|conftest\.py|tox\.ini|setup\.cfg|\.github/workflows/[^/]+\.ya?ml)$",
        )
        .expect("re")
    })
}

pub fn analyze_diff_entries(entries: &[DiffSpotlightEntry]) -> DiffSpotlightResult {
    let mut snapshot_edits: Vec<String> = Vec::new();
    let mut harness_edits: Vec<String> = Vec::new();
    let mut errors: Vec<DiffErrorItem> = Vec::new();

    for entry in entries {
        let new_path = entry.new_path.as_str();
        let old_path = entry.old_path.as_str();
        let active_path = if !new_path.is_empty() {
            new_path
        } else {
            old_path
        };

        if !new_path.is_empty() && match_shadow_bin_path(new_path).is_some() {
            let source = match entry.untracked {
                Some(true) => "untracked",
                Some(false) => "tracked",
                None => "diff",
            };
            errors.push(format_shadow_binary_error(
                new_path,
                Some(source),
                "pdd lint --diff",
            ));
        }

        if !new_path.is_empty() && !entry.after.is_empty() {
            for hit in find_executable_only_markers(&entry.after, new_path) {
                let detail = format_teaching_detail(
                    &format!(
                        "Executable focus marker \"{}(\" in {}:{} skips the rest of the test suite",
                        hit.marker(),
                        hit.path(),
                        hit.line()
                    ),
                    &format!(
                        "Remove \".only\" / \"{}\" at {}:{}",
                        hit.marker(),
                        hit.path(),
                        hit.line()
                    ),
                    "pdd lint --diff",
                );
                errors.push(DiffErrorItem {
                    path: hit.path().to_string(),
                    line: hit.line(),
                    code: "diff-focus-only".to_string(),
                    formatted: format!(
                        "Error: diff gate: {}:{} [diff-focus-only] {detail}",
                        hit.path(),
                        hit.line()
                    ),
                });
            }
            for hit in find_conflict_markers(&entry.after, new_path) {
                let detail = format_teaching_detail(
                    &format!(
                        "Unresolved merge conflict marker at {}:{}",
                        hit.path(),
                        hit.line()
                    ),
                    &format!(
                        "Resolve the conflict block at {}:{} and remove conflict markers",
                        hit.path(),
                        hit.line()
                    ),
                    "pdd lint --diff",
                );
                errors.push(DiffErrorItem {
                    path: hit.path().to_string(),
                    line: hit.line(),
                    code: "diff-conflict-marker".to_string(),
                    formatted: format!(
                        "Error: diff gate: {}:{} [diff-conflict-marker] {detail}",
                        hit.path(),
                        hit.line()
                    ),
                });
            }
            if is_test_prompt_path(new_path) {
                let detail = format_teaching_detail(
                    &format!(
                        "Misplaced test prompt \"{new_path}\" violates PDD ownership (prompts own production modules, not test files)"
                    ),
                    &format!("Delete {new_path} and keep test assertions in native test files"),
                    "pdd lint --diff",
                );
                errors.push(DiffErrorItem {
                    path: new_path.to_string(),
                    line: 1,
                    code: "misplaced-test-prompt".to_string(),
                    formatted: format!(
                        "Error: diff gate: {new_path}:1 [misplaced-test-prompt] {detail}"
                    ),
                });
            }
        }

        if snapshot_path_re().is_match(active_path) {
            snapshot_edits.push(active_path.to_string());
        }
        if harness_path_re().is_match(active_path) {
            if active_path.ends_with("package.json") {
                let before_script =
                    serde_json::from_str::<Value>(&entry.before)
                        .ok()
                        .and_then(|v| {
                            v.get("scripts")
                                .and_then(|s| s.get("test"))
                                .and_then(Value::as_str)
                                .map(String::from)
                        });
                let after_script = serde_json::from_str::<Value>(&entry.after)
                    .ok()
                    .and_then(|v| {
                        v.get("scripts")
                            .and_then(|s| s.get("test"))
                            .and_then(Value::as_str)
                            .map(String::from)
                    });
                let changed = if before_script.is_some() || after_script.is_some() {
                    before_script != after_script
                } else {
                    entry.before != entry.after
                };
                if changed {
                    harness_edits.push(format!("{active_path} (scripts.test)"));
                }
            } else {
                harness_edits.push(active_path.to_string());
            }
        }
    }

    let mut advisories = Vec::new();
    if !snapshot_edits.is_empty() {
        advisories.push(format!(
            "Diff spotlight: snapshot file(s) modified ({})",
            snapshot_edits.join(", ")
        ));
    }
    if !harness_edits.is_empty() {
        advisories.push(format!(
            "Diff spotlight: test harness / CI config edited ({})",
            harness_edits.join(", ")
        ));
    }

    DiffSpotlightResult {
        ok: errors.is_empty(),
        base_available: true,
        base_ref: None,
        base_sha: None,
        base_error: None,
        touched_files: Vec::new(),
        changed_entries: Vec::new(),
        deleted_paths: Vec::new(),
        errors,
        advisories,
        removed_tests: Vec::new(),
        moved_tests: Vec::new(),
        added_tests: Vec::new(),
        new_skips: Vec::new(),
        assertion_drops: Vec::new(),
        table_drops: Vec::new(),
        snapshot_edits,
        harness_edits,
        mock_only_boundary_tests: Vec::new(),
    }
}

fn base_unavailable_result(base_ref: Option<&str>, reason: String) -> DiffSpotlightResult {
    let detail = format_teaching_detail(
        &reason,
        "Pass a valid local git ref via --diff <REF> or commit an initial base commit",
        "pdd lint --diff",
    );
    DiffSpotlightResult {
        ok: false,
        base_available: false,
        base_ref: base_ref.map(String::from),
        base_sha: None,
        base_error: Some(reason),
        touched_files: Vec::new(),
        changed_entries: Vec::new(),
        deleted_paths: Vec::new(),
        errors: vec![DiffErrorItem {
            path: ".".to_string(),
            line: 1,
            code: "diff-base-unavailable".to_string(),
            formatted: format!("Error: diff gate: .:1 [diff-base-unavailable] {detail}"),
        }],
        advisories: Vec::new(),
        removed_tests: Vec::new(),
        moved_tests: Vec::new(),
        added_tests: Vec::new(),
        new_skips: Vec::new(),
        assertion_drops: Vec::new(),
        table_drops: Vec::new(),
        snapshot_edits: Vec::new(),
        harness_edits: Vec::new(),
        mock_only_boundary_tests: Vec::new(),
    }
}

pub fn run_diff_spotlight(
    cwd: &Path,
    base_ref: Option<&str>,
    filter_paths: Option<&HashSet<String>>,
) -> DiffSpotlightResult {
    let Ok(real_root) = fs::canonicalize(cwd) else {
        return base_unavailable_result(
            base_ref,
            "Could not resolve repository working directory.".to_string(),
        );
    };
    let resolved_base = match base_ref
        .filter(|s| !s.is_empty())
        .map(String::from)
        .or_else(|| resolve_default_base_ref(&real_root))
    {
        Some(r) => r,
        None => {
            return base_unavailable_result(
                base_ref,
                "Could not resolve a default base commit locally.".to_string(),
            )
        }
    };
    let Some(resolved_commit) = resolve_commit(&real_root, &resolved_base) else {
        return base_unavailable_result(
            Some(&resolved_base),
            format!("Base ref \"{resolved_base}\" could not be resolved locally."),
        );
    };
    let Some(base_sha) = merge_base(&real_root, "HEAD", &resolved_commit) else {
        return base_unavailable_result(
            Some(&resolved_base),
            format!(
                "git merge-base between HEAD and \"{resolved_base}\" failed: no common ancestor"
            ),
        );
    };

    let diff_res = git_exec(
        &real_root,
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--name-status",
            "-z",
            "--find-renames",
            &base_sha,
            "--",
        ],
    );
    if !diff_res.ok() {
        return base_unavailable_result(
            Some(&resolved_base),
            format!(
                "git diff against base \"{resolved_base}\" failed: {}",
                cause_text(&diff_res.stderr_utf8(), &[])
            ),
        );
    }

    let fields = split_null_tokens(&diff_res.stdout_utf8());
    let mut entries: Vec<DiffSpotlightEntry> = Vec::new();
    let mut seen_paths: BTreeSet<String> = BTreeSet::new();
    let mut seen_new_paths: HashSet<String> = HashSet::new();
    let mut i = 0usize;
    while i < fields.len() {
        let st = fields[i].clone();
        i += 1;
        if i >= fields.len() {
            break;
        }
        let first = fields[i].clone();
        i += 1;
        let second = if st.starts_with('R') || st.starts_with('C') {
            if i >= fields.len() {
                break;
            }
            let s = fields[i].clone();
            i += 1;
            s
        } else {
            first.clone()
        };
        let old_path = if st == "A" { String::new() } else { first };
        let new_path = if st == "D" { String::new() } else { second };
        let before = if !old_path.is_empty() && old_path.ends_with("package.json") {
            git_show(&real_root, &format!("{base_sha}:{old_path}")).unwrap_or_default()
        } else {
            String::new()
        };
        let after = if !new_path.is_empty() {
            read_safe_utf8(&real_root, &new_path, DEFAULT_MAX_FILE_BYTES).unwrap_or_default()
        } else {
            String::new()
        };
        if !new_path.is_empty() {
            seen_paths.insert(new_path.clone());
            seen_new_paths.insert(new_path.clone());
        }
        if !old_path.is_empty() {
            seen_paths.insert(old_path.clone());
        }
        entries.push(DiffSpotlightEntry {
            status: st,
            old_path,
            new_path,
            before,
            after,
            untracked: Some(false),
        });
    }

    let untracked = git_exec(
        &real_root,
        &["ls-files", "--others", "--exclude-standard", "-z"],
    );
    if !untracked.ok() {
        return base_unavailable_result(
            Some(&resolved_base),
            format!(
                "git ls-files failed while collecting untracked files: {}",
                cause_text(&untracked.stderr_utf8(), &[])
            ),
        );
    }
    for rel in split_null_tokens(&untracked.stdout_utf8()) {
        if seen_new_paths.contains(&rel) {
            continue;
        }
        seen_new_paths.insert(rel.clone());
        seen_paths.insert(rel.clone());
        let after = read_safe_utf8(&real_root, &rel, DEFAULT_MAX_FILE_BYTES).unwrap_or_default();
        entries.push(DiffSpotlightEntry {
            status: "A".to_string(),
            old_path: String::new(),
            new_path: rel,
            before: String::new(),
            after,
            untracked: Some(true),
        });
    }

    let filter_set: Option<HashSet<&str>> =
        filter_paths.map(|set| set.iter().map(String::as_str).collect());
    let scoped_entries: Vec<DiffSpotlightEntry> = match filter_set {
        Some(ref set) => entries
            .iter()
            .filter(|e| {
                (!e.new_path.is_empty() && set.contains(e.new_path.as_str()))
                    || (!e.old_path.is_empty() && set.contains(e.old_path.as_str()))
            })
            .cloned()
            .collect(),
        None => entries.clone(),
    };

    let present_new_paths: HashSet<&str> = entries
        .iter()
        .filter(|e| !e.new_path.is_empty())
        .map(|e| e.new_path.as_str())
        .collect();
    let deleted_paths: Vec<String> = entries
        .iter()
        .filter(|e| {
            !e.old_path.is_empty()
                && (e.status == "D" || (e.status.starts_with('R') && e.old_path != e.new_path))
                && !present_new_paths.contains(e.old_path.as_str())
        })
        .map(|e| e.old_path.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let changed_entries: Vec<DiffEntryLite> = entries
        .iter()
        .map(|e| DiffEntryLite::new(&e.status, &e.old_path, &e.new_path))
        .collect();

    let mut analysis = analyze_diff_entries(&scoped_entries);
    let present_new_vec: Vec<String> = present_new_paths.iter().map(|s| (*s).to_string()).collect();
    for hit in detect_shadow_binaries(Some(&real_root), &present_new_vec, Some(&base_sha)) {
        if !analysis
            .errors
            .iter()
            .any(|e| e.code == "diff-shadow-bin" && e.path == hit.path())
        {
            analysis.errors.push(format_shadow_binary_error(
                hit.path(),
                Some(hit.source()),
                "pdd lint --diff",
            ));
            analysis.ok = false;
        }
    }

    let check_res = git_exec(&real_root, &["diff", "--check", &base_sha, "--"]);
    if check_res.status_code() == Some(2) {
        static CHECK_RE: OnceLock<Regex> = OnceLock::new();
        let cm_re = CHECK_RE.get_or_init(|| {
            Regex::new(r"(?i)^([^:]+):(\d+):\s*leftover conflict marker").expect("re")
        });
        for raw_line in check_res.stdout_utf8().split('\n') {
            let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
            let Some(cap) = cm_re.captures(line) else {
                continue;
            };
            let file = &cap[1];
            if doc_or_fixture_re().is_match(file) {
                continue;
            }
            if let Some(ref set) = filter_set {
                if !set.contains(file) {
                    continue;
                }
            }
            let line_no = cap[2].parse::<usize>().unwrap_or(1).max(1);
            if !analysis
                .errors
                .iter()
                .any(|e| e.code == "diff-conflict-marker" && e.path == file && e.line == line_no)
            {
                let detail = format_teaching_detail(
                    &format!(
                        "Leftover conflict marker reported by git diff --check at {file}:{line_no}"
                    ),
                    &format!("Resolve the conflict marker at {file}:{line_no}"),
                    "pdd lint --diff",
                );
                analysis.errors.push(DiffErrorItem {
                    path: file.to_string(),
                    line: line_no,
                    code: "diff-conflict-marker".to_string(),
                    formatted: format!(
                        "Error: diff gate: {file}:{line_no} [diff-conflict-marker] {detail}"
                    ),
                });
                analysis.ok = false;
            }
        }
    }

    analysis.base_available = true;
    analysis.base_ref = Some(resolved_base);
    analysis.base_sha = Some(base_sha);
    analysis.touched_files = seen_paths.into_iter().collect();
    analysis.changed_entries = changed_entries;
    analysis.deleted_paths = deleted_paths;
    analysis
}

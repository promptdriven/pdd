// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

mod inventory;

pub use inventory::{
    detect_shadow_binaries, find_conflict_markers, find_executable_only_markers,
    format_shadow_binary_error_parts, match_shadow_bin_path, ConflictHit, FocusHit, ShadowBinMatch,
    ShadowBinaryHit, SHADOW_RUNTIME_BINS,
};

use crate::rules::scope::DiffEntryLite;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, merge_base, resolve_default_base_ref, split_null_tokens};
use pdd_infra::redact::{cause_text, format_teaching_detail};
use serde::Serialize;
use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::Path;

pub const GIT_EMPTY_TREE_SHA: &str = "4b825dc642cb6eb9a060e54bf8d69288fbee4904";

const IMPLICIT_BASE_CANDIDATES: &[&str] = &[
    "origin/HEAD",
    "origin/main",
    "origin/master",
    "main",
    "master",
    "@{upstream}",
    "HEAD",
];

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
    invalid_explicit_base: bool,
    not_git: bool,
    base_ref: Option<String>,
    base_sha: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    base_error: Option<String>,
    note: Option<String>,
    touched_files: Vec<String>,
    changed_entries: Vec<DiffEntryLite>,
    deleted_paths: Vec<String>,
    errors: Vec<DiffErrorItem>,
    advisories: Vec<String>,
}

impl DiffSpotlightResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn base_available(&self) -> bool {
        self.base_available
    }

    pub fn invalid_explicit_base(&self) -> bool {
        self.invalid_explicit_base
    }

    pub fn not_git(&self) -> bool {
        self.not_git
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

    pub fn note(&self) -> Option<&str> {
        self.note.as_deref()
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
}

pub fn analyze_diff_entries(entries: &[DiffSpotlightEntry]) -> DiffSpotlightResult {
    let mut errors = Vec::new();
    for entry in entries {
        let new_path = entry.new_path.as_str();
        if !new_path.is_empty() && !entry.after.is_empty() {
            for hit in find_executable_only_markers(&entry.after, new_path) {
                let detail = format_teaching_detail(
                    &format!(
                        "Executable focus marker \"{}\" in {}:{} skips the rest of the test suite",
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
                        "Unresolved merge conflict marker block at {}:{}",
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
        }
    }

    DiffSpotlightResult {
        ok: errors.is_empty(),
        base_available: true,
        invalid_explicit_base: false,
        not_git: false,
        base_ref: None,
        base_sha: None,
        base_error: None,
        note: None,
        touched_files: Vec::new(),
        changed_entries: Vec::new(),
        deleted_paths: Vec::new(),
        errors,
        advisories: Vec::new(),
    }
}

fn base_unavailable_result(
    base_ref: Option<&str>,
    reason: String,
    invalid_explicit_base: bool,
    not_git: bool,
) -> DiffSpotlightResult {
    let detail = format_teaching_detail(
        &reason,
        "Pass a valid local git ref via --diff <REF> or commit an initial base commit",
        "pdd lint --diff",
    );
    DiffSpotlightResult {
        ok: false,
        base_available: false,
        invalid_explicit_base,
        not_git,
        base_ref: base_ref.map(String::from),
        base_sha: None,
        base_error: Some(reason),
        note: None,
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
    }
}

fn has_control_chars(s: &str) -> bool {
    s.bytes().any(|b| b < 0x20 || b == 0x7f)
}

fn git_rev_parse_commit(real_root: &Path, ref_name: &str) -> Option<String> {
    let spec = format!("{ref_name}^{{commit}}");
    let res = git_exec(
        real_root,
        &["rev-parse", "--verify", "--end-of-options", &spec],
    );
    if res.ok() {
        let out = res.stdout_utf8().trim().to_string();
        if !out.is_empty() {
            return Some(out);
        }
    }
    None
}

enum ResolvedDiffBase {
    Ok {
        base_ref: String,
        base_sha: String,
        note: Option<String>,
    },
    Err {
        base_ref: Option<String>,
        reason: String,
        invalid_explicit_base: bool,
        not_git: bool,
    },
}

fn resolve_diff_base(
    real_root: &Path,
    explicit_base_ref: Option<&str>,
    strict_base: bool,
) -> ResolvedDiffBase {
    let git_dir = git_exec(real_root, &["rev-parse", "--git-dir"]);
    if !git_dir.ok() {
        return ResolvedDiffBase::Err {
            base_ref: explicit_base_ref.map(String::from),
            reason: "pdd lint --diff requires a Git repository.".to_string(),
            invalid_explicit_base: false,
            not_git: true,
        };
    }

    let explicit = explicit_base_ref.map(str::trim).filter(|s| !s.is_empty());
    if let Some(exp) = explicit {
        if exp.starts_with('-') || has_control_chars(exp) {
            return ResolvedDiffBase::Err {
                base_ref: Some(exp.to_string()),
                reason: format!(
                    "Invalid base ref \"{exp}\": base ref cannot start with \"-\" or contain control characters."
                ),
                invalid_explicit_base: true,
                not_git: false,
            };
        }
    }

    let head_sha = git_rev_parse_commit(real_root, "HEAD");
    let Some(head_sha) = head_sha else {
        if let Some(exp) = explicit {
            return ResolvedDiffBase::Err {
                base_ref: Some(exp.to_string()),
                reason: format!(
                    "Repository has no commits yet; cannot resolve base ref \"{exp}\"."
                ),
                invalid_explicit_base: true,
                not_git: false,
            };
        }
        if strict_base {
            return ResolvedDiffBase::Err {
                base_ref: None,
                reason: "Repository has no commits yet.".to_string(),
                invalid_explicit_base: false,
                not_git: false,
            };
        }
        return ResolvedDiffBase::Ok {
            base_ref: "empty-tree".to_string(),
            base_sha: GIT_EMPTY_TREE_SHA.to_string(),
            note: Some(
                "Note: repository has no commits yet; linting all working-tree files.".to_string(),
            ),
        };
    };

    if let Some(exp) = explicit {
        let Some(commit) = git_rev_parse_commit(real_root, exp) else {
            return ResolvedDiffBase::Err {
                base_ref: Some(exp.to_string()),
                reason: format!(
                    "\"{exp}\" is not a valid branch, tag, or commit in this repository."
                ),
                invalid_explicit_base: true,
                not_git: false,
            };
        };
        if let Some(mb) = merge_base(real_root, &head_sha, &commit) {
            return ResolvedDiffBase::Ok {
                base_ref: exp.to_string(),
                base_sha: mb,
                note: None,
            };
        }
        if strict_base {
            return ResolvedDiffBase::Err {
                base_ref: Some(exp.to_string()),
                reason: format!(
                    "git merge-base between HEAD and \"{exp}\" failed: no common ancestor"
                ),
                invalid_explicit_base: false,
                not_git: false,
            };
        }
        return ResolvedDiffBase::Ok {
            base_ref: exp.to_string(),
            base_sha: commit,
            note: Some(format!(
                "Note: shallow clone or no common ancestor with \"{exp}\"; diffing directly against {exp}."
            )),
        };
    }

    if strict_base {
        let Some(ref_name) = resolve_default_base_ref(real_root) else {
            return ResolvedDiffBase::Err {
                base_ref: None,
                reason: "Could not resolve a default base commit locally.".to_string(),
                invalid_explicit_base: false,
                not_git: false,
            };
        };
        let Some(commit) = git_rev_parse_commit(real_root, &ref_name) else {
            return ResolvedDiffBase::Err {
                base_ref: Some(ref_name.clone()),
                reason: format!("Base ref \"{ref_name}\" could not be resolved locally."),
                invalid_explicit_base: false,
                not_git: false,
            };
        };
        let Some(mb) = merge_base(real_root, &head_sha, &commit) else {
            return ResolvedDiffBase::Err {
                base_ref: Some(ref_name.clone()),
                reason: format!(
                    "git merge-base between HEAD and \"{ref_name}\" failed: no common ancestor"
                ),
                invalid_explicit_base: false,
                not_git: false,
            };
        };
        return ResolvedDiffBase::Ok {
            base_ref: ref_name,
            base_sha: mb,
            note: None,
        };
    }

    for &candidate in IMPLICIT_BASE_CANDIDATES {
        let Some(commit) = git_rev_parse_commit(real_root, candidate) else {
            continue;
        };
        if candidate == "HEAD" {
            let status = git_exec(real_root, &["status", "--porcelain"]);
            let is_clean = status.ok() && status.stdout_utf8().trim().is_empty();
            let count_res = git_exec(real_root, &["rev-list", "--count", "HEAD"]);
            let commit_count: usize = if count_res.ok() {
                count_res.stdout_utf8().trim().parse().unwrap_or(0)
            } else {
                0
            };
            if is_clean && commit_count == 1 {
                return ResolvedDiffBase::Ok {
                    base_ref: "HEAD".to_string(),
                    base_sha: GIT_EMPTY_TREE_SHA.to_string(),
                    note: Some(
                        "Note: no default base branch found; linting initial commit files."
                            .to_string(),
                    ),
                };
            }
            return ResolvedDiffBase::Ok {
                base_ref: "HEAD".to_string(),
                base_sha: head_sha,
                note: Some(
                    "Note: no default base branch found; diffing working tree against HEAD."
                        .to_string(),
                ),
            };
        }
        if let Some(mb) = merge_base(real_root, &head_sha, &commit) {
            return ResolvedDiffBase::Ok {
                base_ref: candidate.to_string(),
                base_sha: mb,
                note: None,
            };
        }
        return ResolvedDiffBase::Ok {
            base_ref: candidate.to_string(),
            base_sha: commit,
            note: Some(format!(
                "Note: shallow clone or no common ancestor with \"{candidate}\"; diffing directly against {candidate}."
            )),
        };
    }

    ResolvedDiffBase::Ok {
        base_ref: "empty-tree".to_string(),
        base_sha: GIT_EMPTY_TREE_SHA.to_string(),
        note: Some(
            "Note: no default base branch found; linting all working-tree files.".to_string(),
        ),
    }
}

pub fn run_diff_spotlight(
    cwd: &Path,
    base_ref: Option<&str>,
    filter_paths: Option<&HashSet<String>>,
) -> DiffSpotlightResult {
    run_diff_spotlight_with_options(cwd, base_ref, filter_paths, false)
}

pub fn run_diff_spotlight_with_options(
    cwd: &Path,
    base_ref: Option<&str>,
    filter_paths: Option<&HashSet<String>>,
    strict_base: bool,
) -> DiffSpotlightResult {
    let Ok(real_root) = fs::canonicalize(cwd) else {
        return base_unavailable_result(
            base_ref,
            "Could not resolve repository working directory.".to_string(),
            false,
            true,
        );
    };
    let (resolved_base, base_sha, note) = match resolve_diff_base(&real_root, base_ref, strict_base)
    {
        ResolvedDiffBase::Ok {
            base_ref,
            base_sha,
            note,
        } => (base_ref, base_sha, note),
        ResolvedDiffBase::Err {
            base_ref: br,
            reason,
            invalid_explicit_base,
            not_git,
        } => {
            return base_unavailable_result(br.as_deref(), reason, invalid_explicit_base, not_git);
        }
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
            false,
            false,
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
            before: String::new(),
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
            false,
            false,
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

    let scoped_entries: Vec<DiffSpotlightEntry> = match filter_paths {
        Some(fset) => entries
            .iter()
            .filter(|e| {
                (!e.new_path.is_empty() && fset.contains(&e.new_path))
                    || (!e.old_path.is_empty() && fset.contains(&e.old_path))
            })
            .cloned()
            .collect(),
        None => entries.clone(),
    };
    let present_new_paths: HashSet<String> = entries
        .iter()
        .filter(|e| !e.new_path.is_empty())
        .map(|e| e.new_path.clone())
        .collect();
    let deleted_paths: Vec<String> = entries
        .iter()
        .filter(|e| {
            e.status == "D"
                || (e.status.starts_with('R')
                    && !e.old_path.is_empty()
                    && !present_new_paths.contains(&e.old_path))
        })
        .map(|e| e.old_path.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let changed_entries: Vec<DiffEntryLite> = entries
        .iter()
        .map(|e| DiffEntryLite::new(&e.status, &e.old_path, &e.new_path))
        .collect();

    let analysis = analyze_diff_entries(&scoped_entries);
    DiffSpotlightResult {
        ok: analysis.ok,
        base_available: true,
        invalid_explicit_base: false,
        not_git: false,
        base_ref: Some(resolved_base),
        base_sha: Some(base_sha),
        base_error: None,
        note,
        touched_files: seen_paths.into_iter().collect(),
        changed_entries,
        deleted_paths,
        errors: analysis.errors,
        advisories: analysis.advisories,
    }
}

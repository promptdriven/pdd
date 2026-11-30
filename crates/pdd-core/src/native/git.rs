// Prompt: prompts/pdd-core/os-shell.prompt.md

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use tempfile::TempDir;

use crate::core::glob::matches_glob;
use crate::core::lint::diff_spotlight::{
    analyze_diff_spotlight_with_hits, match_shadow_bin_path, DiffSpotlightResult, ShadowBinaryHit,
    SHADOW_RUNTIME_BINS,
};
use crate::core::paths::{
    canonical_repo_path_checked, is_test_owned_path, resolve_default_base_ref,
};
use crate::core::prove::MergeBaseInfo;
use crate::core::update::GitChangeEntry;
use crate::native::fs::{read_file_nofollow_text, MAX_LINT_FILE_BYTES};

fn run_git(cwd: &Path, args: &[&str]) -> Option<Output> {
    Command::new("git")
        .args(args)
        .current_dir(cwd)
        .env("LC_ALL", "C")
        .env("LANG", "C")
        .output()
        .ok()
}

pub(super) fn resolve_git_root_and_rel(cwd: &Path) -> Option<(PathBuf, String)> {
    let out = run_git(cwd, &["rev-parse", "--show-toplevel"])?;
    if !out.status.success() {
        return None;
    }
    let raw_root = String::from_utf8(out.stdout).ok()?;
    let trimmed = raw_root.trim();
    if trimmed.is_empty() {
        return None;
    }
    let root_canon = fs::canonicalize(Path::new(trimmed)).ok()?;
    let cwd_canon = fs::canonicalize(cwd).ok()?;
    if !cwd_canon.starts_with(&root_canon) {
        return None;
    }
    let rel = cwd_canon
        .strip_prefix(&root_canon)
        .ok()?
        .to_string_lossy()
        .replace('\\', "/");
    Some((root_canon, rel))
}

fn parse_nul_paths(bytes: &[u8]) -> Vec<String> {
    let mut set = BTreeSet::new();
    for part in bytes.split(|&b| b == 0) {
        if part.is_empty() {
            continue;
        }
        if let Ok(s) = std::str::from_utf8(part) {
            if let Ok(canon) = canonical_repo_path_checked(s) {
                set.insert(canon);
            }
        }
    }
    set.into_iter().collect()
}

pub(super) fn git_ls_files(root: &Path) -> Option<Vec<String>> {
    let out = run_git(
        root,
        &[
            "-c",
            "core.quotepath=false",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
        ],
    )?;
    if !out.status.success() {
        return None;
    }
    Some(parse_nul_paths(&out.stdout))
}

pub(super) fn git_tracked_files(root: &Path) -> Vec<String> {
    let Some(out) = run_git(root, &["-c", "core.quotepath=false", "ls-files", "-z"]) else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    parse_nul_paths(&out.stdout)
}

pub(super) fn git_local_refs(root: &Path) -> Vec<String> {
    let mut refs = Vec::new();
    for candidate in [
        "origin/HEAD",
        "origin/main",
        "origin/master",
        "main",
        "master",
    ] {
        if let Some(out) = run_git(root, &["rev-parse", "--verify", "--quiet", candidate]) {
            if out.status.success() {
                refs.push(candidate.to_string());
            }
        }
    }
    refs
}

pub(super) fn git_rev_parse(root: &Path, rev: &str) -> Option<String> {
    let out = run_git(root, &["rev-parse", "--verify", "--quiet", rev])?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8(out.stdout).ok()?.trim().to_string();
    if s.is_empty() {
        None
    } else {
        Some(s)
    }
}

pub(super) fn git_show_file(root: &Path, rev: &str, rel_path: &str) -> Option<String> {
    let canon = canonical_repo_path_checked(rel_path).ok()?;
    let spec = format!("{rev}:{canon}");
    let out = run_git(root, &["show", &spec])?;
    if !out.status.success() {
        return None;
    }
    String::from_utf8(out.stdout).ok()
}

pub(super) fn parse_porcelain_z(bytes: &[u8]) -> Vec<GitChangeEntry> {
    let tokens: Vec<&[u8]> = bytes.split(|&b| b == 0).collect();
    let mut entries = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let tok = tokens[i];
        if tok.len() < 4 {
            i += 1;
            continue;
        }
        let xy = &tok[0..2];
        let path_bytes = &tok[3..];
        let is_rename_or_copy = matches!(xy[0], b'R' | b'C') || matches!(xy[1], b'R' | b'C');
        let status = if xy == b"??" {
            "A".to_string()
        } else if xy[0] == b'D' || xy[1] == b'D' {
            "D".to_string()
        } else if xy[0] == b'A' || xy[1] == b'A' {
            "A".to_string()
        } else if is_rename_or_copy {
            "R".to_string()
        } else {
            "M".to_string()
        };
        if let Ok(p) = std::str::from_utf8(path_bytes) {
            if let Ok(canon) = canonical_repo_path_checked(p) {
                entries.push(GitChangeEntry {
                    path: canon,
                    status,
                });
            }
        }
        if is_rename_or_copy {
            // Skip second NUL token (old path)
            i += 2;
        } else {
            i += 1;
        }
    }
    entries
}

pub(super) fn parse_name_status_z(bytes: &[u8]) -> (Vec<GitChangeEntry>, Vec<String>, Vec<String>) {
    let tokens: Vec<&[u8]> = bytes.split(|&b| b == 0).collect();
    let mut entries = Vec::new();
    let mut deleted = Vec::new();
    let mut old_paths = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let st_bytes = tokens[i];
        if st_bytes.is_empty() {
            i += 1;
            continue;
        }
        let Ok(st) = std::str::from_utf8(st_bytes) else {
            i += 1;
            continue;
        };
        let code = st.chars().next().unwrap_or('M');
        if matches!(code, 'R' | 'C') {
            if i + 2 < tokens.len() {
                if let Ok(old_p) = std::str::from_utf8(tokens[i + 1]) {
                    if let Ok(c) = canonical_repo_path_checked(old_p) {
                        old_paths.push(c);
                    }
                }
                if let Ok(new_p) = std::str::from_utf8(tokens[i + 2]) {
                    if let Ok(c) = canonical_repo_path_checked(new_p) {
                        entries.push(GitChangeEntry {
                            path: c,
                            status: code.to_string(),
                        });
                    }
                }
            }
            i += 3;
        } else {
            if i + 1 < tokens.len() {
                if let Ok(p) = std::str::from_utf8(tokens[i + 1]) {
                    if let Ok(c) = canonical_repo_path_checked(p) {
                        if code == 'D' {
                            deleted.push(c.clone());
                        }
                        entries.push(GitChangeEntry {
                            path: c,
                            status: code.to_string(),
                        });
                    }
                }
            }
            i += 2;
        }
    }
    (entries, deleted, old_paths)
}

pub(super) fn git_changed_files(root: &Path) -> Vec<String> {
    let mut set = BTreeSet::new();

    // 1. Working tree status
    if let Some(out) = run_git(
        root,
        &[
            "-c",
            "core.quotepath=false",
            "status",
            "--porcelain",
            "-z",
            "--untracked-files=all",
        ],
    ) {
        if out.status.success() {
            for e in parse_porcelain_z(&out.stdout) {
                set.insert(e.path);
            }
        }
    }

    // 2. HEAD diff (gracefully skipped when HEAD is unborn)
    let head_sha = git_rev_parse(root, "HEAD");
    if head_sha.is_some() {
        if let Some(out) = run_git(
            root,
            &[
                "-c",
                "core.quotepath=false",
                "diff",
                "--name-only",
                "-z",
                "HEAD",
            ],
        ) {
            if out.status.success() {
                for p in parse_nul_paths(&out.stdout) {
                    set.insert(p);
                }
            }
        }
    }

    // 3. Automatic branch-diff widening on ahead branch
    if let Some(ref h_sha) = head_sha {
        let refs = git_local_refs(root);
        if let Some(base_ref) = resolve_default_base_ref(&refs) {
            if let Some(mb_out) = run_git(root, &["merge-base", &base_ref, "HEAD"]) {
                if mb_out.status.success() {
                    if let Ok(mb_str) = String::from_utf8(mb_out.stdout) {
                        let mb_sha = mb_str.trim();
                        if !mb_sha.is_empty() && mb_sha != h_sha {
                            let spec = format!("{mb_sha}...HEAD");
                            if let Some(d_out) = run_git(
                                root,
                                &[
                                    "-c",
                                    "core.quotepath=false",
                                    "diff",
                                    "--name-only",
                                    "-z",
                                    &spec,
                                ],
                            ) {
                                if d_out.status.success() {
                                    for p in parse_nul_paths(&d_out.stdout) {
                                        set.insert(p);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    set.into_iter().collect()
}

pub(super) fn git_update_entries_for_scope(
    root: &Path,
    kind: &str,
    range: Option<&str>,
) -> Result<crate::core::update::GitScopeEntries, String> {
    let mut map: BTreeMap<String, String> = BTreeMap::new();

    let add_wt = |map: &mut BTreeMap<String, String>| {
        if let Some(out) = run_git(
            root,
            &[
                "-c",
                "core.quotepath=false",
                "status",
                "--porcelain=v1",
                "-z",
                "-uall",
            ],
        ) {
            if out.status.success() {
                for e in parse_porcelain_z(&out.stdout) {
                    map.insert(e.path, e.status);
                }
            }
        }
        if git_rev_parse(root, "HEAD").is_some() {
            if let Some(out) = run_git(
                root,
                &[
                    "--literal-pathspecs",
                    "-c",
                    "core.quotepath=false",
                    "diff",
                    "--name-status",
                    "-z",
                    "-M",
                    "HEAD",
                ],
            ) {
                if out.status.success() {
                    let (ents, _, _) = parse_name_status_z(&out.stdout);
                    for e in ents {
                        map.entry(e.path).or_insert(e.status);
                    }
                }
            }
        }
    };

    match kind {
        "from" => {
            let r = range.ok_or_else(|| "Missing --from range".to_string())?;
            let out = run_git(
                root,
                &[
                    "--literal-pathspecs",
                    "-c",
                    "core.quotepath=false",
                    "diff",
                    "--name-status",
                    "-z",
                    "-M",
                    r,
                ],
            )
            .ok_or_else(|| format!("git diff failed for range \"{r}\""))?;
            if !out.status.success() {
                return Err(format!("Invalid git range \"{r}\""));
            }
            let (ents, _, _) = parse_name_status_z(&out.stdout);
            for e in ents {
                map.insert(e.path, e.status);
            }
            let res: Vec<GitChangeEntry> = map
                .into_iter()
                .map(|(path, status)| GitChangeEntry { path, status })
                .collect();
            Ok((res, Some(r.to_string()), None))
        }
        "branch" => {
            let refs = git_local_refs(root);
            let mut eff_range = None;
            if let (Some(base_ref), Some(_)) =
                (resolve_default_base_ref(&refs), git_rev_parse(root, "HEAD"))
            {
                if let Some(mb_out) = run_git(root, &["merge-base", &base_ref, "HEAD"]) {
                    if mb_out.status.success() {
                        if let Ok(mb) = String::from_utf8(mb_out.stdout) {
                            let mb_sha = mb.trim();
                            if !mb_sha.is_empty() {
                                let spec = format!("{mb_sha}..HEAD");
                                if let Some(d_out) = run_git(
                                    root,
                                    &[
                                        "--literal-pathspecs",
                                        "-c",
                                        "core.quotepath=false",
                                        "diff",
                                        "--name-status",
                                        "-z",
                                        "-M",
                                        &spec,
                                    ],
                                ) {
                                    if d_out.status.success() {
                                        let (ents, _, _) = parse_name_status_z(&d_out.stdout);
                                        for e in ents {
                                            map.insert(e.path, e.status);
                                        }
                                    }
                                }
                                eff_range = Some(spec);
                            }
                        }
                    }
                }
            }
            add_wt(&mut map);
            let res: Vec<GitChangeEntry> = map
                .into_iter()
                .map(|(path, status)| GitChangeEntry { path, status })
                .collect();
            Ok((res, eff_range, None))
        }
        "all" => {
            for tracked in git_tracked_files(root) {
                map.insert(tracked, "T".to_string());
            }
            add_wt(&mut map);
            let res: Vec<GitChangeEntry> = map
                .into_iter()
                .map(|(path, status)| GitChangeEntry { path, status })
                .collect();
            Ok((res, None, None))
        }
        _ => {
            // Default working-tree with automatic branch widening on clean ahead branch
            add_wt(&mut map);
            let non_pdd = map.keys().filter(|k| !k.starts_with(".pdd/")).count();
            if non_pdd == 0 {
                if let Some(h_sha) = git_rev_parse(root, "HEAD") {
                    let refs = git_local_refs(root);
                    if let Some(base_ref) = resolve_default_base_ref(&refs) {
                        if let Some(mb_out) = run_git(root, &["merge-base", &base_ref, "HEAD"]) {
                            if mb_out.status.success() {
                                if let Ok(mb) = String::from_utf8(mb_out.stdout) {
                                    let mb_sha = mb.trim();
                                    if !mb_sha.is_empty() && mb_sha != h_sha {
                                        let spec = format!("{mb_sha}..HEAD");
                                        if let Some(d_out) = run_git(
                                            root,
                                            &[
                                                "--literal-pathspecs",
                                                "-c",
                                                "core.quotepath=false",
                                                "diff",
                                                "--name-status",
                                                "-z",
                                                "-M",
                                                &spec,
                                            ],
                                        ) {
                                            if d_out.status.success() {
                                                let (ents, _, _) =
                                                    parse_name_status_z(&d_out.stdout);
                                                for e in ents {
                                                    map.insert(e.path, e.status);
                                                }
                                            }
                                        }
                                        let res: Vec<GitChangeEntry> = map
                                            .into_iter()
                                            .map(|(path, status)| GitChangeEntry { path, status })
                                            .collect();
                                        return Ok((
                                            res,
                                            Some(spec),
                                            Some("working-tree".to_string()),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let res: Vec<GitChangeEntry> = map
                .into_iter()
                .map(|(path, status)| GitChangeEntry { path, status })
                .collect();
            Ok((res, None, None))
        }
    }
}

pub(super) fn git_diff_for_file(root: &Path, rel_path: &str, range: Option<&str>) -> String {
    let args: Vec<&str> = if let Some(r) = range {
        vec![
            "--literal-pathspecs",
            "diff",
            "--no-ext-diff",
            r,
            "--",
            rel_path,
        ]
    } else if git_rev_parse(root, "HEAD").is_some() {
        vec![
            "--literal-pathspecs",
            "diff",
            "--no-ext-diff",
            "HEAD",
            "--",
            rel_path,
        ]
    } else {
        vec![
            "--literal-pathspecs",
            "diff",
            "--no-ext-diff",
            "--",
            rel_path,
        ]
    };

    if let Some(out) = run_git(root, &args) {
        if out.status.success() && !out.stdout.is_empty() {
            return String::from_utf8_lossy(&out.stdout).to_string();
        }
    }
    // Untracked file: synthesize full additions diff
    if let Some(content) = read_file_nofollow_text(root, rel_path, MAX_LINT_FILE_BYTES) {
        let mut synth = format!("--- /dev/null\n+++ b/{rel_path}\n");
        for line in content.lines() {
            synth.push('+');
            synth.push_str(line);
            synth.push('\n');
        }
        return synth;
    }
    String::new()
}

pub(super) fn git_resolve_merge_base(
    root: &Path,
    explicit_base: Option<&str>,
) -> Option<MergeBaseInfo> {
    let head_sha = git_rev_parse(root, "HEAD")?;
    let (base_ref, base_sha) = if let Some(b) = explicit_base {
        let mb_out = run_git(root, &["merge-base", b, "HEAD"])?;
        if !mb_out.status.success() {
            return None;
        }
        let sha = String::from_utf8(mb_out.stdout).ok()?.trim().to_string();
        if sha.is_empty() {
            return None;
        }
        (b.to_string(), sha)
    } else {
        let refs = git_local_refs(root);
        if let Some(def_ref) = resolve_default_base_ref(&refs) {
            let mb_sha = run_git(root, &["merge-base", &def_ref, "HEAD"])
                .filter(|o| o.status.success())
                .and_then(|o| String::from_utf8(o.stdout).ok())
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty());
            if let Some(sha) = mb_sha {
                if sha != head_sha {
                    (def_ref, sha)
                } else if let Some(parent) = git_rev_parse(root, "HEAD~1") {
                    ("HEAD~1".to_string(), parent)
                } else {
                    (def_ref, sha)
                }
            } else {
                let parent = git_rev_parse(root, "HEAD~1")?;
                ("HEAD~1".to_string(), parent)
            }
        } else {
            let parent = git_rev_parse(root, "HEAD~1")?;
            ("HEAD~1".to_string(), parent)
        }
    };

    let mut touched = BTreeSet::new();
    let spec = format!("{base_sha}..HEAD");
    if let Some(out) = run_git(
        root,
        &[
            "-c",
            "core.quotepath=false",
            "diff",
            "--name-only",
            "-z",
            &spec,
        ],
    ) {
        if out.status.success() {
            for p in parse_nul_paths(&out.stdout) {
                touched.insert(p);
            }
        }
    }
    // Include working-tree changes
    if let Some(out) = run_git(
        root,
        &[
            "-c",
            "core.quotepath=false",
            "status",
            "--porcelain",
            "-z",
            "--untracked-files=all",
        ],
    ) {
        if out.status.success() {
            for e in parse_porcelain_z(&out.stdout) {
                touched.insert(e.path);
            }
        }
    }
    if let Some(out) = run_git(
        root,
        &[
            "-c",
            "core.quotepath=false",
            "diff",
            "--name-only",
            "-z",
            "HEAD",
        ],
    ) {
        if out.status.success() {
            for p in parse_nul_paths(&out.stdout) {
                touched.insert(p);
            }
        }
    }

    Some(MergeBaseInfo {
        base_ref,
        base_sha,
        head_sha,
        touched_files: touched.into_iter().collect(),
    })
}

type DiffLineMap = BTreeMap<String, Vec<(usize, String)>>;

fn parse_unified_diff_lines(diff_text: &str) -> (DiffLineMap, DiffLineMap) {
    let mut added: BTreeMap<String, Vec<(usize, String)>> = BTreeMap::new();
    let mut removed: BTreeMap<String, Vec<(usize, String)>> = BTreeMap::new();
    let mut current_file: Option<String> = None;
    let mut new_line = 0usize;
    let mut old_line = 0usize;

    for raw in diff_text.lines() {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        if let Some(rest) = line.strip_prefix("+++ b/") {
            current_file = canonical_repo_path_checked(rest).ok();
            continue;
        }
        if line.starts_with("+++ /dev/null") {
            current_file = None;
            continue;
        }
        if line.starts_with("--- ") {
            continue;
        }
        if line.starts_with("@@ ") {
            // Parse @@ -old_start,... +new_start,... @@
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() >= 3 {
                if let Some(o) = parts[1].strip_prefix('-') {
                    old_line = o
                        .split(',')
                        .next()
                        .and_then(|n| n.parse().ok())
                        .unwrap_or(1);
                }
                if let Some(n) = parts[2].strip_prefix('+') {
                    new_line = n
                        .split(',')
                        .next()
                        .and_then(|n| n.parse().ok())
                        .unwrap_or(1);
                }
            }
            continue;
        }
        let Some(ref file) = current_file else {
            continue;
        };
        if let Some(body) = line.strip_prefix('+') {
            added
                .entry(file.clone())
                .or_default()
                .push((new_line.max(1), body.to_string()));
            new_line += 1;
        } else if let Some(body) = line.strip_prefix('-') {
            removed
                .entry(file.clone())
                .or_default()
                .push((old_line.max(1), body.to_string()));
            old_line += 1;
        } else if line.starts_with(' ') {
            old_line += 1;
            new_line += 1;
        }
    }

    (added, removed)
}

pub(super) fn git_diff_spotlight(
    root: &Path,
    explicit_base: Option<&str>,
) -> Option<DiffSpotlightResult> {
    let mb = git_resolve_merge_base(root, explicit_base)?;
    let mut touched_set = BTreeSet::new();
    let mut deleted_set = BTreeSet::new();
    let mut old_paths_set = BTreeSet::new();
    let mut changed_entries = Vec::new();
    let mut seen_new_paths = BTreeSet::new();

    if let Some(out) = run_git(
        root,
        &[
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--name-status",
            "-z",
            "--find-renames",
            &mb.base_sha,
            "--",
        ],
    ) {
        if out.status.success() {
            let fields: Vec<String> = out
                .stdout
                .split(|&b| b == 0)
                .filter(|s| !s.is_empty())
                .map(|s| String::from_utf8_lossy(s).to_string())
                .collect();
            let mut idx = 0usize;
            while idx < fields.len() {
                let st = fields[idx].clone();
                idx += 1;
                if idx >= fields.len() {
                    break;
                }
                let first = fields[idx].clone();
                idx += 1;
                let second = if st.starts_with('R') || st.starts_with('C') {
                    if idx < fields.len() {
                        let s = fields[idx].clone();
                        idx += 1;
                        s
                    } else {
                        first.clone()
                    }
                } else {
                    first.clone()
                };
                let old_path = if st == "A" {
                    String::new()
                } else {
                    first.clone()
                };
                let new_path = if st == "D" {
                    String::new()
                } else {
                    second.clone()
                };
                if !new_path.is_empty() {
                    touched_set.insert(new_path.clone());
                    seen_new_paths.insert(new_path.clone());
                }
                if !old_path.is_empty() {
                    touched_set.insert(old_path.clone());
                    if st == "D" || (st.starts_with('R') && old_path != new_path) {
                        deleted_set.insert(old_path.clone());
                        old_paths_set.insert(old_path.clone());
                    }
                }
                changed_entries.push(crate::core::lint::diff_spotlight::DiffChangedEntry {
                    status: st,
                    old_path,
                    new_path,
                });
            }
        }
    }

    // Untracked non-ignored files
    let mut untracked = Vec::new();
    if let Some(out) = run_git(
        root,
        &[
            "-c",
            "core.quotepath=false",
            "ls-files",
            "-z",
            "--others",
            "--exclude-standard",
        ],
    ) {
        if out.status.success() {
            for p in parse_nul_paths(&out.stdout) {
                if !seen_new_paths.insert(p.clone()) {
                    continue;
                }
                touched_set.insert(p.clone());
                untracked.push(p.clone());
                changed_entries.push(crate::core::lint::diff_spotlight::DiffChangedEntry {
                    status: "A".to_string(),
                    old_path: String::new(),
                    new_path: p,
                });
            }
        }
    }

    let diff_text = run_git(
        root,
        &[
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "diff",
            "--no-ext-diff",
            "-U0",
            &mb.base_sha,
        ],
    )
    .filter(|o| o.status.success())
    .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
    .unwrap_or_default();

    let (mut added_by_file, removed_by_file) = parse_unified_diff_lines(&diff_text);

    let mut file_contents = BTreeMap::new();
    for p in &touched_set {
        if deleted_set.contains(p) {
            continue;
        }
        if let Some(text) = read_file_nofollow_text(root, p, MAX_LINT_FILE_BYTES) {
            if untracked.contains(p) {
                let lines: Vec<(usize, String)> = text
                    .lines()
                    .enumerate()
                    .map(|(i, l)| (i + 1, l.to_string()))
                    .collect();
                added_by_file.insert(p.clone(), lines);
            }
            file_contents.insert(p.clone(), text);
        }
    }

    let touched_vec: Vec<String> = touched_set.into_iter().collect();
    let shadow_hits = detect_shadow_binaries(root, Some(&mb.base_sha), &touched_vec);

    let mut res = analyze_diff_spotlight_with_hits(
        Some(mb.base_ref),
        touched_vec,
        deleted_set.into_iter().collect(),
        old_paths_set.into_iter().collect(),
        &file_contents,
        &added_by_file,
        &removed_by_file,
        &shadow_hits,
    );
    res.base_sha = Some(mb.base_sha);
    res.changed_entries = changed_entries;
    Some(res)
}

pub(super) fn detect_shadow_binaries(
    root: &Path,
    base_sha: Option<&str>,
    touched_files: &[String],
) -> Vec<ShadowBinaryHit> {
    let mut hits = Vec::new();
    let mut seen = BTreeSet::new();
    let mut add_hit = |rel: String, source: &str| {
        if rel.is_empty() || seen.contains(&rel) || match_shadow_bin_path(&rel).is_none() {
            return;
        }
        seen.insert(rel.clone());
        hits.push(ShadowBinaryHit {
            path: rel,
            source: source.to_string(),
        });
    };

    if let Some(sha) = base_sha {
        if let Some(out) = run_git(
            root,
            &[
                "ls-files",
                "-z",
                "--",
                ":(glob)**/.venv/bin/**",
                ":(glob)**/venv/bin/**",
            ],
        ) {
            if out.status.success() {
                for tok in out.stdout.split(|&b| b == 0) {
                    if let Ok(rel) = std::str::from_utf8(tok) {
                        if !rel.is_empty() {
                            add_hit(rel.to_string(), "tracked");
                        }
                    }
                }
            }
        }
        if let Some(out) = run_git(
            root,
            &[
                "diff",
                "--diff-filter=d",
                "--name-only",
                "-z",
                sha,
                "--",
                ":(glob)**/node_modules/.bin/**",
                ":(glob)**/.venv/bin/**",
                ":(glob)**/venv/bin/**",
            ],
        ) {
            if out.status.success() {
                for tok in out.stdout.split(|&b| b == 0) {
                    if let Ok(rel) = std::str::from_utf8(tok) {
                        if !rel.is_empty() {
                            add_hit(rel.to_string(), "tracked");
                        }
                    }
                }
            }
        }
        if let Some(out) = run_git(
            root,
            &[
                "ls-files",
                "--others",
                "--exclude-standard",
                "-z",
                "--",
                ":(glob)**/node_modules/.bin/**",
                ":(glob)**/.venv/bin/**",
                ":(glob)**/venv/bin/**",
            ],
        ) {
            if out.status.success() {
                for tok in out.stdout.split(|&b| b == 0) {
                    if let Ok(rel) = std::str::from_utf8(tok) {
                        if !rel.is_empty() {
                            add_hit(rel.to_string(), "untracked");
                        }
                    }
                }
            }
        }
    }

    for bin in SHADOW_RUNTIME_BINS {
        let full = root.join("node_modules").join(".bin").join(bin);
        if let Ok(meta) = fs::symlink_metadata(&full) {
            if meta.is_file() || meta.file_type().is_symlink() {
                add_hit(format!("node_modules/.bin/{bin}"), "on-disk");
            }
        }
    }

    for rel in touched_files {
        add_hit(rel.clone(), "diff");
    }

    hits
}

/// RAII guard for disposable temporary git worktrees.
/// Unconditionally runs `git worktree remove --force` on both worktrees and cleans up the temp dir.
pub(super) struct WorktreePair {
    repo_root: PathBuf,
    _temp_dir: TempDir,
    pub base_dir: PathBuf,
    pub head_dir: PathBuf,
}

impl WorktreePair {
    pub fn create(repo_root: &Path, base_sha: &str, head_sha: &str) -> Result<Self, String> {
        let temp_dir = TempDir::new().map_err(|e| format!("failed to create temp dir: {e}"))?;
        let base_dir = temp_dir.path().join("base");
        let head_dir = temp_dir.path().join("head");

        let add_wt = |dir: &Path, sha: &str| -> Result<(), String> {
            let dir_str = dir
                .to_str()
                .ok_or_else(|| "invalid temp path".to_string())?;
            let out = run_git(repo_root, &["worktree", "add", "--detach", dir_str, sha])
                .ok_or_else(|| format!("failed to invoke git worktree add for {sha}"))?;
            if !out.status.success() {
                return Err(format!(
                    "git worktree add failed for {sha}: {}",
                    String::from_utf8_lossy(&out.stderr).trim()
                ));
            }
            Ok(())
        };

        add_wt(&base_dir, base_sha)?;
        if let Err(e) = add_wt(&head_dir, head_sha) {
            let _ = run_git(
                repo_root,
                &[
                    "worktree",
                    "remove",
                    "--force",
                    base_dir.to_str().unwrap_or(""),
                ],
            );
            return Err(e);
        }

        Ok(Self {
            repo_root: repo_root.to_path_buf(),
            _temp_dir: temp_dir,
            base_dir,
            head_dir,
        })
    }
}

impl Drop for WorktreePair {
    fn drop(&mut self) {
        for dir in [&self.base_dir, &self.head_dir] {
            if let Some(s) = dir.to_str() {
                let _ = run_git(&self.repo_root, &["worktree", "remove", "--force", s]);
            }
        }
        let _ = run_git(&self.repo_root, &["worktree", "prune"]);
    }
}

fn mirror_file_nofollow(src_root: &Path, dst_root: &Path, rel: &str) -> Result<(), String> {
    let canon_rel =
        canonical_repo_path_checked(rel).map_err(|_| format!("unsafe overlay path \"{rel}\""))?;
    let src_path = src_root.join(&canon_rel);
    let dst_path = dst_root.join(&canon_rel);

    // Verify destination ancestors inside dst_root are never symlinks
    let segs: Vec<&str> = canon_rel.split('/').collect();
    let mut dst_cur = dst_root.to_path_buf();
    for (idx, seg) in segs.iter().enumerate() {
        dst_cur.push(seg);
        if let Ok(dmeta) = fs::symlink_metadata(&dst_cur) {
            if dmeta.file_type().is_symlink() {
                if idx + 1 == segs.len() {
                    // Replace destination symlink safely by unlinking before writing
                    fs::remove_file(&dst_cur).map_err(|e| {
                        format!("could not remove destination symlink \"{canon_rel}\": {e}")
                    })?;
                } else {
                    return Err(format!(
                        "refusing symlink ancestor in destination worktree for \"{canon_rel}\""
                    ));
                }
            }
        }
    }

    // Reject symlinks anywhere along src path
    let mut cur = src_root.to_path_buf();
    for seg in &segs {
        cur.push(seg);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!("refusing symlink overlay path \"{canon_rel}\""));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                // Mirror deletion
                if fs::symlink_metadata(&dst_path).is_ok() {
                    let _ = fs::remove_file(&dst_path);
                }
                return Ok(());
            }
            Err(e) => {
                return Err(format!(
                    "could not inspect overlay path \"{canon_rel}\": {e}"
                ))
            }
        }
    }

    let meta = fs::symlink_metadata(&src_path)
        .map_err(|e| format!("could not stat overlay path \"{canon_rel}\": {e}"))?;
    if !meta.is_file() {
        return Err(format!(
            "overlay path \"{canon_rel}\" is not a regular file"
        ));
    }

    let mut open_opts = fs::OpenOptions::new();
    open_opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        open_opts.custom_flags(libc::O_NOFOLLOW);
    }
    let mut src_file = open_opts
        .open(&src_path)
        .map_err(|e| format!("could not open overlay \"{canon_rel}\": {e}"))?;
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut src_file, &mut bytes)
        .map_err(|e| format!("could not read overlay \"{canon_rel}\": {e}"))?;

    if let Some(parent) = dst_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("could not create parent dir for \"{canon_rel}\": {e}"))?;
    }
    fs::write(&dst_path, &bytes)
        .map_err(|e| format!("could not write overlay \"{canon_rel}\": {e}"))?;

    #[cfg(unix)]
    {
        let mode = meta.permissions().mode();
        let _ = fs::set_permissions(&dst_path, fs::Permissions::from_mode(mode));
    }

    Ok(())
}

pub(super) fn apply_bug_contrast_overlays(
    repo_root: &Path,
    wt: &WorktreePair,
    mb: &MergeBaseInfo,
    overlay_globs: &[String],
) -> Result<Vec<String>, String> {
    // 1. Collect all uncommitted working-tree changes to mirror onto `head`
    let mut wt_changes = BTreeSet::new();
    if let Some(out) = run_git(
        repo_root,
        &[
            "-c",
            "core.quotepath=false",
            "status",
            "--porcelain",
            "-z",
            "--untracked-files=all",
        ],
    ) {
        if out.status.success() {
            for e in parse_porcelain_z(&out.stdout) {
                wt_changes.insert(e.path);
            }
        }
    }
    for rel in &wt_changes {
        mirror_file_nofollow(repo_root, &wt.head_dir, rel)?;
    }

    // 2. Collect overlay paths for `base`: changed test files + --overlay GLOB matches
    let mut overlay_paths = BTreeSet::new();
    for f in &mb.touched_files {
        if is_test_owned_path(f) {
            overlay_paths.insert(f.clone());
        }
    }
    for f in &wt_changes {
        if is_test_owned_path(f) {
            overlay_paths.insert(f.clone());
        }
    }
    if !overlay_globs.is_empty() {
        let mut candidates = BTreeSet::new();
        for f in git_ls_files(repo_root).unwrap_or_default() {
            candidates.insert(f);
        }
        for f in &mb.touched_files {
            candidates.insert(f.clone());
        }
        for f in &wt_changes {
            candidates.insert(f.clone());
        }
        for cand in candidates {
            if overlay_globs.iter().any(|g| {
                let m = matches_glob(g, &cand);
                m.ok && m.matched
            }) {
                overlay_paths.insert(cand);
            }
        }
    }

    let overlay_vec: Vec<String> = overlay_paths.into_iter().collect();
    for rel in &overlay_vec {
        mirror_file_nofollow(repo_root, &wt.base_dir, rel)?;
    }

    Ok(overlay_vec)
}

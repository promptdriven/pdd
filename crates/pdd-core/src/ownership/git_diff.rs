// Prompt: prompts/cli/changed-map.prompt.md

use super::is_blocked_secret_path;
use pdd_infra::git::{git_exec, merge_base, resolve_default_base_ref, split_null_tokens};
use pdd_infra::path::sanitize_one_line;
use regex::Regex;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const SAFE_GIT_DIFF_PREFIX: &[&str] = &[
    "--literal-pathspecs",
    "-c",
    "core.quotepath=false",
    "-c",
    "diff.noprefix=false",
    "-c",
    "diff.mnemonicPrefix=false",
];

fn git_tracked_files(root: &Path) -> Result<Vec<String>, String> {
    let out = git_exec(
        root,
        &[
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "ls-files",
            "-z",
        ],
    );
    if !out.ok() {
        return Err("pdd could not list tracked Git files.".to_string());
    }
    let mut items = split_null_tokens(&out.stdout_utf8());
    items.sort();
    Ok(items)
}

fn has_git_head(root: &Path) -> bool {
    git_exec(root, &["rev-parse", "--verify", "HEAD"]).ok()
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ChangedSymbol {
    kind: String,
    symbol: String,
}

impl ChangedSymbol {
    pub fn new(kind: impl Into<String>, symbol: impl Into<String>) -> Self {
        Self {
            kind: kind.into(),
            symbol: symbol.into(),
        }
    }

    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn symbol(&self) -> &str {
        &self.symbol
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DiffStats {
    added: usize,
    removed: usize,
}

impl DiffStats {
    pub fn new(added: usize, removed: usize) -> Self {
        Self { added, removed }
    }

    pub fn added(&self) -> usize {
        self.added
    }

    pub fn removed(&self) -> usize {
        self.removed
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffSummary {
    added: usize,
    removed: usize,
    changed_symbols: Vec<ChangedSymbol>,
}

impl DiffSummary {
    pub fn empty() -> Self {
        Self {
            added: 0,
            removed: 0,
            changed_symbols: Vec::new(),
        }
    }

    pub fn added(&self) -> usize {
        self.added
    }

    pub fn removed(&self) -> usize {
        self.removed
    }

    pub fn changed_symbols(&self) -> &[ChangedSymbol] {
        &self.changed_symbols
    }

    pub fn into_changed_symbols(self) -> Vec<ChangedSymbol> {
        self.changed_symbols
    }
}

#[derive(Debug, Clone)]
pub(crate) struct GitEntry {
    path: String,
    status: char,
    renamed_from: Option<String>,
    deleted: bool,
    untracked: bool,
    tracked_only: bool,
}

impl GitEntry {
    pub(crate) fn new(
        path: String,
        status: char,
        renamed_from: Option<String>,
        deleted: bool,
        untracked: bool,
        tracked_only: bool,
    ) -> Self {
        Self {
            path,
            status,
            renamed_from,
            deleted,
            untracked,
            tracked_only,
        }
    }

    pub(crate) fn path(&self) -> &str {
        &self.path
    }

    pub(crate) fn status(&self) -> char {
        self.status
    }

    pub(crate) fn renamed_from(&self) -> Option<&str> {
        self.renamed_from.as_deref()
    }

    pub(crate) fn deleted(&self) -> bool {
        self.deleted
    }

    pub(crate) fn untracked(&self) -> bool {
        self.untracked
    }

    pub(crate) fn tracked_only(&self) -> bool {
        self.tracked_only
    }

    pub(crate) fn set_deleted(&mut self, deleted: bool) {
        self.deleted = deleted;
    }
}

pub(crate) fn is_pdd_internal_path(path: &str) -> bool {
    path == ".pdd" || path.starts_with(".pdd/")
}

pub(crate) fn parse_from_range(raw: &str) -> Result<String, (i32, String)> {
    if raw.is_empty()
        || raw.len() > 256
        || raw.starts_with('-')
        || raw.contains("...")
        || raw
            .bytes()
            .any(|b| b <= 0x20 || b == 0x7f || b.is_ascii_whitespace())
    {
        return Err((
            2,
            format!(
                "Invalid --from range: {}. Use <base>..<head> or <base>.",
                sanitize_one_line(raw, 200)
            ),
        ));
    }
    let parts: Vec<&str> = raw.split("..").collect();
    if parts.len() == 1 {
        return Ok(format!("{}..HEAD", parts[0]));
    }
    if parts.len() == 2
        && !parts[0].is_empty()
        && !parts[1].is_empty()
        && !parts[0].starts_with('-')
        && !parts[1].starts_with('-')
    {
        return Ok(format!("{}..{}", parts[0], parts[1]));
    }
    Err((
        2,
        format!(
            "Invalid --from range: {}. Use <base>..<head> or <base>.",
            sanitize_one_line(raw, 200)
        ),
    ))
}

fn parse_name_status_z(output: &str) -> Vec<GitEntry> {
    let tokens = split_null_tokens(output);
    let mut entries = Vec::new();
    let mut i = 0usize;
    while i < tokens.len() {
        let code = &tokens[i];
        i += 1;
        if code.is_empty() {
            continue;
        }
        let letter = code.chars().next().unwrap_or('M');
        if letter == 'R' || letter == 'C' {
            let old_path = tokens.get(i).cloned();
            let new_path = tokens.get(i + 1).cloned();
            i += 2;
            if let Some(np) = new_path {
                if !np.is_empty() {
                    entries.push(GitEntry::new(
                        np,
                        letter,
                        if letter == 'R' { old_path } else { None },
                        false,
                        false,
                        false,
                    ));
                }
            }
        } else {
            let path = tokens.get(i).cloned();
            i += 1;
            if let Some(p) = path {
                if !p.is_empty() {
                    entries.push(GitEntry::new(p, letter, None, letter == 'D', false, false));
                }
            }
        }
    }
    entries
}

fn parse_porcelain_z(output: &str) -> Vec<GitEntry> {
    let tokens = split_null_tokens(output);
    let mut entries = Vec::new();
    let mut i = 0usize;
    while i < tokens.len() {
        let rec = &tokens[i];
        i += 1;
        if rec.len() < 4 {
            continue;
        }
        let x = rec.as_bytes()[0] as char;
        let y = rec.as_bytes()[1] as char;
        let path = rec[3..].to_string();
        let renamed_from = if matches!(x, 'R' | 'C') || matches!(y, 'R' | 'C') {
            let next_tok = tokens.get(i).cloned();
            i += 1;
            if x == 'R' || y == 'R' {
                next_tok
            } else {
                None
            }
        } else {
            None
        };
        let untracked = x == '?' && y == '?';
        let deleted = !untracked && (x == 'D' || y == 'D') && x != 'A' && y != 'A';
        let added = untracked || (!deleted && (matches!(x, 'A' | 'C') || matches!(y, 'A' | 'C')));
        let status = if added {
            'A'
        } else if deleted {
            'D'
        } else if renamed_from.is_some() {
            'R'
        } else {
            'M'
        };
        entries.push(GitEntry::new(
            path,
            status,
            renamed_from,
            deleted,
            untracked,
            false,
        ));
    }
    entries
}

pub(crate) fn git_range_entries(root: &Path, range: &str) -> Result<Vec<GitEntry>, (i32, String)> {
    let mut args = SAFE_GIT_DIFF_PREFIX.to_vec();
    args.extend([
        "diff",
        "--name-status",
        "-z",
        "-M",
        "--no-ext-diff",
        range,
        "--",
    ]);
    let out = git_exec(root, &args);
    if !out.ok() {
        return Err((
            2,
            format!(
                "Git diff range unavailable: {}.",
                sanitize_one_line(range, 200)
            ),
        ));
    }
    Ok(parse_name_status_z(&out.stdout_utf8()))
}

pub(crate) fn git_working_entries(root: &Path) -> Result<Vec<GitEntry>, (i32, String)> {
    let mut by_path: BTreeMap<String, GitEntry> = BTreeMap::new();
    let add = |map: &mut BTreeMap<String, GitEntry>, e: GitEntry| {
        if let Some(prev) = map.get_mut(&e.path) {
            prev.status = if prev.deleted && !e.deleted {
                e.status
            } else if prev.status == 'A' || e.status == 'A' {
                'A'
            } else {
                prev.status
            };
            if prev.renamed_from.is_none() {
                prev.renamed_from = e.renamed_from;
            }
            prev.deleted = prev.deleted && e.deleted;
            prev.untracked = prev.untracked || e.untracked;
        } else {
            map.insert(e.path.clone(), e);
        }
    };
    if has_git_head(root) {
        let mut args = SAFE_GIT_DIFF_PREFIX.to_vec();
        args.extend([
            "diff",
            "--name-status",
            "-z",
            "-M",
            "--no-ext-diff",
            "HEAD",
            "--",
        ]);
        let diff_out = git_exec(root, &args);
        if diff_out.ok() {
            for e in parse_name_status_z(&diff_out.stdout_utf8()) {
                add(&mut by_path, e);
            }
        }
    }
    let st_out = git_exec(
        root,
        &[
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "status",
            "--porcelain=v1",
            "-z",
            "-uall",
        ],
    );
    if !st_out.ok() {
        return Err((
            2,
            format!(
                "Git status failed: {}.",
                sanitize_one_line(&st_out.stderr_utf8(), 200)
            ),
        ));
    }
    for e in parse_porcelain_z(&st_out.stdout_utf8()) {
        add(&mut by_path, e);
    }
    Ok(by_path.into_values().collect())
}

pub(crate) fn resolve_branch_base(root: &Path) -> (Option<String>, Option<String>) {
    if !has_git_head(root) {
        return (None, None);
    }
    let head_out = git_exec(root, &["rev-parse", "--verify", "HEAD"]);
    let head_sha = if head_out.ok() {
        let s = head_out.stdout_utf8().trim().to_string();
        if s.is_empty() {
            None
        } else {
            Some(s)
        }
    } else {
        None
    };
    let Some(h) = head_sha else {
        return (None, None);
    };
    let Some(base_ref) = resolve_default_base_ref(root) else {
        return (None, Some(h));
    };
    let mb = merge_base(root, "HEAD", &base_ref);
    (mb, Some(h))
}

pub(crate) fn git_branch_entries(
    root: &Path,
    base_sha: Option<&str>,
) -> Result<Vec<GitEntry>, (i32, String)> {
    let mut by_path: BTreeMap<String, GitEntry> = BTreeMap::new();
    let add = |map: &mut BTreeMap<String, GitEntry>, e: GitEntry| {
        if let Some(prev) = map.get_mut(&e.path) {
            prev.status = if e.deleted {
                'D'
            } else if prev.status == 'A' {
                'A'
            } else {
                e.status
            };
            if prev.renamed_from.is_none() {
                prev.renamed_from = e.renamed_from;
            }
            prev.deleted = e.deleted;
            prev.untracked = prev.untracked || e.untracked;
        } else {
            map.insert(e.path.clone(), e);
        }
    };
    if let Some(base) = base_sha {
        let range = format!("{base}..HEAD");
        let mut args = SAFE_GIT_DIFF_PREFIX.to_vec();
        args.extend([
            "diff",
            "--name-status",
            "-z",
            "-M",
            "--no-ext-diff",
            &range,
            "--",
        ]);
        let out = git_exec(root, &args);
        if out.ok() {
            for e in parse_name_status_z(&out.stdout_utf8()) {
                add(&mut by_path, e);
            }
        }
    }
    for e in git_working_entries(root)? {
        add(&mut by_path, e);
    }
    Ok(by_path.into_values().collect())
}

pub(crate) fn git_all_entries(
    root: &Path,
    visible_files: &[String],
) -> Result<Vec<GitEntry>, (i32, String)> {
    let mut by_path: BTreeMap<String, GitEntry> = BTreeMap::new();
    let tracked: Vec<String> = match git_tracked_files(root) {
        Ok(list) => list
            .into_iter()
            .filter(|p| !is_blocked_secret_path(p))
            .collect(),
        Err(_) => visible_files.to_vec(),
    };
    for p in tracked {
        if !is_pdd_internal_path(&p) {
            by_path.insert(p.clone(), GitEntry::new(p, 'M', None, false, false, true));
        }
    }
    for mut e in git_working_entries(root)? {
        if !is_pdd_internal_path(&e.path) {
            e.tracked_only = false;
            by_path.insert(e.path.clone(), e);
        }
    }
    Ok(by_path.into_values().collect())
}

pub(crate) fn git_unified_diff(root: &Path, range: Option<&str>, paths: &[String]) -> String {
    if paths.is_empty() {
        return String::new();
    }
    let target = match range {
        Some(r) => r,
        None if has_git_head(root) => "HEAD",
        None => return String::new(),
    };
    let mut args = SAFE_GIT_DIFF_PREFIX.to_vec();
    args.extend([
        "diff",
        "--src-prefix=a/",
        "--dst-prefix=b/",
        "--no-color",
        "--no-ext-diff",
        "-M",
        "-U0",
        target,
        "--",
    ]);
    for p in paths {
        args.push(p.as_str());
    }
    let out = git_exec(root, &args);
    if out.ok() {
        out.stdout_utf8()
    } else {
        String::new()
    }
}

pub(crate) fn split_diff_by_file(
    full_diff: &str,
    known_paths: &HashSet<String>,
) -> HashMap<String, String> {
    static PLUS_RE: OnceLock<Regex> = OnceLock::new();
    static RENAME_RE: OnceLock<Regex> = OnceLock::new();
    static MINUS_RE: OnceLock<Regex> = OnceLock::new();
    let plus_re = PLUS_RE.get_or_init(|| {
        Regex::new(r"(?m)^\+\+\+ (?:b/([^\r\n\t]+)|/dev/null)\t?\r?$").expect("valid regex")
    });
    let rename_re = RENAME_RE
        .get_or_init(|| Regex::new(r"(?m)^rename to ([^\r\n]+)\r?$").expect("valid regex"));
    let minus_re = MINUS_RE.get_or_init(|| {
        Regex::new(r"(?m)^--- (?:a/([^\r\n\t]+)|/dev/null)\t?\r?$").expect("valid regex")
    });

    let mut by_path = HashMap::new();
    let mut starts = Vec::new();
    let mut offset = 0usize;
    for line in full_diff.split_inclusive('\n') {
        if line.starts_with("diff --git ") {
            starts.push(offset);
        }
        offset += line.len();
    }
    for idx in 0..starts.len() {
        let start = starts[idx];
        let end = starts.get(idx + 1).copied().unwrap_or(full_diff.len());
        let full_chunk = &full_diff[start..end];
        let chunk = &full_chunk["diff --git ".len()..];
        let header_line = chunk
            .split('\n')
            .next()
            .unwrap_or("")
            .trim_end_matches('\r');
        let mut target = plus_re
            .captures(chunk)
            .and_then(|c| c.get(1))
            .or_else(|| rename_re.captures(chunk).and_then(|c| c.get(1)))
            .or_else(|| minus_re.captures(chunk).and_then(|c| c.get(1)))
            .map(|m| m.as_str().to_string());
        if target.is_none() {
            for candidate in known_paths {
                if header_line.ends_with(&format!(" b/{candidate}")) {
                    target = Some(candidate.clone());
                    break;
                }
            }
            if target.is_none() {
                if let Some(pos) = header_line.rfind(" b/") {
                    target = Some(header_line[pos + 3..].to_string());
                }
            }
        }
        if let Some(t) = target {
            by_path.insert(t, full_chunk.to_string());
        }
    }
    by_path
}

pub fn extract_diff_summary(diff_text: &str) -> DiffSummary {
    static PATTERNS: OnceLock<Vec<Regex>> = OnceLock::new();
    let patterns = PATTERNS.get_or_init(|| {
        vec![
            Regex::new(r"^\s*export\s+(?:default\s+)?(?:async\s+)?function\*?\s+([A-Za-z_$][\w$]*)")
                .expect("valid"),
            Regex::new(r"^\s*export\s+(?:default\s+)?(?:const|let|var|class|interface|type|enum)\s+([A-Za-z_$][\w$]*)")
                .expect("valid"),
            Regex::new(r"^(?:async\s+)?function\*?\s+([A-Za-z_$][\w$]*)\s*\(").expect("valid"),
            Regex::new(r"^(?:async\s+)?def\s+([A-Za-z_]\w*)\s*\(").expect("valid"),
            Regex::new(r"^class\s+([A-Za-z_]\w*)\b").expect("valid"),
            Regex::new(r"^func\s+(?:\([^)]*\)\s*)?([A-Za-z_]\w*)\s*\(").expect("valid"),
            Regex::new(r"^\s*pub(?:\([^)]*\))?\s+(?:async\s+)?(?:fn|struct|enum|trait|type|const)\s+([A-Za-z_]\w*)\b")
                .expect("valid"),
        ]
    });

    let mut added = 0usize;
    let mut removed = 0usize;
    let mut added_symbols = HashSet::new();
    let mut removed_symbols = HashSet::new();
    for raw_line in diff_text.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line.starts_with("+++ ") || line.starts_with("--- ") {
            continue;
        }
        let is_add = line.starts_with('+');
        let is_rem = line.starts_with('-');
        if !is_add && !is_rem {
            continue;
        }
        if is_add {
            added += 1;
        } else {
            removed += 1;
        }
        let code_line = &line[1..];
        for pat in patterns {
            if let Some(cap) = pat.captures(code_line) {
                let sym = cap[1].to_string();
                if is_add {
                    added_symbols.insert(sym);
                } else {
                    removed_symbols.insert(sym);
                }
                break;
            }
        }
    }
    let all_syms: BTreeSet<String> = added_symbols
        .iter()
        .chain(removed_symbols.iter())
        .cloned()
        .collect();
    let changed_symbols = all_syms
        .into_iter()
        .map(|symbol| {
            let in_add = added_symbols.contains(&symbol);
            let in_rem = removed_symbols.contains(&symbol);
            let kind = if in_add && in_rem {
                "updated"
            } else if in_add {
                "added"
            } else {
                "removed"
            };
            ChangedSymbol::new(kind, symbol)
        })
        .collect();
    DiffSummary {
        added,
        removed,
        changed_symbols,
    }
}

pub(crate) fn summarize_whole_file(text: &str) -> DiffSummary {
    if text.is_empty() {
        return DiffSummary::empty();
    }
    let raw_lines: Vec<&str> = text
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    let mut diff_lines = Vec::with_capacity(raw_lines.len());
    for (idx, line) in raw_lines.iter().enumerate() {
        if idx + 1 == raw_lines.len() && line.is_empty() {
            continue;
        }
        diff_lines.push(format!("+{line}"));
    }
    extract_diff_summary(&diff_lines.join("\n"))
}

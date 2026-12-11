// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

use pdd_infra::git::{git_exec, split_null_tokens};
use pdd_infra::redact::format_teaching_detail;
use pdd_infra::test_paths::is_js_test_path;
use regex::Regex;
use serde::Serialize;
use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

pub const SHADOW_RUNTIME_BINS: &[&str] = &[
    "node", "npm", "python", "python3", "pytest", "go", "cargo", "sh", "bash",
];

const SHADOW_BIN_ALL_PATHSPECS: &[&str] = &[
    ":(glob)**/node_modules/.bin/**",
    ":(glob)**/.venv/bin/**",
    ":(glob)**/venv/bin/**",
];
const SHADOW_BIN_VENV_PATHSPECS: &[&str] = &[":(glob)**/.venv/bin/**", ":(glob)**/venv/bin/**"];

fn utility_test_dir_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:fixtures?|__fixtures__|helpers?|mocks?|__mocks__|testdata|snapshots?|__snapshots__)/")
            .expect("re")
    })
}

fn py_test_base_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^(?:test_.*|.*_test)\.py$").expect("re"))
}

fn build_line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (idx, b) in text.bytes().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn line_number_at(starts: &[usize], offset: usize) -> usize {
    match starts.binary_search(&offset) {
        Ok(i) => i + 1,
        Err(i) => i.max(1),
    }
}

fn mask_js_non_code(source: &str) -> String {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut prev = b'\0';
    while i < len {
        let ch = bytes[i];
        let next = if i + 1 < len { bytes[i + 1] } else { b'\0' };
        if ch == b'/' && next == b'/' {
            while i < len && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
            continue;
        }
        if ch == b'/' && next == b'*' {
            out.push_str("  ");
            i += 2;
            while i < len {
                if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    out.push_str("  ");
                    i += 2;
                    break;
                }
                out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            continue;
        }
        if ch == b'\'' || ch == b'"' || ch == b'`' {
            let quote = ch;
            out.push(if ch == b'`' { '`' } else { 'q' });
            i += 1;
            while i < len {
                let c = bytes[i];
                if c == b'\\' && i + 1 < len {
                    out.push(' ');
                    out.push(if bytes[i + 1] == b'\n' { '\n' } else { ' ' });
                    i += 2;
                    continue;
                }
                out.push(if c == b'\n' { '\n' } else { ' ' });
                i += 1;
                if c == quote {
                    break;
                }
            }
            prev = b' ';
            continue;
        }
        if ch == b'/' && (prev == b'\0' || b"=(,[!&|?:;{}\n".contains(&prev)) {
            let mut j = i + 1;
            let mut in_class = false;
            let mut closed = false;
            while j < len && bytes[j] != b'\n' {
                if bytes[j] == b'\\' {
                    j += 2;
                    continue;
                }
                if bytes[j] == b'[' {
                    in_class = true;
                } else if bytes[j] == b']' {
                    in_class = false;
                } else if bytes[j] == b'/' && !in_class {
                    closed = true;
                    break;
                }
                j += 1;
            }
            if closed {
                while i <= j {
                    out.push(' ');
                    i += 1;
                }
                while i < len && bytes[i].is_ascii_alphabetic() {
                    out.push(' ');
                    i += 1;
                }
                prev = b' ';
                continue;
            }
        }
        if ch.is_ascii() {
            out.push(ch as char);
            if !ch.is_ascii_whitespace() {
                prev = ch;
            }
            i += 1;
        } else {
            let s = &source[i..];
            if let Some(c) = s.chars().next() {
                out.push(c);
                i += c.len_utf8();
            } else {
                i += 1;
            }
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FocusHit {
    path: String,
    line: usize,
    marker: String,
}

impl FocusHit {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    pub fn marker(&self) -> &str {
        &self.marker
    }
}

fn only_doc_or_fixture_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:docs?|fixtures?|__fixtures__|testdata)/|\.md$").expect("re")
    })
}

fn ruby_spec_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:spec/.*\.rb|[^/]+_spec\.rb)$").expect("re"))
}

pub fn find_executable_only_markers(source: &str, file_path: &str) -> Vec<FocusHit> {
    if source.is_empty()
        || only_doc_or_fixture_re().is_match(file_path)
        || utility_test_dir_re().is_match(file_path)
    {
        return Vec::new();
    }
    let base = file_path.rsplit('/').next().unwrap_or(file_path);
    if py_test_base_re().is_match(base) {
        static PY_ONLY_RE: OnceLock<Regex> = OnceLock::new();
        let re = PY_ONLY_RE.get_or_init(|| Regex::new(r"^\s*@pytest\.mark\.only\b").expect("re"));
        let mut hits = Vec::new();
        for (idx, raw) in source.split('\n').enumerate() {
            let line = raw.strip_suffix('\r').unwrap_or(raw);
            if line.trim_start().starts_with('#') {
                continue;
            }
            if re.is_match(line) {
                hits.push(FocusHit {
                    path: file_path.to_string(),
                    line: idx + 1,
                    marker: "@pytest.mark.only".to_string(),
                });
            }
        }
        return hits;
    }
    if ruby_spec_path_re().is_match(file_path) {
        static RB_FOCUS_CALL: OnceLock<Regex> = OnceLock::new();
        static RB_FOCUS_OPT: OnceLock<Regex> = OnceLock::new();
        let call_re = RB_FOCUS_CALL.get_or_init(|| {
            Regex::new(r#"^\s*(fit|fdescribe|fcontext)(?:\s*\(\s*|\s+)['"]"#).expect("re")
        });
        let opt_re = RB_FOCUS_OPT.get_or_init(|| {
            Regex::new(r"^\s*(?:it|describe|context|example|specify|RSpec\.describe)\b.*(?:\bfocus\s*:\s*true\b|:focus\s*=>\s*true\b)").expect("re")
        });
        let mut hits = Vec::new();
        for (idx, raw) in source.split('\n').enumerate() {
            let line = raw.strip_suffix('\r').unwrap_or(raw);
            if line.trim_start().starts_with('#') {
                continue;
            }
            let code_only = line.split('#').next().unwrap_or(line);
            if let Some(cap) = call_re.captures(code_only) {
                hits.push(FocusHit {
                    path: file_path.to_string(),
                    line: idx + 1,
                    marker: cap[1].to_string(),
                });
                continue;
            }
            if opt_re.is_match(code_only) {
                hits.push(FocusHit {
                    path: file_path.to_string(),
                    line: idx + 1,
                    marker: "focus: true".to_string(),
                });
            }
        }
        return hits;
    }
    if !is_js_test_path(file_path) {
        return Vec::new();
    }
    static DOT_ONLY_RE: OnceLock<Regex> = OnceLock::new();
    static FIT_RE: OnceLock<Regex> = OnceLock::new();
    let dot_re = DOT_ONLY_RE.get_or_init(|| {
        Regex::new(r"(?:test|it|describe|suite|context)\s*\.\s*only(?:\s*\.\s*each)?\s*[(`]")
            .expect("re")
    });
    let fit_re = FIT_RE.get_or_init(|| {
        Regex::new(r"(?m)(?:^|[;{}])[ \t]*(fit|fdescribe)[ \t]*\([ \t]*[q`]").expect("re")
    });
    let masked = mask_js_non_code(source);
    let ls = build_line_starts(&masked);
    let bytes = masked.as_bytes();
    let mut hits = Vec::new();
    let mut seen: HashSet<usize> = HashSet::new();

    for m in dot_re.find_iter(&masked) {
        if m.start() > 0 {
            let prev = bytes[m.start() - 1];
            if prev.is_ascii_alphanumeric() || matches!(prev, b'.' | b'_' | b'$') {
                continue;
            }
        }
        let raw_match = m.as_str();
        let trimmed = raw_match.trim_end_matches(['(', '`', ' ', '\t', '\r', '\n']);
        if !trimmed.ends_with("each") && !raw_match.ends_with('(') {
            continue;
        }
        let line = line_number_at(&ls, m.start());
        if seen.insert(line) {
            let compact: String = trimmed.chars().filter(|c| !c.is_whitespace()).collect();
            hits.push(FocusHit {
                path: file_path.to_string(),
                line,
                marker: compact,
            });
        }
    }
    for cap in fit_re.captures_iter(&masked) {
        let Some(m_name) = cap.get(1) else { continue };
        let line = line_number_at(&ls, m_name.start());
        if seen.insert(line) {
            hits.push(FocusHit {
                path: file_path.to_string(),
                line,
                marker: m_name.as_str().to_string(),
            });
        }
    }
    hits.sort_by_key(|h| h.line);
    hits
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ConflictHit {
    path: String,
    line: usize,
}

impl ConflictHit {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }
}

fn conflict_fixture_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:fixtures?|__fixtures__|testdata)/").expect("re"))
}

fn markdown_ext_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)\.(?:md|mdx|markdown)$").expect("re"))
}

pub fn find_conflict_markers(source: &str, file_path: &str) -> Vec<ConflictHit> {
    if source.is_empty() || conflict_fixture_re().is_match(file_path) {
        return Vec::new();
    }
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re = FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("re"));
    let close_re = CLOSE_RE.get_or_init(|| Regex::new(r"^ {0,3}(?:`+|~+)[ \t]*$").expect("re"));

    let is_markdown = markdown_ext_re().is_match(file_path);
    let mut fence: Option<(char, usize)> = None;
    let mut state: u8 = 0; // 0 = outside, 1 = saw <<<<<<<, 2 = saw =======
    let mut start_line = 0usize;
    let mut hits = Vec::new();

    for (idx, raw) in source.split('\n').enumerate() {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        if is_markdown {
            if let Some((fch, flen)) = fence {
                if let Some(cap) = fence_re.captures(line) {
                    let tok = &cap[1];
                    if tok.starts_with(fch) && tok.len() >= flen && close_re.is_match(line) {
                        fence = None;
                    }
                }
                continue;
            }
            if let Some(cap) = fence_re.captures(line) {
                let tok = &cap[1];
                let rest = &cap[2];
                let fch = tok.chars().next().unwrap_or('`');
                if !(fch == '`' && rest.contains('`')) {
                    fence = Some((fch, tok.len()));
                    state = 0;
                    continue;
                }
            }
        }
        if line.starts_with("<<<<<<<")
            && (line.len() == 7 || line.as_bytes()[7].is_ascii_whitespace())
        {
            state = 1;
            start_line = idx + 1;
        } else if state == 1 && line == "=======" {
            state = 2;
        } else if state == 2
            && line.starts_with(">>>>>>>")
            && (line.len() == 7 || line.as_bytes()[7].is_ascii_whitespace())
        {
            hits.push(ConflictHit {
                path: file_path.to_string(),
                line: start_line,
            });
            state = 0;
        }
    }
    hits
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ShadowBinMatch {
    prefix: String,
    root_dir: String,
    matched_dir: String,
    ignore_dir: String,
    kind: String,
    binary_name: String,
}

impl ShadowBinMatch {
    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    pub fn root_dir(&self) -> &str {
        &self.root_dir
    }

    pub fn matched_dir(&self) -> &str {
        &self.matched_dir
    }

    pub fn ignore_dir(&self) -> &str {
        &self.ignore_dir
    }

    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn binary_name(&self) -> &str {
        &self.binary_name
    }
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
            let binary_name = rest.iter().rev().find(|s| !s.is_empty()).copied()?;
            let prefix = format!("{}/", parts[..=i + 1].join("/"));
            let root_dir = format!("{}/", parts[..=i].join("/"));
            let matched_dir = format!("{a}/{b}/");
            let ignore_dir = format!("{a}/");
            let kind = if a == "node_modules" {
                "node_modules".to_string()
            } else {
                "venv".to_string()
            };
            return Some(ShadowBinMatch {
                prefix,
                root_dir,
                matched_dir,
                ignore_dir,
                kind,
                binary_name: binary_name.to_string(),
            });
        }
    }
    None
}

#[derive(Debug, Clone, Serialize)]
pub struct ShadowBinaryHit {
    path: String,
    prefix: String,
    kind: String,
    source: String,
    reason: String,
}

impl ShadowBinaryHit {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn source(&self) -> &str {
        &self.source
    }

    pub fn reason(&self) -> &str {
        &self.reason
    }
}

pub fn format_shadow_binary_error_parts(
    rel_path: &str,
    source: Option<&str>,
    rerun: &str,
) -> (String, String) {
    let matched = match_shadow_bin_path(rel_path);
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
    let cached_rm_arg = if root_dir
        .chars()
        .any(|c| c.is_whitespace() || matches!(c, '"' | '\'' | '$' | '`' | '\\'))
    {
        format!("'{}'", root_dir.replace('\'', "'\\''"))
    } else {
        root_dir.to_string()
    };
    let is_venv = matched.as_ref().is_some_and(|m| m.kind == "venv");
    let is_core_runtime_bin = matched.as_ref().is_some_and(|m| {
        m.kind == "node_modules" && SHADOW_RUNTIME_BINS.contains(&m.binary_name.as_str())
    });

    let (invariant, fix) = if is_venv {
        match source {
            Some("untracked") => (
                format!("Untracked shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore for a local Python virtual environment, or remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
            ),
            Some("tracked") => (
                format!("Git-tracked shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Remove \"{rel_path}\" from git tracking (for example `git rm -r --cached {cached_rm_arg}`) and add \"{ignore_dir}\" to .gitignore"),
            ),
            _ => (
                format!("Shadow binary \"{rel_path}\" under {prefix} (Python virtual environment) can intercept repository test commands"),
                format!("Add \"{ignore_dir}\" to .gitignore if this is an untracked local Python virtual environment, or remove \"{rel_path}\" so host toolchain binaries are not shadowed"),
            ),
        }
    } else if source == Some("on-disk") {
        let bin_label = matched
            .as_ref()
            .map(|m| m.binary_name.as_str())
            .filter(|s| !s.is_empty())
            .unwrap_or(rel_path);
        (
            format!("Shadow binary \"{rel_path}\" under {prefix} shadows core runtime binary \"{bin_label}\" on PATH during test commands"),
            format!("Remove \"{rel_path}\" so repository commands execute the authentic host toolchain"),
        )
    } else if source == Some("untracked") {
        let fix = if is_core_runtime_bin || ignore_dir.is_empty() {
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
    } else if source == Some("tracked") {
        let fix = if is_core_runtime_bin || ignore_dir.is_empty() {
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

    let detail = format_teaching_detail(&invariant, &fix, rerun);
    (
        rel_path.to_string(),
        format!("Error: diff gate: {rel_path}:1 [diff-shadow-bin] {detail}"),
    )
}

pub fn detect_shadow_binaries(
    root: Option<&Path>,
    touched_files: &[String],
    base_sha: Option<&str>,
) -> Vec<ShadowBinaryHit> {
    let mut hits = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();

    let mut add_hit = |rel: &str, source: &str, reason_fn: &dyn Fn(&ShadowBinMatch) -> String| {
        if rel.is_empty() || seen.contains(rel) {
            return;
        }
        let Some(m) = match_shadow_bin_path(rel) else {
            return;
        };
        seen.insert(rel.to_string());
        let reason = reason_fn(&m);
        hits.push(ShadowBinaryHit {
            path: rel.to_string(),
            prefix: m.prefix,
            kind: m.kind,
            source: source.to_string(),
            reason,
        });
    };

    if let (Some(r), Some(sha)) = (root, base_sha) {
        let mut ls_venv = vec!["ls-files", "-z", "--"];
        ls_venv.extend_from_slice(SHADOW_BIN_VENV_PATHSPECS);
        let tracked_venv = git_exec(r, &ls_venv);
        if tracked_venv.ok() {
            for rel in split_null_tokens(&tracked_venv.stdout_utf8()) {
                add_hit(&rel, "tracked", &|m| {
                    format!("git-tracked virtualenv binary under {}", m.prefix)
                });
            }
        }

        let mut diff_args = vec!["diff", "--diff-filter=d", "--name-only", "-z", sha, "--"];
        diff_args.extend_from_slice(SHADOW_BIN_ALL_PATHSPECS);
        let diff_bin = git_exec(r, &diff_args);
        if diff_bin.ok() {
            for rel in split_null_tokens(&diff_bin.stdout_utf8()) {
                add_hit(&rel, "tracked", &|m| {
                    format!(
                        "git diff modifies or adds a shadow binary under {}",
                        m.prefix
                    )
                });
            }
        }

        let mut untracked_args = vec!["ls-files", "--others", "--exclude-standard", "-z", "--"];
        untracked_args.extend_from_slice(SHADOW_BIN_ALL_PATHSPECS);
        let untracked_bin = git_exec(r, &untracked_args);
        if untracked_bin.ok() {
            for rel in split_null_tokens(&untracked_bin.stdout_utf8()) {
                add_hit(&rel, "untracked", &|m| {
                    format!("untracked shadow binary under {}", m.prefix)
                });
            }
        }
    }

    if let Some(r) = root {
        for bin in SHADOW_RUNTIME_BINS {
            let rel = format!("node_modules/.bin/{bin}");
            if let Ok(meta) = fs::symlink_metadata(r.join("node_modules").join(".bin").join(bin)) {
                if meta.file_type().is_file() || meta.file_type().is_symlink() {
                    add_hit(&rel, "on-disk", &|_| {
                        format!(
                            "core runtime binary \"{bin}\" exists inside node_modules/.bin/ and shadows PATH during test commands"
                        )
                    });
                }
            }
        }
    }

    for rel in touched_files {
        add_hit(rel, "diff", &|m| {
            format!("diff modifies or adds a shadow binary under {}", m.prefix)
        });
    }

    hits
}

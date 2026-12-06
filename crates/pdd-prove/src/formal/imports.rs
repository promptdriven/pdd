//! Source lexing and multi-language production import resolution for code-bound formal checks.

use pdd_core::ownership::is_test_owned_path;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::{is_canonical_repo_path, posix_dirname};
use regex::Regex;
use std::collections::{BTreeSet, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const JS_RESOLVE_EXTS: &[&str] = &[
    "",
    ".mjs",
    ".js",
    ".cjs",
    ".ts",
    ".tsx",
    ".jsx",
    "/index.mjs",
    "/index.js",
    "/index.cjs",
    "/index.ts",
    "/index.tsx",
];

const PY_IGNORED_MODULES: &[&str] = &[
    "z3",
    "cvc5",
    "pysmt",
    "ortools",
    "pytest",
    "unittest",
    "hypothesis",
    "hypothesis_crosshair",
    "crosshair",
    "math",
    "cmath",
    "random",
    "sys",
    "os",
    "re",
    "json",
    "pathlib",
    "typing",
    "dataclasses",
    "itertools",
    "functools",
    "collections",
    "decimal",
    "fractions",
    "datetime",
    "time",
    "subprocess",
    "tempfile",
    "shutil",
    "io",
    "copy",
    "enum",
    "abc",
    "inspect",
    "importlib",
    "contextlib",
    "threading",
    "multiprocessing",
    "asyncio",
    "hashlib",
    "hmac",
    "base64",
    "uuid",
    "struct",
    "statistics",
    "operator",
    "heapq",
    "bisect",
    "array",
    "queue",
    "string",
    "textwrap",
    "warnings",
    "logging",
    "argparse",
    "csv",
    "sqlite3",
    "http",
    "urllib",
    "socket",
    "ssl",
    "email",
    "html",
    "xml",
    "zlib",
    "gzip",
    "tarfile",
    "zipfile",
    "pickle",
    "shelve",
    "pprint",
    "traceback",
    "gc",
    "weakref",
    "types",
    "numbers",
    "builtins",
    "__future__",
];

fn production_code_file_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\.(?:mjs|cjs|js|ts|tsx|jsx|py|go|rs|java|kt|rb|c|cc|cpp|h|hpp|cs|swift|scala|php|sh)$").expect("re")
    })
}

fn non_production_proof_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^(?:prompts|docs|user_stories|pdd/stories|contracts|specs?|models?|fixtures|examples)/|\.prompt\.md$|\.mdx?$|^(?:tests?(?:[_-][a-z0-9]+)?|__tests__|spec)/|\.(?:test|spec)\.[a-z0-9]+$|_test\.(?:go|rs|py)$|(?:^|/)test_[^/]+\.py$|(?:^|/)(?:__pycache__|\.pytest_cache|node_modules)/)").expect("re")
    })
}

pub(super) fn js_ext_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)\.(?:mjs|cjs|js|ts|tsx|jsx)$").expect("re"))
}

pub fn is_production_code_file(file_path: &str) -> bool {
    is_canonical_repo_path(file_path)
        && production_code_file_re().is_match(file_path)
        && !is_test_owned_path(file_path)
        && !non_production_proof_path_re().is_match(file_path)
}

pub(super) struct LexedSource {
    pub(super) code_only: String,
    pub(super) sentinel_code: String,
    pub(super) strings: Vec<String>,
}

fn nl_mask(s: &str) -> String {
    s.chars()
        .map(|c| if c == '\n' { '\n' } else { ' ' })
        .collect()
}

pub(super) fn lex_c_style_source(source: &str, rust: bool, go: bool) -> LexedSource {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut strings = Vec::new();
    let mut code_only = String::with_capacity(len);
    let mut sentinel_code = String::with_capacity(len);
    let mut i = 0usize;

    let push_string = |raw_text: &str,
                       value: &str,
                       single_line_quote: bool,
                       strings: &mut Vec<String>,
                       code_only: &mut String,
                       sentinel_code: &mut String| {
        let idx = strings.len();
        strings.push(value.to_string());
        let mask = nl_mask(raw_text);
        code_only.push_str(&mask);
        if single_line_quote && !raw_text.contains('\n') {
            sentinel_code.push_str(&format!("__PDD_STR_{idx}__"));
        } else {
            sentinel_code.push_str(&mask);
        }
    };

    while i < len {
        let ch = bytes[i];
        let next = bytes.get(i + 1).copied().unwrap_or(0);
        if ch == b'/' && next == b'/' {
            if let Some(rel) = source[i + 2..].find('\n') {
                code_only.push('\n');
                sentinel_code.push('\n');
                i = i + 2 + rel + 1;
                continue;
            } else {
                break;
            }
        }
        if ch == b'/' && next == b'*' {
            if let Some(rel) = source[i + 2..].find("*/") {
                let end = i + 2 + rel + 2;
                let mask = nl_mask(&source[i..end]);
                code_only.push_str(&mask);
                sentinel_code.push_str(&mask);
                i = end;
                continue;
            } else {
                let mask = nl_mask(&source[i..]);
                code_only.push_str(&mask);
                sentinel_code.push_str(&mask);
                break;
            }
        }
        if rust && (ch == b'r' || ((ch == b'b' || ch == b'c') && next == b'r')) {
            let r_pos = if ch == b'r' { i } else { i + 1 };
            let prev_is_ident =
                i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if !prev_is_ident {
                let mut k = r_pos + 1;
                while k < len && bytes[k] == b'#' {
                    k += 1;
                }
                if k < len && bytes[k] == b'"' {
                    let hashes = "#".repeat(k - (r_pos + 1));
                    let close_seq = format!("\"{hashes}");
                    let (stop, val) = match source[k + 1..].find(&close_seq) {
                        Some(rel) => (k + 1 + rel + close_seq.len(), &source[k + 1..k + 1 + rel]),
                        None => (len, &source[k + 1..]),
                    };
                    push_string(
                        &source[i..stop],
                        val,
                        false,
                        &mut strings,
                        &mut code_only,
                        &mut sentinel_code,
                    );
                    i = stop;
                    continue;
                }
            }
        }
        if rust && ch == b'\'' {
            static CHAR_LIT_RE: OnceLock<Regex> = OnceLock::new();
            let char_re = CHAR_LIT_RE.get_or_init(|| {
                Regex::new(r"^'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'")
                    .expect("re")
            });
            let end_probe = (i + 16).min(len);
            let mut probe_end = end_probe;
            while probe_end < len && !source.is_char_boundary(probe_end) {
                probe_end += 1;
            }
            if let Some(m) = char_re.find(&source[i..probe_end]) {
                let lit = m.as_str();
                push_string(
                    lit,
                    &lit[1..lit.len() - 1],
                    false,
                    &mut strings,
                    &mut code_only,
                    &mut sentinel_code,
                );
                i += lit.len();
                continue;
            }
            code_only.push('\'');
            sentinel_code.push('\'');
            i += 1;
            continue;
        }
        if ch == b'\'' || ch == b'"' || ch == b'`' {
            let mut j = i + 1;
            while j < len {
                if bytes[j] == b'\\' && !(go && ch == b'`') {
                    j = (j + 2).min(len);
                    continue;
                }
                if bytes[j] == ch {
                    j += 1;
                    break;
                }
                j += 1;
            }
            while j < len && !source.is_char_boundary(j) {
                j += 1;
            }
            let raw_lit = &source[i..j];
            let closed = j > i + 1 && bytes[j - 1] == ch;
            let val = if closed {
                &raw_lit[1..raw_lit.len() - 1]
            } else {
                &raw_lit[1..]
            };
            let quote_ok = ch == b'\'' || ch == b'"';
            push_string(
                raw_lit,
                val,
                quote_ok,
                &mut strings,
                &mut code_only,
                &mut sentinel_code,
            );
            i = j;
            continue;
        }
        let c = source[i..].chars().next().unwrap_or(' ');
        code_only.push(c);
        sentinel_code.push(c);
        i += c.len_utf8();
    }
    LexedSource {
        code_only,
        sentinel_code,
        strings,
    }
}

pub(super) fn lex_python_source(source: &str) -> LexedSource {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut strings = Vec::new();
    let mut code_only = String::with_capacity(len);
    let mut sentinel_code = String::with_capacity(len);
    let mut i = 0usize;

    let push_string = |raw_text: &str,
                       value: &str,
                       single_line: bool,
                       strings: &mut Vec<String>,
                       code_only: &mut String,
                       sentinel_code: &mut String| {
        let idx = strings.len();
        strings.push(value.to_string());
        let mask = nl_mask(raw_text);
        code_only.push_str(&mask);
        if single_line {
            sentinel_code.push_str(&format!("__PDD_STR_{idx}__"));
        } else {
            sentinel_code.push_str(&mask);
        }
    };

    while i < len {
        let ch = bytes[i];
        if ch == b'#' {
            if let Some(rel) = source[i + 1..].find('\n') {
                code_only.push('\n');
                sentinel_code.push('\n');
                i = i + 1 + rel + 1;
                continue;
            } else {
                break;
            }
        }
        if (ch == b'"' || ch == b'\'')
            && bytes.get(i + 1) == Some(&ch)
            && bytes.get(i + 2) == Some(&ch)
        {
            let delim = if ch == b'"' { "\"\"\"" } else { "'''" };
            let mut j = i + 3;
            while j < len {
                if bytes[j] == b'\\' {
                    j = (j + 2).min(len);
                    continue;
                }
                if bytes[j..].starts_with(delim.as_bytes()) {
                    j += 3;
                    break;
                }
                j += 1;
            }
            while j < len && !source.is_char_boundary(j) {
                j += 1;
            }
            let block = &source[i..j];
            let val = if block.len() >= 6 && block.ends_with(delim) {
                &block[3..block.len() - 3]
            } else {
                &block[3..]
            };
            push_string(
                block,
                val,
                false,
                &mut strings,
                &mut code_only,
                &mut sentinel_code,
            );
            i = j;
            continue;
        }
        if ch == b'\'' || ch == b'"' {
            let mut j = i + 1;
            while j < len {
                if bytes[j] == b'\\' {
                    if bytes.get(j + 1) == Some(&b'\r') && bytes.get(j + 2) == Some(&b'\n') {
                        j += 3;
                        continue;
                    }
                    j = (j + 2).min(len);
                    continue;
                }
                if bytes[j] == b'\n' {
                    break;
                }
                if bytes[j] == ch {
                    j += 1;
                    break;
                }
                j += 1;
            }
            while j < len && !source.is_char_boundary(j) {
                j += 1;
            }
            let raw_lit = &source[i..j];
            let closed = j > i + 1 && bytes[j - 1] == ch;
            let single_line = closed && !raw_lit.contains('\n');
            let val = if closed {
                &raw_lit[1..raw_lit.len() - 1]
            } else {
                &raw_lit[1..]
            };
            push_string(
                raw_lit,
                val,
                single_line,
                &mut strings,
                &mut code_only,
                &mut sentinel_code,
            );
            i = j;
            continue;
        }
        let c = source[i..].chars().next().unwrap_or(' ');
        code_only.push(c);
        sentinel_code.push(c);
        i += c.len_utf8();
    }
    LexedSource {
        code_only,
        sentinel_code,
        strings,
    }
}

pub(super) fn detect_language(file_path: &str) -> &'static str {
    if js_ext_re().is_match(file_path) {
        "javascript"
    } else if file_path.to_ascii_lowercase().ends_with(".py") {
        "python"
    } else if file_path.to_ascii_lowercase().ends_with(".go") {
        "go"
    } else if file_path.to_ascii_lowercase().ends_with(".rs") {
        "rust"
    } else {
        "other"
    }
}

fn normalize_posix_path(raw: &str) -> String {
    let mut stack: Vec<&str> = Vec::new();
    for seg in raw.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if stack.last().is_some_and(|s| *s != "..") {
                    stack.pop();
                } else {
                    stack.push("..");
                }
            }
            other => stack.push(other),
        }
    }
    stack.join("/")
}

fn resolve_relative_js_target(
    from_file: &str,
    raw_spec: &str,
    repo_set: &HashSet<String>,
) -> Option<String> {
    if !raw_spec.starts_with("./") && !raw_spec.starts_with("../") {
        return None;
    }
    let clean_spec = raw_spec.split(['?', '#']).next().unwrap_or(raw_spec);
    let base_dir = posix_dirname(from_file);
    let combined = if base_dir.is_empty() || base_dir == "." {
        clean_spec.to_string()
    } else {
        format!("{base_dir}/{clean_spec}")
    };
    let joined = normalize_posix_path(&combined);
    if !is_canonical_repo_path(&joined) {
        return None;
    }
    for suffix in JS_RESOLVE_EXTS {
        let cand = format!("{joined}{suffix}");
        if repo_set.contains(&cand) {
            return Some(cand);
        }
    }
    static JS_ENDING_RE: OnceLock<Regex> = OnceLock::new();
    let ending = JS_ENDING_RE.get_or_init(|| Regex::new(r"(?i)\.[cm]?js$").expect("re"));
    if ending.is_match(&joined) {
        let stem = ending.replace(&joined, "");
        for ext in [".ts", ".tsx", ".mts", ".cts"] {
            let cand = format!("{stem}{ext}");
            if repo_set.contains(&cand) {
                return Some(cand);
            }
        }
    }
    None
}

fn is_type_only_clause(clause: &str) -> bool {
    let trimmed = clause.trim_start();
    if let Some(rest) = trimmed.strip_prefix("type") {
        rest.is_empty()
            || !rest
                .as_bytes()
                .first()
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'$')
    } else {
        false
    }
}

pub(super) fn extract_js_specifiers(lexed: &LexedSource) -> Vec<String> {
    static SINGLE_RE: OnceLock<Regex> = OnceLock::new();
    static MULTI_RE: OnceLock<Regex> = OnceLock::new();
    static DYN_RE: OnceLock<Regex> = OnceLock::new();
    static REQ_RE: OnceLock<Regex> = OnceLock::new();
    static URL_RE: OnceLock<Regex> = OnceLock::new();

    let mut specs = BTreeSet::new();
    let mut add_idx = |idx_str: &str| {
        if let Ok(idx) = idx_str.parse::<usize>() {
            if let Some(val) = lexed.strings.get(idx) {
                let t = val.trim();
                if !t.is_empty() {
                    specs.insert(t.to_string());
                }
            }
        }
    };

    let single_re = SINGLE_RE.get_or_init(|| {
        Regex::new(r"(?:^|[;\n])\s*(?:import|export)\s+([^;\n]*?)__PDD_STR_(\d+)__").expect("re")
    });
    for cap in single_re.captures_iter(&lexed.sentinel_code) {
        let mid = &cap[1];
        if is_type_only_clause(mid) {
            continue;
        }
        if mid.trim().is_empty() || mid.contains("from") {
            add_idx(&cap[2]);
        }
    }

    let multi_re = MULTI_RE.get_or_init(|| {
        Regex::new(
            r"(?s)(?:^|[;\n])\s*(?:import|export)\s+([^{;\n]*)\{[^}]*\}\s*from\s+__PDD_STR_(\d+)__",
        )
        .expect("re")
    });
    for cap in multi_re.captures_iter(&lexed.sentinel_code) {
        if !is_type_only_clause(&cap[1]) {
            add_idx(&cap[2]);
        }
    }

    let dyn_re =
        DYN_RE.get_or_init(|| Regex::new(r"\bimport\s*\(\s*__PDD_STR_(\d+)__\s*\)").expect("re"));
    for cap in dyn_re.captures_iter(&lexed.sentinel_code) {
        add_idx(&cap[1]);
    }

    let req_re =
        REQ_RE.get_or_init(|| Regex::new(r"require\s*\(\s*__PDD_STR_(\d+)__\s*\)").expect("re"));
    let sc_bytes = lexed.sentinel_code.as_bytes();
    for cap in req_re.captures_iter(&lexed.sentinel_code) {
        let start = cap.get(0).map(|m| m.start()).unwrap_or(0);
        let prev_bad = start > 0
            && (sc_bytes[start - 1].is_ascii_alphanumeric()
                || matches!(sc_bytes[start - 1], b'_' | b'$' | b'.'));
        if !prev_bad {
            add_idx(&cap[1]);
        }
    }

    let url_re = URL_RE.get_or_init(|| {
        Regex::new(r"\bnew\s+URL\s*\(\s*__PDD_STR_(\d+)__\s*,\s*import\.meta\.url\s*\)")
            .expect("re")
    });
    for cap in url_re.captures_iter(&lexed.sentinel_code) {
        add_idx(&cap[1]);
    }
    specs.into_iter().collect()
}

pub(super) fn resolve_js_production_imports(
    real_root: &Path,
    file_path: &str,
    lexed: &LexedSource,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    let mut prod = BTreeSet::new();
    let mut visited = HashSet::new();
    visited.insert(file_path.to_string());
    fn walk(
        real_root: &Path,
        cur_file: &str,
        cur_lexed: &LexedSource,
        depth: usize,
        repo_set: &HashSet<String>,
        visited: &mut HashSet<String>,
        prod: &mut BTreeSet<String>,
    ) {
        for spec in extract_js_specifiers(cur_lexed) {
            let Some(target) = resolve_relative_js_target(cur_file, &spec, repo_set) else {
                continue;
            };
            if is_production_code_file(&target) {
                prod.insert(target);
            } else if depth > 0
                && !visited.contains(&target)
                && visited.len() < 40
                && js_ext_re().is_match(&target)
            {
                visited.insert(target.clone());
                if let Some(helper_raw) = read_safe_utf8(real_root, &target, DEFAULT_MAX_FILE_BYTES)
                {
                    let hl = lex_c_style_source(&helper_raw, false, false);
                    walk(real_root, &target, &hl, depth - 1, repo_set, visited, prod);
                }
            }
        }
    }
    walk(
        real_root,
        file_path,
        lexed,
        2,
        repo_set,
        &mut visited,
        &mut prod,
    );
    prod.into_iter().collect()
}

fn resolve_python_module_candidates(
    mod_path: &str,
    from_file: &str,
    leading_dots: usize,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    let mut matches = BTreeSet::new();
    let mut try_base = |base: &str| {
        if base.is_empty() {
            return;
        }
        let norm = normalize_posix_path(base);
        if !is_canonical_repo_path(&norm) {
            return;
        }
        for cand in [format!("{norm}.py"), format!("{norm}/__init__.py")] {
            if repo_set.contains(&cand) {
                matches.insert(cand);
            }
        }
    };
    let rel_parts: Vec<&str> = mod_path.split('.').filter(|s| !s.is_empty()).collect();
    if leading_dots > 0 {
        let mut dir = posix_dirname(from_file).to_string();
        for _ in 1..leading_dots {
            dir = posix_dirname(&dir).to_string();
        }
        if dir == "." {
            dir.clear();
        }
        let mut parts = Vec::new();
        if !dir.is_empty() {
            parts.push(dir.as_str());
        }
        parts.extend(rel_parts);
        try_base(&parts.join("/"));
    } else if !rel_parts.is_empty() {
        if PY_IGNORED_MODULES.contains(&rel_parts[0]) {
            return Vec::new();
        }
        let rel = rel_parts.join("/");
        try_base(&rel);
        try_base(&format!("src/{rel}"));
        try_base(&format!("lib/{rel}"));
    }
    matches.into_iter().collect()
}

fn join_python_logical_lines(code_only: &str) -> Vec<String> {
    let mut logical = Vec::new();
    let mut acc = String::new();
    let mut paren_depth: usize = 0;
    for raw in code_only.lines() {
        let line = raw.trim_end();
        let (piece, cont_backslash) = match line.strip_suffix('\\') {
            Some(p) => (p.trim_end(), true),
            None => (line, false),
        };
        let trimmed = piece.trim();
        if !trimmed.is_empty() {
            if !acc.is_empty() {
                acc.push(' ');
            }
            acc.push_str(trimmed);
        }
        for ch in piece.chars() {
            match ch {
                '(' | '[' | '{' => paren_depth += 1,
                ')' | ']' | '}' => paren_depth = paren_depth.saturating_sub(1),
                _ => {}
            }
        }
        if !cont_backslash && paren_depth == 0 {
            let final_line = acc.trim();
            if !final_line.is_empty() {
                logical.push(final_line.to_string());
            }
            acc.clear();
        }
    }
    let rem = acc.trim();
    if !rem.is_empty() {
        logical.push(rem.to_string());
    }
    logical
}

pub(super) fn resolve_subprocess_production_targets(
    file_path: &str,
    lexed: &LexedSource,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    static SUBPROC_RE: OnceLock<Regex> = OnceLock::new();
    let re = SUBPROC_RE.get_or_init(|| {
        Regex::new(r"\b(?:subprocess\.(?:run|Popen|check_output|check_call|call)|os\.system|execFileSync|execFile|spawnSync|spawn|execSync|exec\.Command(?:Context)?)\b|\bCommand::new\b").expect("re")
    });
    if !re.is_match(&lexed.code_only) {
        return Vec::new();
    }
    let mut prod = BTreeSet::new();
    let base_dir = posix_dirname(file_path);
    let mut try_candidate = |raw: &str| {
        let cleaned = raw.trim().replace('\\', "/");
        if cleaned.is_empty() || cleaned.contains('\0') || cleaned.contains("://") {
            return;
        }
        let norm = normalize_posix_path(&cleaned);
        if is_canonical_repo_path(&norm)
            && repo_set.contains(&norm)
            && is_production_code_file(&norm)
        {
            prod.insert(norm);
        }
        if !base_dir.is_empty() && base_dir != "." {
            let rel_joined = normalize_posix_path(&format!("{base_dir}/{cleaned}"));
            if is_canonical_repo_path(&rel_joined)
                && repo_set.contains(&rel_joined)
                && is_production_code_file(&rel_joined)
            {
                prod.insert(rel_joined);
            }
        }
    };
    let vals = &lexed.strings;
    for i in 0..vals.len() {
        try_candidate(&vals[i]);
        let first = vals[i].trim().replace('\\', "/");
        let first_trimmed = first.trim_matches('/');
        if first_trimmed.is_empty() || first_trimmed.chars().any(char::is_whitespace) {
            continue;
        }
        let mut joined = first_trimmed.to_string();
        for seg_raw in vals.iter().skip(i + 1).take(3) {
            let seg = seg_raw.trim().replace('\\', "/");
            let seg_trimmed = seg.trim_matches('/');
            if seg_trimmed.is_empty() || seg_trimmed.chars().any(char::is_whitespace) {
                break;
            }
            joined.push('/');
            joined.push_str(seg_trimmed);
            try_candidate(&joined);
        }
    }
    prod.into_iter().collect()
}

pub(super) fn resolve_python_production_imports(
    real_root: &Path,
    file_path: &str,
    lexed: &LexedSource,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    static FROM_RE: OnceLock<Regex> = OnceLock::new();
    static IMP_RE: OnceLock<Regex> = OnceLock::new();
    static IDENT_RE: OnceLock<Regex> = OnceLock::new();
    static MOD_RE: OnceLock<Regex> = OnceLock::new();
    static DYN_RE: OnceLock<Regex> = OnceLock::new();
    static RAW_MOD_RE: OnceLock<Regex> = OnceLock::new();

    let from_re = FROM_RE.get_or_init(|| {
        Regex::new(r"^from\s+(\.*)([A-Za-z_][A-Za-z0-9_.]*)?\s+import\s+(.+)$").expect("re")
    });
    let imp_re = IMP_RE.get_or_init(|| Regex::new(r"^import\s+(.+)$").expect("re"));
    let ident_re = IDENT_RE.get_or_init(|| Regex::new(r"^[A-Za-z_][A-Za-z0-9_]*$").expect("re"));
    let mod_re = MOD_RE.get_or_init(|| Regex::new(r"^[A-Za-z_][A-Za-z0-9_.]*$").expect("re"));
    let dyn_re = DYN_RE.get_or_init(|| {
        Regex::new(r"\bimportlib\.import_module\s*\(\s*__PDD_STR_(\d+)__\s*(?:,|\))").expect("re")
    });
    let raw_mod_re = RAW_MOD_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9_.]+$").expect("re"));

    let mut prod = BTreeSet::new();
    let mut visited = HashSet::new();
    visited.insert(file_path.to_string());

    #[allow(clippy::too_many_arguments)]
    fn walk(
        real_root: &Path,
        cur_file: &str,
        cur_lexed: &LexedSource,
        depth: usize,
        repo_set: &HashSet<String>,
        visited: &mut HashSet<String>,
        prod: &mut BTreeSet<String>,
        from_re: &Regex,
        imp_re: &Regex,
        ident_re: &Regex,
        mod_re: &Regex,
        dyn_re: &Regex,
        raw_mod_re: &Regex,
    ) {
        let mut candidates = BTreeSet::new();
        for logical_line in join_python_logical_lines(&cur_lexed.code_only) {
            let line = logical_line.trim();
            if line.is_empty() {
                continue;
            }
            if let Some(cap) = from_re.captures(line) {
                let dots = cap[1].len();
                let base_mod = cap.get(2).map(|m| m.as_str()).unwrap_or("");
                for c in resolve_python_module_candidates(base_mod, cur_file, dots, repo_set) {
                    candidates.insert(c);
                }
                let cleaned = cap[3].replace(['(', ')'], "");
                for seg in cleaned.split(',') {
                    let sym = seg.split(" as ").next().unwrap_or("").trim();
                    if !ident_re.is_match(sym) {
                        continue;
                    }
                    let combined = if base_mod.is_empty() {
                        sym.to_string()
                    } else {
                        format!("{base_mod}.{sym}")
                    };
                    for c in resolve_python_module_candidates(&combined, cur_file, dots, repo_set) {
                        candidates.insert(c);
                    }
                }
                continue;
            }
            if let Some(cap) = imp_re.captures(line) {
                for seg in cap[1].split(',') {
                    let mod_name = seg.split(" as ").next().unwrap_or("").trim();
                    if mod_re.is_match(mod_name) {
                        for c in resolve_python_module_candidates(mod_name, cur_file, 0, repo_set) {
                            candidates.insert(c);
                        }
                    }
                }
            }
        }
        for cap in dyn_re.captures_iter(&cur_lexed.sentinel_code) {
            if let Ok(idx) = cap[1].parse::<usize>() {
                if let Some(raw_mod) = cur_lexed.strings.get(idx) {
                    if !raw_mod_re.is_match(raw_mod) {
                        continue;
                    }
                    let dots = raw_mod.bytes().take_while(|&b| b == b'.').count();
                    let mod_name = &raw_mod[dots..];
                    for c in resolve_python_module_candidates(mod_name, cur_file, dots, repo_set) {
                        candidates.insert(c);
                    }
                }
            }
        }
        for target in candidates {
            if is_production_code_file(&target) {
                prod.insert(target);
            } else if depth > 0
                && !visited.contains(&target)
                && visited.len() < 20
                && target.to_ascii_lowercase().ends_with(".py")
            {
                visited.insert(target.clone());
                if let Some(helper_raw) = read_safe_utf8(real_root, &target, DEFAULT_MAX_FILE_BYTES)
                {
                    let hl = lex_python_source(&helper_raw);
                    walk(
                        real_root,
                        &target,
                        &hl,
                        depth - 1,
                        repo_set,
                        visited,
                        prod,
                        from_re,
                        imp_re,
                        ident_re,
                        mod_re,
                        dyn_re,
                        raw_mod_re,
                    );
                }
            }
        }
    }

    walk(
        real_root,
        file_path,
        lexed,
        1,
        repo_set,
        &mut visited,
        &mut prod,
        from_re,
        imp_re,
        ident_re,
        mod_re,
        dyn_re,
        raw_mod_re,
    );
    prod.into_iter().collect()
}

fn extract_go_declared_symbols(code_only: &str) -> Vec<String> {
    static FUNC_RE: OnceLock<Regex> = OnceLock::new();
    static DECL_RE: OnceLock<Regex> = OnceLock::new();
    let func_re = FUNC_RE.get_or_init(|| {
        Regex::new(
            r"(?m)^\s*func\s+(?:\([^)]*\)\s*)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?\s*\(",
        )
        .expect("re")
    });
    let decl_re = DECL_RE.get_or_init(|| {
        Regex::new(r"(?m)^\s*(?:type|var|const)\s+([A-Za-z_][A-Za-z0-9_]*)\b").expect("re")
    });
    let mut syms = BTreeSet::new();
    for cap in func_re.captures_iter(code_only) {
        if &cap[1] != "main" && &cap[1] != "init" {
            syms.insert(cap[1].to_string());
        }
    }
    for cap in decl_re.captures_iter(code_only) {
        let s = &cap[1];
        if s.len() >= 2 || s.as_bytes().first().is_some_and(u8::is_ascii_uppercase) {
            syms.insert(s.to_string());
        }
    }
    syms.into_iter().collect()
}

pub(super) fn extract_go_imported_packages(lexed: &LexedSource) -> Vec<String> {
    static SINGLE_RE: OnceLock<Regex> = OnceLock::new();
    static BLOCK_RE: OnceLock<Regex> = OnceLock::new();
    static STR_RE: OnceLock<Regex> = OnceLock::new();
    let single_re = SINGLE_RE.get_or_init(|| {
        Regex::new(r"(?m)^\s*import\s+(?:[A-Za-z_.]\w*\s+)?__PDD_STR_(\d+)__").expect("re")
    });
    let block_re =
        BLOCK_RE.get_or_init(|| Regex::new(r"(?ms)^\s*import\s*\(([^)]*)\)").expect("re"));
    let str_re = STR_RE.get_or_init(|| Regex::new(r"__PDD_STR_(\d+)__").expect("re"));
    let mut pkgs = Vec::new();
    for cap in single_re.captures_iter(&lexed.sentinel_code) {
        if let Ok(idx) = cap[1].parse::<usize>() {
            if let Some(pkg) = lexed.strings.get(idx) {
                if !pkg.is_empty() {
                    pkgs.push(pkg.clone());
                }
            }
        }
    }
    for block in block_re.captures_iter(&lexed.sentinel_code) {
        for cap in str_re.captures_iter(&block[1]) {
            if let Ok(idx) = cap[1].parse::<usize>() {
                if let Some(pkg) = lexed.strings.get(idx) {
                    if !pkg.is_empty() {
                        pkgs.push(pkg.clone());
                    }
                }
            }
        }
    }
    pkgs
}

fn contains_ident(haystack: &str, ident: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut offset = 0usize;
    while let Some(pos) = haystack[offset..].find(ident) {
        let abs = offset + pos;
        let end = abs + ident.len();
        let before_ok =
            abs == 0 || !(bytes[abs - 1].is_ascii_alphanumeric() || bytes[abs - 1] == b'_');
        let after_ok =
            end == bytes.len() || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
        if before_ok && after_ok {
            return true;
        }
        offset = abs + 1;
    }
    false
}

pub(super) fn resolve_go_production_imports(
    real_root: &Path,
    file_path: &str,
    lexed: &LexedSource,
    all_repo_files: &[String],
) -> Vec<String> {
    static MOD_RE: OnceLock<Regex> = OnceLock::new();
    static PKG_RE: OnceLock<Regex> = OnceLock::new();
    let mut prod = BTreeSet::new();
    let go_mod = read_safe_utf8(real_root, "go.mod", DEFAULT_MAX_FILE_BYTES);
    let mod_path = go_mod.as_deref().and_then(|s| {
        MOD_RE
            .get_or_init(|| Regex::new(r"(?m)^\s*module\s+(\S+)").expect("re"))
            .captures(s)
            .map(|c| c[1].trim_end_matches('/').to_string())
    });

    if let Some(mp) = mod_path {
        for pkg in extract_go_imported_packages(lexed) {
            if pkg != mp && !pkg.starts_with(&format!("{mp}/")) {
                continue;
            }
            let rel_dir = if pkg == mp {
                ""
            } else {
                pkg[mp.len() + 1..].trim_end_matches('/')
            };
            for f in all_repo_files {
                if !f.to_ascii_lowercase().ends_with(".go") || !is_production_code_file(f) {
                    continue;
                }
                let dir = posix_dirname(f);
                let clean_dir = if dir == "." { "" } else { dir };
                if clean_dir == rel_dir {
                    prod.insert(f.clone());
                }
            }
        }
    }

    let pkg_decl = PKG_RE
        .get_or_init(|| Regex::new(r"(?m)^\s*package\s+([A-Za-z_][A-Za-z0-9_]*)").expect("re"))
        .captures(&lexed.code_only)
        .map(|c| c[1].to_string())
        .unwrap_or_default();
    if !pkg_decl.is_empty() && !pkg_decl.ends_with("_test") {
        let fdir = posix_dirname(file_path);
        let file_dir = if fdir == "." { "" } else { fdir };
        for sib in all_repo_files {
            if sib == file_path
                || !sib.to_ascii_lowercase().ends_with(".go")
                || !is_production_code_file(sib)
            {
                continue;
            }
            let d = posix_dirname(sib);
            if (if d == "." { "" } else { d }) != file_dir {
                continue;
            }
            if let Some(sib_raw) = read_safe_utf8(real_root, sib, DEFAULT_MAX_FILE_BYTES) {
                let syms = extract_go_declared_symbols(
                    &lex_c_style_source(&sib_raw, false, true).code_only,
                );
                if syms.iter().any(|sym| contains_ident(&lexed.code_only, sym)) {
                    prod.insert(sib.clone());
                }
            }
        }
    }
    prod.into_iter().collect()
}

pub(super) fn resolve_rust_production_imports(
    real_root: &Path,
    lexed: &LexedSource,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    static NAME_RE: OnceLock<Regex> = OnceLock::new();
    static USE_RE: OnceLock<Regex> = OnceLock::new();
    static MOD_RE: OnceLock<Regex> = OnceLock::new();
    let mut prod = BTreeSet::new();
    let cargo_toml = read_safe_utf8(real_root, "Cargo.toml", DEFAULT_MAX_FILE_BYTES);
    let pkg_name = cargo_toml.as_deref().and_then(|s| {
        NAME_RE
            .get_or_init(|| Regex::new(r#"(?m)^\s*name\s*=\s*"([^"]+)""#).expect("re"))
            .captures(s)
            .map(|c| c[1].replace('-', "_"))
    });

    let mut add_rust_target = |sub_mod: Option<&str>| {
        if let Some(sub) = sub_mod {
            let clean = sub.replace("::", "/");
            for cand in [format!("src/{clean}.rs"), format!("src/{clean}/mod.rs")] {
                if repo_set.contains(&cand) && is_production_code_file(&cand) {
                    prod.insert(cand);
                    return;
                }
            }
        }
        if repo_set.contains("src/lib.rs") && is_production_code_file("src/lib.rs") {
            prod.insert("src/lib.rs".to_string());
        } else if repo_set.contains("src/main.rs") && is_production_code_file("src/main.rs") {
            prod.insert("src/main.rs".to_string());
        }
    };

    let use_re = USE_RE.get_or_init(|| {
        Regex::new(
            r"(?m)^\s*(?:pub\s+)?use\s+([A-Za-z_][A-Za-z0-9_]*)(?:::([A-Za-z_][A-Za-z0-9_:]*))?",
        )
        .expect("re")
    });
    for cap in use_re.captures_iter(&lexed.code_only) {
        let root_ident = &cap[1];
        let sub = cap.get(2).and_then(|m| m.as_str().split("::").next());
        if root_ident == "crate" || pkg_name.as_deref() == Some(root_ident) {
            add_rust_target(sub);
        }
    }
    if let Some(ref pn) = pkg_name {
        if let Ok(ext_re) = Regex::new(&format!(
            r"\bextern\s+crate\s+{}\b|\b{}::[A-Za-z_]",
            regex::escape(pn),
            regex::escape(pn)
        )) {
            if ext_re.is_match(&lexed.code_only) {
                add_rust_target(None);
            }
        }
    }
    let mod_re = MOD_RE.get_or_init(|| {
        Regex::new(r"(?m)^\s*(?:pub\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;").expect("re")
    });
    for cap in mod_re.captures_iter(&lexed.code_only) {
        add_rust_target(Some(&cap[1]));
    }
    prod.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn python_string_scanning_preserves_utf8_and_following_import() {
        let repo_set = HashSet::from(["target.py".to_string(), "ignored.py".to_string()]);
        for delimiter in ["\"\"\"", "'''", "\"", "'"] {
            for value in ["— → ✓ ≤", r"\— → ✓ ≤", "é 🐍"] {
                let value = if delimiter.len() == 3 {
                    format!("{value}\nimport ignored\n")
                } else {
                    value.to_string()
                };
                let source = format!("{delimiter}{value}{delimiter}\nimport target\n");
                let lexed = lex_python_source(&source);

                assert_eq!(lexed.strings, [value], "{source}");
                assert_eq!(
                    resolve_python_production_imports(
                        Path::new("."),
                        "tests/test_formal_example.py",
                        &lexed,
                        &repo_set,
                    ),
                    ["target.py"],
                    "{source}"
                );
            }
        }
    }
}

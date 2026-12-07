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

/// Byte offset just past the `/* ... */` comment that opens at `start`, or `None` when it is
/// never closed. Rust block comments nest, so an inner `*/` does not close the outer comment.
fn block_comment_end(source: &str, start: usize, nested: bool) -> Option<usize> {
    let bytes = source.as_bytes();
    let mut depth = 0usize;
    let mut i = start;
    while i + 1 < bytes.len() {
        match (bytes[i], bytes[i + 1]) {
            (b'/', b'*') if nested || depth == 0 => {
                depth += 1;
                i += 2;
            }
            (b'*', b'/') => {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => i += 1,
        }
    }
    None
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
            if let Some(end) = block_comment_end(source, i, rust) {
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
                        true,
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
            // A Go backtick string is a raw string literal. A JS template literal is a plain
            // string only when it has no `${...}` interpolation.
            let quote_ok = ch != b'`' || go || (closed && !val.contains("${"));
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

/// Byte offset just past the bracket that closes the one opening at `open`, or the end of
/// `code` when it is never closed.
fn matching_close(code: &str, open: usize) -> usize {
    find_matching_close(code, open).unwrap_or(code.len())
}

/// Byte offset just past the bracket that closes the one opening at `open`, or `None` when it
/// is never closed. The byte before a returned offset is always that ASCII closing bracket,
/// so `offset - 1` is a valid `str` slice end.
fn find_matching_close(code: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, b) in code.bytes().enumerate().skip(open) {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
    }
    None
}

/// Byte offset of the bracket that opens the one closing at `close`.
fn matching_open(code: &str, close: usize) -> Option<usize> {
    let bytes = code.as_bytes();
    let mut depth = 0usize;
    for i in (0..=close).rev() {
        match bytes[i] {
            b')' | b']' | b'}' => depth += 1,
            b'(' | b'[' | b'{' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Byte offset where the expression starting at `start` ends: the first newline or `;`
/// outside brackets, or an unmatched closing bracket.
fn expression_end(code: &str, start: usize) -> usize {
    let mut depth = 0usize;
    for (i, b) in code.bytes().enumerate().skip(start) {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' if depth == 0 => return i,
            b')' | b']' | b'}' => depth -= 1,
            b'\n' | b';' if depth == 0 => return i,
            _ => {}
        }
    }
    code.len()
}

/// Splits `text` at each `sep` byte outside brackets. Parts are trimmed; empty parts are kept.
fn split_top_level(text: &str, sep: u8) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (i, b) in text.bytes().enumerate() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ if b == sep && depth == 0 => {
                parts.push(text[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(text[start..].trim());
    parts
}

/// Comma-separated items of a bracket body, without the empty item a trailing comma leaves.
fn split_items(body: &str) -> Vec<&str> {
    let mut items = split_top_level(body, b',');
    if items.last().is_some_and(|s| s.is_empty()) {
        items.pop();
    }
    items
}

fn is_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The statically known value of an expression that builds a subprocess command.
#[derive(Debug, Clone)]
enum CmdValue {
    Text(String),
    List(Vec<CmdValue>),
    Unknown,
}

impl CmdValue {
    fn texts(&self, out: &mut Vec<String>) {
        match self {
            CmdValue::Text(t) => out.push(t.clone()),
            CmdValue::List(items) => items.iter().for_each(|v| v.texts(out)),
            CmdValue::Unknown => {}
        }
    }
}

/// Joins path segments. Unknown segments are allowed only before the first known segment
/// (an unknown base directory such as `__dirname`); an unknown segment after a known one
/// makes the whole path unknown.
fn join_path(segments: impl IntoIterator<Item = CmdValue>) -> CmdValue {
    let mut parts: Vec<String> = Vec::new();
    for seg in segments {
        match seg {
            CmdValue::Text(t) => parts.push(t),
            CmdValue::Unknown if parts.is_empty() => {}
            _ => return CmdValue::Unknown,
        }
    }
    if parts.is_empty() {
        return CmdValue::Unknown;
    }
    let mut joined = String::new();
    for part in parts {
        if part.starts_with('/') && !joined.is_empty() {
            // An absolute segment replaces everything joined before it.
            joined = part;
        } else {
            if !joined.is_empty() && !joined.ends_with('/') {
                joined.push('/');
            }
            joined.push_str(&part);
        }
    }
    CmdValue::Text(joined)
}

/// Concatenates the operands of one `a + b + ...` expression: strings join with no separator
/// and lists concatenate. An unknown operand is allowed only first, and only when the next
/// operand starts with a path separator (an unknown base directory).
fn concat_values(values: Vec<CmdValue>) -> CmdValue {
    if values.iter().any(|v| matches!(v, CmdValue::List(_))) {
        let mut items = Vec::new();
        for v in values {
            match v {
                CmdValue::List(list) => items.extend(list),
                _ => return CmdValue::Unknown,
            }
        }
        return CmdValue::List(items);
    }
    let unknown_base = matches!(values.first(), Some(CmdValue::Unknown))
        && matches!(values.get(1), Some(CmdValue::Text(next)) if next.starts_with('/'));
    let mut out = String::new();
    for (i, v) in values.iter().enumerate() {
        match v {
            CmdValue::Text(t) => out.push_str(t),
            CmdValue::Unknown if i == 0 && unknown_base => {}
            _ => return CmdValue::Unknown,
        }
    }
    if unknown_base {
        out = out.trim_start_matches('/').to_string();
    }
    CmdValue::Text(out)
}

/// Method calls that do not change the path or string they are called on.
const TRANSPARENT_METHODS: &[&str] = &[
    "to_string",
    "to_owned",
    "to_str",
    "to_string_lossy",
    "unwrap",
    "expect",
    "display",
    "as_str",
    "as_ref",
    "as_os_str",
    "as_path",
    "into",
    "clone",
    "resolve",
    "absolute",
    "as_posix",
];

/// Calls that return their single argument as a path or string (multi-argument forms join).
const WRAPPER_CALLS: &[&str] = &[
    "str",
    "os.fspath",
    "Path",
    "pathlib.Path",
    "PurePath",
    "PurePosixPath",
    "pathlib.PurePath",
    "pathlib.PurePosixPath",
    "os.path.abspath",
    "os.path.normpath",
    "os.path.realpath",
    "String",
    "path.normalize",
    "fileURLToPath",
    "url.fileURLToPath",
    "Path::new",
    "PathBuf::from",
    "String::from",
    "OsStr::new",
    "OsString::from",
    "std::path::Path::new",
    "std::path::PathBuf::from",
    "filepath.Clean",
    "filepath.FromSlash",
    "filepath.ToSlash",
    "path.Clean",
    "string",
];

/// Calls that join all their arguments as path segments.
const PATH_JOIN_CALLS: &[&str] = &[
    "os.path.join",
    "posixpath.join",
    "path.join",
    "path.posix.join",
    "path.resolve",
    "path.posix.resolve",
    "filepath.Join",
    "path.Join",
];

/// Evaluates command-building expressions in one lexed source file.
struct CmdEvaluator<'a> {
    code: &'a str,
    strings: &'a [String],
    language: &'a str,
}

impl CmdEvaluator<'_> {
    const MAX_DEPTH: usize = 8;

    fn literal(&self, expr: &str) -> Option<String> {
        static LIT_RE: OnceLock<Regex> = OnceLock::new();
        let lit_re =
            LIT_RE.get_or_init(|| Regex::new(r"^([A-Za-z]{0,2})__PDD_STR_(\d+)__$").expect("re"));
        let cap = lit_re.captures(expr)?;
        let prefix_ok = match self.language {
            "python" => matches!(
                cap[1].to_ascii_lowercase().as_str(),
                "" | "r" | "b" | "u" | "rb" | "br"
            ),
            "rust" => matches!(&cap[1], "" | "b"),
            _ => cap[1].is_empty(),
        };
        if !prefix_ok {
            return None;
        }
        self.strings.get(cap[2].parse::<usize>().ok()?).cloned()
    }

    /// Strips one wrapper that leaves the value unchanged: a borrow, a `mut`, a Go `...`
    /// spread, a Rust `?`, or a transparent method call such as `.to_string()`.
    fn strip_transparent(expr: &str) -> Option<&str> {
        let e = expr.trim();
        if let Some(rest) = e.strip_prefix('&') {
            return Some(rest.trim());
        }
        if let Some(rest) = e.strip_prefix("mut ") {
            return Some(rest.trim());
        }
        if let Some(rest) = e.strip_suffix("...") {
            return Some(rest.trim());
        }
        if let Some(rest) = e.strip_suffix('?') {
            return Some(rest.trim());
        }
        let close = e.len().checked_sub(1)?;
        if !e.ends_with(')') {
            return None;
        }
        let open = matching_open(e, close)?;
        let before = &e[..open];
        let name_start = before
            .char_indices()
            .rev()
            .find(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_'))
            .map_or(0, |(i, c)| i + c.len_utf8());
        let name = &before[name_start..];
        let receiver = before[..name_start].trim_end().strip_suffix('.')?;
        let no_args = e[open + 1..close].trim().is_empty();
        (TRANSPARENT_METHODS.contains(&name) && (no_args || name == "expect"))
            .then(|| receiver.trim())
    }

    fn eval(&self, expr: &str, at: usize, depth: usize) -> CmdValue {
        if depth > Self::MAX_DEPTH {
            return CmdValue::Unknown;
        }
        let mut e = expr.trim();
        while let Some(inner) = Self::strip_transparent(e) {
            e = inner;
        }
        if e.is_empty() {
            return CmdValue::Unknown;
        }
        if let Some(text) = self.literal(e) {
            return CmdValue::Text(text);
        }
        let python = self.language == "python";
        if python {
            // Comprehensions, conditionals and lambdas are not static values.
            if ["for", "if", "lambda"]
                .iter()
                .any(|kw| contains_ident(e, kw))
            {
                return CmdValue::Unknown;
            }
            // Adjacent literals in one expression are one implicitly concatenated string.
            let pieces: Vec<&str> = e.split_whitespace().collect();
            if pieces.len() > 1 {
                if let Some(texts) = pieces
                    .iter()
                    .map(|p| self.literal(p))
                    .collect::<Option<Vec<_>>>()
                {
                    return CmdValue::Text(texts.concat());
                }
            }
        }
        let plus = split_top_level(e, b'+');
        if plus.len() > 1 {
            return concat_values(plus.iter().map(|p| self.eval(p, at, depth + 1)).collect());
        }
        if python {
            let slash = split_top_level(e, b'/');
            if slash.len() > 1 {
                return join_path(slash.iter().map(|p| self.eval(p, at, depth + 1)));
            }
        }
        if let Some(items) = self.collection_items(e) {
            if items.len() == 1
                && e.starts_with('(')
                && !e.trim_end_matches(')').trim_end().ends_with(',')
            {
                return self.eval(items[0], at, depth + 1);
            }
            return CmdValue::List(
                items
                    .iter()
                    .map(|item| self.eval(item, at, depth + 1))
                    .collect(),
            );
        }
        if e.ends_with(')') {
            if let Some(open) = matching_open(e, e.len() - 1) {
                let callee = e[..open].trim();
                let args = split_items(&e[open + 1..e.len() - 1]);
                return self.eval_call(callee, &args, at, depth);
            }
        }
        if is_identifier(e) {
            return self.resolve_variable(e, at, depth);
        }
        CmdValue::Unknown
    }

    /// Items of a list, array, slice, vector or tuple literal that spans all of `expr`.
    fn collection_items<'e>(&self, expr: &'e str) -> Option<Vec<&'e str>> {
        static GO_SLICE_RE: OnceLock<Regex> = OnceLock::new();
        let go_slice =
            GO_SLICE_RE.get_or_init(|| Regex::new(r"^\[\]\s*[A-Za-z_][\w.]*\s*\{").expect("re"));
        let body_start = if let Some(m) = go_slice.find(expr) {
            m.end() - 1
        } else if expr.starts_with('[') || expr.starts_with('(') {
            0
        } else if let Some(rest) = expr.strip_prefix("vec!") {
            expr.len() - rest.trim_start().len()
        } else {
            return None;
        };
        if find_matching_close(expr, body_start) != Some(expr.len()) {
            return None;
        }
        Some(split_items(&expr[body_start + 1..expr.len() - 1]))
    }

    fn eval_call(&self, callee: &str, args: &[&str], at: usize, depth: usize) -> CmdValue {
        let values = || args.iter().map(|a| self.eval(a, at, depth + 1));
        if PATH_JOIN_CALLS.contains(&callee) {
            return join_path(values());
        }
        if WRAPPER_CALLS.contains(&callee) {
            return match args.len() {
                1 => self.eval(args[0], at, depth + 1),
                0 => CmdValue::Unknown,
                _ if self.language == "python" && callee.contains("Path") => join_path(values()),
                _ => CmdValue::Unknown,
            };
        }
        if callee == "new URL" && args.len() == 2 && args[1] == "import.meta.url" {
            return self.eval(args[0], at, depth + 1);
        }
        if callee == "concat!" {
            return concat_values(values().collect());
        }
        if let Some(receiver) = callee.strip_suffix(".joinpath") {
            if self.language == "python" {
                return join_path(
                    std::iter::once(self.eval(receiver, at, depth + 1)).chain(values()),
                );
            }
        }
        if let Some(receiver) = callee.strip_suffix(".join") {
            if args.len() != 1 {
                return CmdValue::Unknown;
            }
            let recv = self.eval(receiver, at, depth + 1);
            let arg = self.eval(args[0], at, depth + 1);
            return match (recv, arg) {
                // `[..].join(sep)` in JS and Rust; `sep.join([..])` in Python.
                (CmdValue::List(items), CmdValue::Text(sep)) if self.language != "python" => {
                    join_texts(&items, &sep)
                }
                (CmdValue::Text(sep), CmdValue::List(items)) if self.language == "python" => {
                    join_texts(&items, &sep)
                }
                // `Path::join` in Rust.
                (base @ (CmdValue::Text(_) | CmdValue::Unknown), seg @ CmdValue::Text(_))
                    if self.language == "rust" =>
                {
                    join_path([base, seg])
                }
                _ => CmdValue::Unknown,
            };
        }
        CmdValue::Unknown
    }

    /// Value of the last definition of `name` that ends before byte `at` and is still in
    /// scope there. Later assignments and definitions in other scopes are never used.
    fn resolve_variable(&self, name: &str, at: usize, depth: usize) -> CmdValue {
        let Ok(def_re) = Regex::new(&format!(
            r"(?m)(?:^|[^\w.])((?:let\s+(?:mut\s+)?|const\s+|var\s+)?){}\s*(?::[^=\n;]*)?(?::=|=)",
            regex::escape(name)
        )) else {
            return CmdValue::Unknown;
        };
        let code = self.code;
        let mut best: Option<(usize, usize, usize)> = None;
        for cap in def_re.captures_iter(code) {
            let whole = cap.get(0).expect("match");
            let rhs_start = whole.end();
            if code[rhs_start..].starts_with('=') {
                continue;
            }
            let keyword = cap.get(1).expect("group");
            let name_start = keyword.end();
            if keyword.as_str().is_empty() {
                // `f(x, cmd=..)` is a keyword argument, not an assignment.
                let prev = code[..name_start].trim_end().chars().last();
                if matches!(prev, Some('(' | ',')) {
                    continue;
                }
            }
            let rhs_end = expression_end(code, rhs_start);
            if rhs_end > at {
                break;
            }
            if self.in_scope(name_start, at) {
                best = Some((name_start, rhs_start, rhs_end));
            }
        }
        let shadow = self.latest_unknown_binding(name, at);
        match best {
            Some((def_at, _, _)) if shadow.is_some_and(|s| s > def_at) => CmdValue::Unknown,
            Some((def_at, start, end)) => self.eval(&code[start..end], def_at, depth + 1),
            None => CmdValue::Unknown,
        }
    }

    /// Byte offset of the latest binding of `name` visible at byte `at` whose value is not
    /// statically known: a function, method, closure or lambda parameter, a loop variable, an
    /// `as` name, or a destructuring pattern. Such a binding shadows every earlier definition.
    fn latest_unknown_binding(&self, name: &str, at: usize) -> Option<usize> {
        let mut latest: Option<usize> = None;
        let mut note = |pos: usize| latest = Some(latest.map_or(pos, |l| l.max(pos)));
        let code = self.code;
        match self.language {
            "python" => python_unknown_bindings(self, name, at, &mut note),
            "rust" => rust_unknown_bindings(self, name, at, &mut note),
            "javascript" => js_unknown_bindings(self, name, at, &mut note),
            "go" => go_unknown_bindings(code, name, at, &mut note),
            _ => {}
        }
        latest
    }

    /// Whether a definition at byte `def_at` is visible at byte `use_at`.
    fn in_scope(&self, def_at: usize, use_at: usize) -> bool {
        if self.language == "python" {
            return match python_enclosing_scope(self.code, def_at) {
                None => true,
                scope => scope == python_enclosing_scope(self.code, use_at),
            };
        }
        // Block scope: the block holding the definition must still be open at the use.
        let mut depth = 0i32;
        for &b in self.code.as_bytes().get(def_at..use_at).unwrap_or_default() {
            match b {
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth < 0 {
                        return false;
                    }
                }
                _ => {}
            }
        }
        true
    }
}

fn join_texts(items: &[CmdValue], sep: &str) -> CmdValue {
    items
        .iter()
        .map(|v| match v {
            CmdValue::Text(t) => Some(t.as_str()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
        .map_or(CmdValue::Unknown, |parts| CmdValue::Text(parts.join(sep)))
}

fn line_indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Byte offset of the `def`/`class` line whose body holds byte `pos`, or `None` at module level.
fn python_enclosing_scope(code: &str, pos: usize) -> Option<usize> {
    let line_start = code[..pos].rfind('\n').map_or(0, |i| i + 1);
    let line_end = code[pos..].find('\n').map_or(code.len(), |i| pos + i);
    let mut bound = line_indent(&code[line_start..line_end]);
    let mut end = line_start;
    while bound > 0 && end > 0 {
        let start = code[..end - 1].rfind('\n').map_or(0, |i| i + 1);
        let line = &code[start..end - 1];
        end = start;
        if line.trim().is_empty() {
            continue;
        }
        let indent = line_indent(line);
        if indent < bound {
            bound = indent;
            let head = line.trim_start();
            if ["def ", "async def ", "class "]
                .iter()
                .any(|kw| head.starts_with(kw))
            {
                return Some(start);
            }
        }
    }
    None
}

/// Which arguments of a subprocess call carry the executable and its argv.
#[derive(Clone, Copy)]
enum CommandArgs {
    /// Python `subprocess.*`: the first positional argument, or `args=` / `executable=`.
    PythonSubprocess,
    /// The first positional argument only, as one shell command string (`os.system`,
    /// `execSync`).
    ShellString,
    /// The file and the argv array (`execFile*`, `spawn*`).
    FileAndArgv,
    /// Every argument (`exec.Command`).
    All,
    /// Every argument after the context (`exec.CommandContext`).
    AllButFirst,
    /// `Command::new(prog)` plus chained `.arg(..)` / `.args(..)` calls.
    RustCommand,
}

/// One subprocess call: where it starts and where its argument list opens.
struct SubprocessCall {
    at: usize,
    open: usize,
    kind: CommandArgs,
}

/// How the words of one command value are read.
#[derive(Clone, Copy, PartialEq)]
enum ArgMode {
    /// Each argv item is one whole word.
    Argv,
    /// A shell command string: its words are split at whitespace.
    Shell,
}

/// `child_process` functions that run a command, with the arguments that carry it.
const JS_CHILD_PROCESS_CALLS: &[(&str, CommandArgs)] = &[
    ("execFileSync", CommandArgs::FileAndArgv),
    ("execFile", CommandArgs::FileAndArgv),
    ("spawnSync", CommandArgs::FileAndArgv),
    ("spawn", CommandArgs::FileAndArgv),
    ("execSync", CommandArgs::ShellString),
];

fn js_child_process_kind(name: &str) -> Option<CommandArgs> {
    JS_CHILD_PROCESS_CALLS
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(_, kind)| *kind)
}

fn is_child_process_module(spec: &str) -> bool {
    matches!(spec, "child_process" | "node:child_process")
}

/// Local names bound to the `child_process` module, as built by [`js_child_process_bindings`].
struct JsChildProcessBindings {
    /// Function aliases: `local -> exported name`.
    functions: Vec<(String, &'static str)>,
    /// Namespace objects (`import * as cp`, `const cp = require(..)`).
    namespaces: HashSet<String>,
    /// Byte offsets of the `require` declarations that create these bindings.
    declarations: HashSet<usize>,
}

/// Local names bound to the `child_process` module: function aliases (`local -> exported
/// name`) and namespace objects (`import * as cp`, `const cp = require(..)`).
fn js_child_process_bindings(lexed: &LexedSource) -> JsChildProcessBindings {
    static IMPORT_RE: OnceLock<Regex> = OnceLock::new();
    static REQUIRE_RE: OnceLock<Regex> = OnceLock::new();
    let import_re = IMPORT_RE.get_or_init(|| {
        Regex::new(r"\bimport\s+([^;]*?)\s*\bfrom\s*__PDD_STR_(\d+)__").expect("re")
    });
    let require_re = REQUIRE_RE.get_or_init(|| {
        Regex::new(
            r"\b(?:const|let|var)\s+(\{[^}]*\}|[A-Za-z_$][\w$]*)\s*=\s*require\s*\(\s*__PDD_STR_(\d+)__\s*\)",
        )
        .expect("re")
    });
    let module_at = |idx: &str| {
        idx.parse::<usize>()
            .ok()
            .and_then(|i| lexed.strings.get(i))
            .is_some_and(|s| is_child_process_module(s.trim()))
    };
    let mut functions: Vec<(String, &'static str)> = Vec::new();
    let mut namespaces = HashSet::new();
    let mut declarations = HashSet::new();
    // `{ a, b as c }` in an import, `{ a, b: c }` in a require destructuring.
    let mut add_named = |body: &str, alias_sep: &str| {
        for item in split_items(body.trim_matches(|c| c == '{' || c == '}')) {
            let item = item.trim().trim_start_matches("type ").trim();
            let (exported, local) = match item.split_once(alias_sep) {
                Some((e, l)) => (e.trim(), l.trim()),
                None => (item, item),
            };
            if let Some((name, _)) = JS_CHILD_PROCESS_CALLS.iter().find(|(n, _)| *n == exported) {
                functions.push((local.to_string(), name));
            }
        }
    };
    for cap in import_re.captures_iter(&lexed.sentinel_code) {
        if !module_at(&cap[2]) || is_type_only_clause(&cap[1]) {
            continue;
        }
        let clause = cap[1].trim();
        let (head, named) = match clause.find('{') {
            Some(i) => (&clause[..i], Some(&clause[i..])),
            None => (clause, None),
        };
        if let Some(named) = named {
            add_named(named, " as ");
        }
        for part in head.split(',') {
            let part = part.trim();
            let local = part.strip_prefix('*').map_or(part, |rest| {
                rest.trim().strip_prefix("as").unwrap_or(rest).trim()
            });
            if is_js_identifier(local) {
                namespaces.insert(local.to_string());
            }
        }
    }
    for cap in require_re.captures_iter(&lexed.sentinel_code) {
        if !module_at(&cap[2]) {
            continue;
        }
        declarations.insert(cap.get(0).expect("match").start());
        if cap[1].starts_with('{') {
            add_named(&cap[1], ":");
        } else {
            namespaces.insert(cap[1].to_string());
        }
    }
    JsChildProcessBindings {
        functions,
        namespaces,
        declarations,
    }
}

fn is_js_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

/// JavaScript calls to `child_process` functions. A bare call counts only when its name was
/// imported or required from `child_process`; a member call only on a `child_process`
/// namespace. A local function that happens to be named `spawn` never counts.
fn js_subprocess_calls(lexed: &LexedSource) -> Vec<SubprocessCall> {
    static CALL_RE: OnceLock<Regex> = OnceLock::new();
    static REQUIRE_CALL_RE: OnceLock<Regex> = OnceLock::new();
    let call_re = CALL_RE.get_or_init(|| {
        Regex::new(r"([A-Za-z_$][\w$]*)(?:\s*\.\s*([A-Za-z_$][\w$]*))?\s*\(").expect("re")
    });
    let require_call_re = REQUIRE_CALL_RE.get_or_init(|| {
        Regex::new(r"\brequire\s*\(\s*__PDD_STR_(\d+)__\s*\)\s*\.\s*([A-Za-z_$][\w$]*)\s*\(")
            .expect("re")
    });
    let code = lexed.sentinel_code.as_str();
    let bytes = code.as_bytes();
    let JsChildProcessBindings {
        functions,
        namespaces,
        declarations,
    } = js_child_process_bindings(lexed);
    let eval = CmdEvaluator {
        code,
        strings: &lexed.strings,
        language: "javascript",
    };
    // A parameter, loop variable or destructuring pattern of the same name shadows the
    // imported binding inside its scope.
    let shadowed = |name: &str, at: usize| {
        let mut found = false;
        js_unknown_bindings(&eval, name, at, &mut |pos| {
            found |= !declarations.contains(&pos);
        });
        found
    };
    let mut calls = Vec::new();
    for cap in call_re.captures_iter(code) {
        let whole = cap.get(0).expect("match");
        let prev = whole.start().checked_sub(1).map(|i| bytes[i]);
        if prev.is_some_and(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$' | b'.')) {
            continue;
        }
        let kind = match cap.get(2) {
            None => functions
                .iter()
                .find(|(local, _)| local == &cap[1])
                .and_then(|(_, name)| js_child_process_kind(name)),
            Some(method) if namespaces.contains(&cap[1]) => js_child_process_kind(method.as_str()),
            Some(_) => None,
        };
        if let Some(kind) = kind.filter(|_| !shadowed(&cap[1], whole.start())) {
            calls.push(SubprocessCall {
                at: whole.start(),
                open: whole.end() - 1,
                kind,
            });
        }
    }
    for cap in require_call_re.captures_iter(code) {
        let module_ok = cap[1]
            .parse::<usize>()
            .ok()
            .and_then(|i| lexed.strings.get(i))
            .is_some_and(|s| is_child_process_module(s.trim()));
        if let Some(kind) = js_child_process_kind(&cap[2]).filter(|_| module_ok) {
            let whole = cap.get(0).expect("match");
            calls.push(SubprocessCall {
                at: whole.start(),
                open: whole.end() - 1,
                kind,
            });
        }
    }
    calls
}

/// Python, Go and Rust subprocess calls.
fn native_subprocess_calls(code: &str) -> Vec<SubprocessCall> {
    static SUBPROC_RE: OnceLock<Regex> = OnceLock::new();
    let subproc_re = SUBPROC_RE.get_or_init(|| {
        Regex::new(r"\b(?:subprocess\.(?:run|Popen|check_output|check_call|call)|os\.system|exec\.Command(?:Context)?)\b|\bCommand::new\b").expect("re")
    });
    let bytes = code.as_bytes();
    let mut calls = Vec::new();
    for call in subproc_re.find_iter(code) {
        let open = skip_ascii_ws(bytes, call.end());
        if bytes.get(open) != Some(&b'(') {
            continue;
        }
        let kind = match call.as_str() {
            "os.system" => CommandArgs::ShellString,
            "exec.Command" => CommandArgs::All,
            "exec.CommandContext" => CommandArgs::AllButFirst,
            "Command::new" => CommandArgs::RustCommand,
            _ => CommandArgs::PythonSubprocess,
        };
        calls.push(SubprocessCall {
            at: call.start(),
            open,
            kind,
        });
    }
    calls
}

fn skip_ascii_ws(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    i
}

/// Arguments of the `.arg(..)` / `.args(..)` calls in the method chain that starts at byte
/// `start` (just after a receiver), each with the byte offset of its call. Returns the byte
/// offset where the chain ends.
fn rust_chain_args<'c>(code: &'c str, start: usize, out: &mut Vec<(&'c str, usize)>) -> usize {
    let bytes = code.as_bytes();
    let mut i = skip_ascii_ws(bytes, start);
    while bytes.get(i) == Some(&b'.') {
        let name_start = skip_ascii_ws(bytes, i + 1);
        let mut name_end = name_start;
        while name_end < bytes.len()
            && (bytes[name_end].is_ascii_alphanumeric() || bytes[name_end] == b'_')
        {
            name_end += 1;
        }
        let paren = skip_ascii_ws(bytes, name_end);
        if name_end == name_start || bytes.get(paren) != Some(&b'(') {
            break;
        }
        // An unclosed call at the end of the file ends the chain; its arguments never count.
        let Some(method_close) = find_matching_close(code, paren) else {
            return code.len();
        };
        if matches!(&code[name_start..name_end], "arg" | "args") {
            out.push((code[paren + 1..method_close - 1].trim(), name_start));
        }
        i = skip_ascii_ws(bytes, method_close);
    }
    i
}

/// Name of the variable that `let [mut] name [: T] = [path::]Command::new(..)` binds, when the
/// call at byte `at` is such a statement's value.
fn rust_command_binding(code: &str, at: usize) -> Option<&str> {
    static LET_RE: OnceLock<Regex> = OnceLock::new();
    let let_re = LET_RE.get_or_init(|| {
        Regex::new(
            r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;{}]*)?=\s*(?:[A-Za-z_][A-Za-z0-9_]*\s*::\s*)*$",
        )
        .expect("re")
    });
    let window_start = (0..=at.saturating_sub(256))
        .rev()
        .find(|&i| code.is_char_boundary(i))
        .unwrap_or(0);
    let_re
        .captures(&code[window_start..at])
        .map(|cap| cap.get(1).expect("name"))
        .map(|m| &code[window_start + m.start()..window_start + m.end()])
}

/// `.arg(..)` / `.args(..)` calls on the Rust command variable `var` after byte `from`, while
/// `var` still names the command that `let` at byte `def_at` created.
fn rust_command_variable_args<'c>(
    eval: &CmdEvaluator<'c>,
    var: &str,
    def_at: usize,
    from: usize,
    out: &mut Vec<(&'c str, usize)>,
) {
    let code = eval.code;
    let bytes = code.as_bytes();
    let (Ok(use_re), Ok(redef_re)) = (
        Regex::new(&format!(r"\b{}\s*\.", regex::escape(var))),
        Regex::new(&format!(r"\blet\s+(?:mut\s+)?{}\b", regex::escape(var))),
    ) else {
        return;
    };
    // A `let var` in the same block as the command ends its scope. A `let var` in an inner
    // block shadows it only until that inner block closes.
    let mut scope_end = code.len();
    let mut shadowed: Vec<(usize, usize)> = Vec::new();
    for m in redef_re.find_iter(&code[from..]) {
        let redef = from + m.start();
        if brace_depth_change(&bytes[from..redef]) <= 0 {
            scope_end = redef;
            break;
        }
        let block_end =
            enclosing_brace(bytes, redef).map_or(code.len(), |b| matching_close(code, b));
        shadowed.push((redef, block_end));
    }
    for m in use_re.find_iter(&code[from..scope_end]) {
        let pos = from + m.start();
        if pos > 0 && matches!(bytes[pos - 1], b'.' | b':') {
            continue;
        }
        if shadowed
            .iter()
            .any(|&(start, end)| start <= pos && pos < end)
        {
            continue;
        }
        if !eval.in_scope(def_at, pos) {
            break;
        }
        if eval
            .latest_unknown_binding(var, pos)
            .is_some_and(|s| s > def_at)
        {
            continue;
        }
        rust_chain_args(code, pos + var.len(), out);
    }
}

/// Net number of `{` blocks that `bytes` opens (negative when it closes more than it opens).
/// A negative running depth counts as leaving the block, so the result stays at or below it.
fn brace_depth_change(bytes: &[u8]) -> i32 {
    let mut depth = 0i32;
    for &b in bytes {
        match b {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth < 0 {
                    return depth;
                }
            }
            _ => {}
        }
    }
    depth
}

/// Byte offset of the innermost `{` that is still open at byte `pos`.
fn enclosing_brace(bytes: &[u8], pos: usize) -> Option<usize> {
    let mut depth = 0usize;
    for i in (0..pos).rev() {
        match bytes[i] {
            b'}' => depth += 1,
            b'{' => {
                if depth == 0 {
                    return Some(i);
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    None
}

/// The values that form the executable and argv of each subprocess call in `lexed`, each with
/// how its words are read.
fn subprocess_command_values(lexed: &LexedSource, language: &str) -> Vec<(CmdValue, ArgMode)> {
    static KEYWORD_RE: OnceLock<Regex> = OnceLock::new();
    let keyword_re =
        KEYWORD_RE.get_or_init(|| Regex::new(r"^([A-Za-z_]\w*)\s*=([^=]|$)").expect("re"));
    let code = lexed.sentinel_code.as_str();
    let bytes = code.as_bytes();
    let eval = CmdEvaluator {
        code,
        strings: &lexed.strings,
        language,
    };
    let calls = if language == "javascript" {
        js_subprocess_calls(lexed)
    } else {
        native_subprocess_calls(code)
    };
    let mut out = Vec::new();
    for SubprocessCall { at, open, kind } in calls {
        let Some(close) = find_matching_close(code, open).filter(|&c| bytes[c - 1] == b')') else {
            continue;
        };
        let args = split_items(&code[open + 1..close - 1]);
        let (positional, keywords): (Vec<&str>, Vec<&str>) = args
            .iter()
            .partition(|a| language != "python" || !keyword_re.is_match(a));
        let keyword_value = |kw: &'_ str| -> (String, String) {
            let cap = keyword_re.captures(kw).expect("keyword");
            let name = cap[1].to_string();
            let value = kw[cap.get(1).expect("name").end()..].trim_start()[1..].trim();
            (name, value.to_string())
        };
        // (argument, byte offset it is evaluated at, word mode)
        let mut chosen: Vec<(String, usize, ArgMode)> = Vec::new();
        match kind {
            CommandArgs::PythonSubprocess => {
                let shell = keywords
                    .iter()
                    .map(|kw| keyword_value(kw))
                    .any(|(name, value)| name == "shell" && value == "True");
                let args_mode = if shell { ArgMode::Shell } else { ArgMode::Argv };
                if let Some(first) = positional.first() {
                    chosen.push((first.to_string(), at, args_mode));
                }
                for (name, value) in keywords.iter().map(|kw| keyword_value(kw)) {
                    match name.as_str() {
                        "args" => chosen.push((value, at, args_mode)),
                        "executable" => chosen.push((value, at, ArgMode::Argv)),
                        _ => {}
                    }
                }
            }
            CommandArgs::ShellString => {
                if let Some(first) = positional.first() {
                    chosen.push((first.to_string(), at, ArgMode::Shell));
                }
            }
            CommandArgs::FileAndArgv | CommandArgs::All | CommandArgs::AllButFirst => {
                let (skip, take) = match kind {
                    CommandArgs::FileAndArgv => (0, 2),
                    CommandArgs::AllButFirst => (1, usize::MAX),
                    _ => (0, usize::MAX),
                };
                chosen.extend(
                    positional
                        .iter()
                        .skip(skip)
                        .take(take)
                        .map(|a| (a.to_string(), at, ArgMode::Argv)),
                );
            }
            CommandArgs::RustCommand => {
                let mut rust_args: Vec<(&str, usize)> =
                    positional.first().map(|a| (*a, at)).into_iter().collect();
                let chain_end = rust_chain_args(code, close, &mut rust_args);
                if let Some(var) = rust_command_binding(code, at) {
                    rust_command_variable_args(&eval, var, at, chain_end, &mut rust_args);
                }
                chosen.extend(
                    rust_args
                        .into_iter()
                        .map(|(a, pos)| (a.to_string(), pos, ArgMode::Argv)),
                );
            }
        }
        out.extend(
            chosen
                .into_iter()
                .map(|(arg, pos, mode)| (eval.eval(&arg, pos, 0), mode)),
        );
    }
    out
}

/// Words of a POSIX shell command string. Whitespace splits words outside quotes. Single
/// quotes keep their text as is; double quotes and a bare backslash escape the next character.
fn shell_words(text: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut word = String::new();
    let mut in_word = false;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            c if c.is_whitespace() => {
                if in_word {
                    words.push(std::mem::take(&mut word));
                    in_word = false;
                }
            }
            '\'' => {
                in_word = true;
                for q in chars.by_ref() {
                    if q == '\'' {
                        break;
                    }
                    word.push(q);
                }
            }
            '"' => {
                in_word = true;
                while let Some(q) = chars.next() {
                    match q {
                        '"' => break,
                        '\\' => word.extend(chars.next()),
                        _ => word.push(q),
                    }
                }
            }
            '\\' => {
                in_word = true;
                word.extend(chars.next());
            }
            _ => {
                in_word = true;
                word.push(c);
            }
        }
    }
    if in_word {
        words.push(word);
    }
    words
}

/// The words of one command value. Argv items stay whole. A shell command string is split
/// into shell words; with `shell=True` and a list, only its first item is the shell command.
fn command_words(value: &CmdValue, mode: ArgMode, out: &mut Vec<String>) {
    let mut texts = Vec::new();
    match (value, mode) {
        (CmdValue::List(items), ArgMode::Shell) => {
            if let Some((first, rest)) = items.split_first() {
                command_words(first, ArgMode::Shell, out);
                rest.iter().for_each(|v| v.texts(out));
            }
            return;
        }
        _ => value.texts(&mut texts),
    }
    for text in texts {
        match mode {
            ArgMode::Shell => out.extend(shell_words(&text)),
            ArgMode::Argv => out.push(text),
        }
    }
}

/// Repository production files that a subprocess call in the formal test executes or passes
/// as an argument. Only the executable and argv of the call count; options such as `cwd`,
/// `env` or `current_dir` and unrelated string literals in the file never bind.
pub(super) fn resolve_subprocess_production_targets(
    file_path: &str,
    lexed: &LexedSource,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    let mut prod = BTreeSet::new();
    let base_dir = posix_dirname(file_path);
    let mut try_candidate = |raw: &str| {
        let cleaned = raw
            .trim_matches(|c| c == '"' || c == '\'')
            .replace('\\', "/");
        // Absolute paths name files outside the repository checkout.
        if cleaned.is_empty()
            || cleaned.starts_with('/')
            || cleaned.contains('\0')
            || cleaned.contains("://")
        {
            return;
        }
        let mut candidates = vec![normalize_posix_path(&cleaned)];
        if !base_dir.is_empty() && base_dir != "." {
            candidates.push(normalize_posix_path(&format!("{base_dir}/{cleaned}")));
        }
        for cand in candidates {
            if is_canonical_repo_path(&cand)
                && repo_set.contains(&cand)
                && is_production_code_file(&cand)
            {
                prod.insert(cand);
            }
        }
    };
    let mut words = Vec::new();
    for (value, mode) in subprocess_command_values(lexed, detect_language(file_path)) {
        command_words(&value, mode, &mut words);
    }
    for word in words {
        try_candidate(&word);
    }
    prod.into_iter().collect()
}

/// Byte offset just past the body of a Python block whose header starts at `header_start`
/// and ends at `header_end`: the start of the first later line indented no deeper than the
/// header line.
fn python_block_end(code: &str, header_start: usize, header_end: usize) -> usize {
    let line_start = code[..header_start].rfind('\n').map_or(0, |i| i + 1);
    let line_end = code[line_start..]
        .find('\n')
        .map_or(code.len(), |i| line_start + i);
    let indent = line_indent(&code[line_start..line_end]);
    let mut pos = code[header_end..]
        .find('\n')
        .map_or(code.len(), |i| header_end + i + 1);
    while pos < code.len() {
        let end = code[pos..].find('\n').map_or(code.len(), |i| pos + i);
        let line = &code[pos..end];
        if !line.trim().is_empty() && line_indent(line) <= indent {
            return pos;
        }
        pos = end + 1;
    }
    code.len()
}

/// Byte offset of the innermost bracket that is still open at byte `pos`.
fn enclosing_open(code: &str, pos: usize) -> Option<usize> {
    let bytes = code.as_bytes();
    let mut depth = 0usize;
    for i in (0..pos).rev() {
        match bytes[i] {
            b')' | b']' | b'}' => depth += 1,
            b'(' | b'[' | b'{' => {
                if depth == 0 {
                    return Some(i);
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    None
}

/// Byte offset just past the `{ ... }` block that opens at the first `{` at or after `from`
/// outside parentheses, or `None` when a `;` comes first (a declaration with no body).
fn block_after(code: &str, from: usize) -> Option<(usize, usize)> {
    let bytes = code.as_bytes();
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate().skip(from) {
        match b {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.checked_sub(1)?,
            b'{' if depth == 0 => return Some((i, matching_close(code, i))),
            b';' if depth == 0 => return None,
            _ => {}
        }
    }
    None
}

/// Byte offset where the body that starts at or after `from` ends: a `{ ... }` block, or one
/// expression.
fn body_end(code: &str, from: usize) -> usize {
    let start = skip_ascii_ws(code.as_bytes(), from);
    if code.as_bytes().get(start) == Some(&b'{') {
        matching_close(code, start)
    } else {
        expression_end(code, start)
    }
}

fn python_unknown_bindings(
    ev: &CmdEvaluator<'_>,
    name: &str,
    at: usize,
    note: &mut dyn FnMut(usize),
) {
    static DEF_RE: OnceLock<Regex> = OnceLock::new();
    static LAMBDA_RE: OnceLock<Regex> = OnceLock::new();
    static FOR_RE: OnceLock<Regex> = OnceLock::new();
    static AS_RE: OnceLock<Regex> = OnceLock::new();
    let code = ev.code;
    let def_re = DEF_RE.get_or_init(|| {
        Regex::new(r"(?m)^[ \t]*(?:async[ \t]+)?def[ \t]+[A-Za-z_]\w*[ \t]*\(").expect("re")
    });
    for m in def_re.find_iter(&code[..at]) {
        let open = m.end() - 1;
        let Some(close) = find_matching_close(code, open) else {
            continue;
        };
        if close <= at
            && contains_ident(&code[open + 1..close - 1], name)
            && at < python_block_end(code, m.start(), close)
        {
            note(m.start());
        }
    }
    let lambda_re = LAMBDA_RE.get_or_init(|| Regex::new(r"\blambda\b([^:\n]*):").expect("re"));
    for cap in lambda_re.captures_iter(&code[..at]) {
        let whole = cap.get(0).expect("match");
        if contains_ident(&cap[1], name) && at < expression_end(code, whole.end()) {
            note(whole.start());
        }
    }
    let for_re = FOR_RE.get_or_init(|| Regex::new(r"\bfor\s+([^\n]+?)\s+in\b").expect("re"));
    for cap in for_re.captures_iter(code) {
        let whole = cap.get(0).expect("match");
        if !contains_ident(&cap[1], name) {
            continue;
        }
        let line_start = code[..whole.start()].rfind('\n').map_or(0, |i| i + 1);
        let prefix = code[line_start..whole.start()].trim();
        if prefix.is_empty() || prefix == "async" {
            // A `for` statement binds its targets in the enclosing scope.
            if whole.start() < at && ev.in_scope(whole.start(), at) {
                note(whole.start());
            }
        } else if let Some(open) = enclosing_open(code, whole.start()) {
            // A comprehension binds its targets inside its own brackets only.
            if open < at && at < matching_close(code, open) {
                note(open);
            }
        }
    }
    let as_re = AS_RE.get_or_init(|| Regex::new(r"\bas\s+([A-Za-z_]\w*)\b").expect("re"));
    for cap in as_re.captures_iter(&code[..at]) {
        let whole = cap.get(0).expect("match");
        if &cap[1] == name && ev.in_scope(whole.start(), at) {
            note(whole.start());
        }
    }
}

fn rust_unknown_bindings(
    ev: &CmdEvaluator<'_>,
    name: &str,
    at: usize,
    note: &mut dyn FnMut(usize),
) {
    static FN_RE: OnceLock<Regex> = OnceLock::new();
    static CLOSURE_RE: OnceLock<Regex> = OnceLock::new();
    static FOR_RE: OnceLock<Regex> = OnceLock::new();
    static IF_LET_RE: OnceLock<Regex> = OnceLock::new();
    static LET_RE: OnceLock<Regex> = OnceLock::new();
    let code = ev.code;
    let fn_re = FN_RE.get_or_init(|| Regex::new(r"\bfn\s+[A-Za-z_]\w*[^(;{]*\(").expect("re"));
    for m in fn_re.find_iter(&code[..at]) {
        let open = m.end() - 1;
        let close = matching_close(code, open);
        if close > at || !contains_ident(&code[open..close], name) {
            continue;
        }
        if let Some((_, end)) = block_after(code, close) {
            if at < end {
                note(m.start());
            }
        }
    }
    let closure_re = CLOSURE_RE.get_or_init(|| Regex::new(r"\|([^|\n]*)\|").expect("re"));
    for cap in closure_re.captures_iter(&code[..at]) {
        let whole = cap.get(0).expect("match");
        let before = code[..whole.start()].trim_end();
        let starts_closure = before.is_empty()
            || before.ends_with(['(', ',', '=', '{', ';', ':', '>', '['])
            || before.ends_with("move")
            || before.ends_with("return");
        if !starts_closure || !contains_ident(&cap[1], name) {
            continue;
        }
        let after = skip_ascii_ws(code.as_bytes(), whole.end());
        let end = if code[after..].starts_with("->") {
            block_after(code, after).map_or(code.len(), |(_, end)| end)
        } else {
            body_end(code, after)
        };
        if at < end {
            note(whole.start());
        }
    }
    let for_re = FOR_RE.get_or_init(|| Regex::new(r"\bfor\s+([^\n]+?)\s+in\b").expect("re"));
    let if_let_re = IF_LET_RE
        .get_or_init(|| Regex::new(r"\b(?:if|while)\s+let\s+([^\n]+?)\s*=[^=]").expect("re"));
    for re in [for_re, if_let_re] {
        for cap in re.captures_iter(&code[..at]) {
            let whole = cap.get(0).expect("match");
            if !contains_ident(&cap[1], name) {
                continue;
            }
            if let Some((brace, end)) = block_after(code, whole.end()) {
                if brace < at && at < end {
                    note(whole.start());
                }
            }
        }
    }
    let let_re = LET_RE.get_or_init(|| Regex::new(r"\blet\s+([^=;]+?)\s*=[^=]").expect("re"));
    for cap in let_re.captures_iter(&code[..at]) {
        let whole = cap.get(0).expect("match");
        let pat = cap[1].trim_start_matches("mut ").trim();
        let head = pat.split(['(', '{', '[']).next().unwrap_or("");
        let destructuring = pat.len() != head.len() && !head.contains(':');
        if destructuring
            && contains_ident(pat, name)
            && expression_end(code, whole.end() - 1) <= at
            && ev.in_scope(whole.start(), at)
        {
            note(whole.start());
        }
    }
}

fn js_unknown_bindings(ev: &CmdEvaluator<'_>, name: &str, at: usize, note: &mut dyn FnMut(usize)) {
    static HEADER_RE: OnceLock<Regex> = OnceLock::new();
    static ARROW_RE: OnceLock<Regex> = OnceLock::new();
    static DESTRUCT_RE: OnceLock<Regex> = OnceLock::new();
    const NOT_BINDING: &[&str] = &[
        "if",
        "while",
        "switch",
        "with",
        "return",
        "typeof",
        "new",
        "await",
        "yield",
        "delete",
        "void",
        "in",
        "of",
        "instanceof",
    ];
    let code = ev.code;
    let bytes = code.as_bytes();
    let header_re = HEADER_RE.get_or_init(|| Regex::new(r"([A-Za-z_$][\w$]*)\s*\(").expect("re"));
    for cap in header_re.captures_iter(&code[..at]) {
        let whole = cap.get(0).expect("match");
        let keyword = &cap[1];
        if NOT_BINDING.contains(&keyword) {
            continue;
        }
        let open = whole.end() - 1;
        let Some(close) = find_matching_close(code, open).filter(|&c| c <= at) else {
            continue;
        };
        let params = &code[open + 1..close - 1];
        let next = skip_ascii_ws(bytes, close);
        if keyword == "for" {
            let init = split_top_level(params, b';')[0];
            let pattern = [" of ", " in ", "="]
                .iter()
                .fold(init, |p, sep| p.split(sep).next().unwrap_or(p));
            if contains_ident(pattern, name) && at < body_end(code, close) {
                note(whole.start());
            }
            continue;
        }
        let body = match bytes.get(next) {
            Some(b'{') => Some(next),
            // A TypeScript return type comes between the parameters and the body.
            Some(b':') => block_after(code, next).map(|(brace, _)| brace),
            _ => None,
        };
        if let Some(brace) = body {
            if contains_ident(params, name) && at < matching_close(code, brace) {
                note(whole.start());
            }
        }
    }
    let arrow_re = ARROW_RE.get_or_init(|| Regex::new(r"=>").expect("re"));
    for m in arrow_re.find_iter(&code[..at]) {
        let before = code[..m.start()].trim_end();
        let (params, params_start) = if before.ends_with(')') {
            match matching_open(code, before.len() - 1) {
                Some(open) => (&code[open..before.len()], open),
                None => continue,
            }
        } else {
            let start = before
                .char_indices()
                .rev()
                .find(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_' || c == '$'))
                .map_or(0, |(i, c)| i + c.len_utf8());
            (&before[start..], start)
        };
        if contains_ident(params, name) && at < body_end(code, m.end()) {
            note(params_start);
        }
    }
    let destruct_re = DESTRUCT_RE
        .get_or_init(|| Regex::new(r"\b(?:const|let|var)\s+([\[{][^=]*)=[^=>]").expect("re"));
    for cap in destruct_re.captures_iter(&code[..at]) {
        let whole = cap.get(0).expect("match");
        if contains_ident(&cap[1], name)
            && expression_end(code, whole.end() - 1) <= at
            && ev.in_scope(whole.start(), at)
        {
            note(whole.start());
        }
    }
}

fn go_unknown_bindings(code: &str, name: &str, at: usize, note: &mut dyn FnMut(usize)) {
    static FUNC_RE: OnceLock<Regex> = OnceLock::new();
    let func_re = FUNC_RE.get_or_init(|| Regex::new(r"\bfunc\b").expect("re"));
    for m in func_re.find_iter(&code[..at]) {
        let bytes = code.as_bytes();
        let mut depth = 0usize;
        let mut brace = None;
        for (i, &b) in bytes.iter().enumerate().skip(m.end()) {
            match b {
                b'(' | b'[' => depth += 1,
                b')' | b']' => depth = depth.saturating_sub(1),
                b'{' if depth == 0 => {
                    brace = Some(i);
                    break;
                }
                b'\n' if depth == 0 => break,
                _ => {}
            }
        }
        let Some(brace) = brace else { continue };
        if brace < at
            && contains_ident(&code[m.end()..brace], name)
            && at < matching_close(code, brace)
        {
            note(m.start());
        }
    }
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
        offset = abs + haystack[abs..].chars().next().map_or(1, char::len_utf8);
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

/// One Cargo package in the repository.
struct RustCrate {
    /// Library crate name as other crates import it (hyphens as underscores).
    name: String,
    /// Repo-relative package directory (`""` for the repository root).
    root: String,
    /// Repo-relative library root file: `[lib].path`, or `src/lib.rs` by default.
    lib_file: String,
    /// `[package] name` as dependency tables name it.
    package: String,
    /// Path dependencies of every kind. Registry and git dependencies are never workspace
    /// packages, even when they share a workspace package's name.
    deps: Vec<RustPathDep>,
}

/// One `path =` dependency, given directly or inherited from `[workspace.dependencies]`.
struct RustPathDep {
    /// Name of the dependency in code (its key, hyphens as underscores).
    code_name: String,
    /// Package name the dependency asks for.
    package: String,
    /// Whether `package =` renames it, so code names it by its key.
    renamed: bool,
    /// Repo-relative directory of the dependency package.
    dir: String,
}

impl RustCrate {
    fn in_package(&self, rel: &str) -> String {
        if self.root.is_empty() {
            normalize_posix_path(rel)
        } else {
            normalize_posix_path(&format!("{}/{rel}", self.root))
        }
    }
}

fn read_cargo_manifest(real_root: &Path, manifest: &str) -> Option<toml::Table> {
    read_safe_utf8(real_root, manifest, DEFAULT_MAX_FILE_BYTES)?
        .parse::<toml::Table>()
        .ok()
}

/// Every `path =` entry of the `[*dependencies]` tables of the manifest in repo directory
/// `root`, also under `[target.*]`. A `workspace = true` entry takes its `path =` (relative to
/// the repository root) and `package =` rename from `[workspace.dependencies]`.
fn manifest_deps(
    manifest: &toml::Table,
    root: &str,
    workspace_deps: Option<&toml::Table>,
) -> Vec<RustPathDep> {
    const KINDS: [&str; 3] = ["dependencies", "dev-dependencies", "build-dependencies"];
    let mut tables: Vec<&toml::Table> = KINDS
        .iter()
        .filter_map(|k| manifest.get(*k).and_then(toml::Value::as_table))
        .collect();
    if let Some(targets) = manifest.get("target").and_then(toml::Value::as_table) {
        for target in targets.values().filter_map(toml::Value::as_table) {
            tables.extend(
                KINDS
                    .iter()
                    .filter_map(|k| target.get(*k).and_then(toml::Value::as_table)),
            );
        }
    }
    let mut deps = Vec::new();
    for table in tables {
        for (key, spec) in table {
            let inherited = spec
                .get("workspace")
                .and_then(toml::Value::as_bool)
                .unwrap_or(false);
            let ws_spec = inherited
                .then(|| workspace_deps.and_then(|ws| ws.get(key)))
                .flatten();
            let renamed = spec
                .get("package")
                .or_else(|| ws_spec.and_then(|ws| ws.get("package")))
                .and_then(toml::Value::as_str);
            let (path, base) = match ws_spec {
                Some(ws) => (ws.get("path"), ""),
                None => (spec.get("path"), root),
            };
            let Some(path) = path.and_then(toml::Value::as_str) else {
                continue;
            };
            let path = path.trim().replace('\\', "/");
            if path.starts_with('/') {
                continue;
            }
            let dir = if base.is_empty() {
                normalize_posix_path(&path)
            } else {
                normalize_posix_path(&format!("{base}/{path}"))
            };
            deps.push(RustPathDep {
                code_name: key.replace('-', "_"),
                package: renamed.unwrap_or(key).to_string(),
                renamed: renamed.is_some(),
                dir,
            });
        }
    }
    deps
}

fn manifest_crate(
    manifest: &toml::Table,
    root: &str,
    workspace_deps: Option<&toml::Table>,
) -> Option<RustCrate> {
    let lib = manifest.get("lib");
    let lib_name = lib
        .and_then(|lib| lib.get("name"))
        .and_then(toml::Value::as_str);
    let package_name = manifest
        .get("package")
        .and_then(|pkg| pkg.get("name"))
        .and_then(toml::Value::as_str);
    let lib_path = lib
        .and_then(|lib| lib.get("path"))
        .and_then(toml::Value::as_str)
        .map(|p| p.trim().replace('\\', "/"))
        .unwrap_or_else(|| "src/lib.rs".to_string());
    let name = lib_name.or(package_name)?.replace('-', "_");
    let mut krate = RustCrate {
        name,
        root: root.to_string(),
        lib_file: String::new(),
        package: package_name.unwrap_or_default().to_string(),
        deps: manifest_deps(manifest, root, workspace_deps),
    };
    krate.lib_file = krate.in_package(&lib_path);
    is_canonical_repo_path(&krate.lib_file).then_some(krate)
}

/// Matches one path segment against a Cargo workspace glob segment (`*` and `?` wildcards).
fn glob_segment_matches(pattern: &[u8], text: &[u8]) -> bool {
    match (pattern.first(), text.first()) {
        (None, None) => true,
        (Some(b'*'), _) => {
            glob_segment_matches(&pattern[1..], text)
                || (!text.is_empty() && glob_segment_matches(pattern, &text[1..]))
        }
        (Some(b'?'), Some(_)) => glob_segment_matches(&pattern[1..], &text[1..]),
        (Some(p), Some(t)) if p == t => glob_segment_matches(&pattern[1..], &text[1..]),
        _ => false,
    }
}

fn workspace_glob_matches(pattern: &str, dir: &str) -> bool {
    let pattern = pattern
        .trim()
        .trim_start_matches("./")
        .trim_end_matches('/');
    let pat_segs: Vec<&str> = pattern.split('/').collect();
    let dir_segs: Vec<&str> = dir.split('/').collect();
    pat_segs.len() == dir_segs.len()
        && pat_segs
            .iter()
            .zip(&dir_segs)
            .all(|(p, d)| glob_segment_matches(p.as_bytes(), d.as_bytes()))
}

/// The root package plus every `[workspace] members` package whose `Cargo.toml` is in the repo.
fn rust_workspace_crates(real_root: &Path, repo_set: &HashSet<String>) -> Vec<RustCrate> {
    let Some(root_manifest) = read_cargo_manifest(real_root, "Cargo.toml") else {
        return Vec::new();
    };
    let workspace = root_manifest.get("workspace");
    let workspace_deps = workspace
        .and_then(|ws| ws.get("dependencies"))
        .and_then(toml::Value::as_table);
    let mut crates: Vec<RustCrate> = manifest_crate(&root_manifest, "", workspace_deps)
        .into_iter()
        .collect();
    let patterns = |key: &str| -> Vec<&str> {
        workspace
            .and_then(|ws| ws.get(key))
            .and_then(toml::Value::as_array)
            .map(|items| items.iter().filter_map(toml::Value::as_str).collect())
            .unwrap_or_default()
    };
    let members = patterns("members");
    let excludes = patterns("exclude");
    let mut manifests: Vec<&String> = repo_set
        .iter()
        .filter(|f| f.ends_with("/Cargo.toml"))
        .collect();
    manifests.sort();
    for manifest_path in manifests {
        let dir = posix_dirname(manifest_path);
        if members.iter().any(|m| workspace_glob_matches(m, dir))
            && !excludes.iter().any(|m| workspace_glob_matches(m, dir))
        {
            if let Some(krate) = read_cargo_manifest(real_root, manifest_path)
                .and_then(|manifest| manifest_crate(&manifest, dir, workspace_deps))
            {
                crates.push(krate);
            }
        }
    }
    crates
}

/// First production file among `{dir}/{module}.rs`, `{dir}/{module}/mod.rs` and `fallback`.
fn rust_module_target(
    dir: &str,
    module: Option<&str>,
    fallback: Option<&str>,
    repo_set: &HashSet<String>,
) -> Option<String> {
    let prefix = if dir.is_empty() || dir == "." {
        String::new()
    } else {
        format!("{dir}/")
    };
    module
        .map(|m| vec![format!("{prefix}{m}.rs"), format!("{prefix}{m}/mod.rs")])
        .unwrap_or_default()
        .into_iter()
        .chain(fallback.map(str::to_string))
        .find(|cand| repo_set.contains(cand) && is_production_code_file(cand))
}

/// Where `crate::` paths and `mod x;` items in `file_path` resolve: the module directory and
/// root file of the library or `src/` binary target that compiles the file. `None` for files
/// outside those targets (`tests/`, `benches/`, `examples/`, `build.rs`): each such file is its
/// own crate, so `crate::` there never names the package's library.
fn rust_target_of_file(krate: &RustCrate, file_path: &str) -> Option<(String, String)> {
    let own_crate_dirs = ["tests", "benches", "examples"].map(|d| krate.in_package(d));
    if file_path == krate.in_package("build.rs")
        || own_crate_dirs
            .iter()
            .any(|d| file_path.starts_with(&format!("{d}/")))
    {
        return None;
    }
    let lib_dir = posix_dirname(&krate.lib_file);
    let lib_dir = if lib_dir == "." { "" } else { lib_dir };
    let under = |dir: &str| dir.is_empty() || file_path.starts_with(&format!("{dir}/"));
    if under(lib_dir) && (!lib_dir.is_empty() || file_path == krate.lib_file) {
        return Some((lib_dir.to_string(), krate.lib_file.clone()));
    }
    let src_dir = krate.in_package("src");
    if under(&src_dir) {
        let main = format!("{src_dir}/main.rs");
        return Some((src_dir, main));
    }
    None
}

/// Directory that holds the child modules declared with `mod x;` inside `file_path`.
fn rust_child_module_dir(file_path: &str, crate_root_file: &str) -> String {
    let dir = posix_dirname(file_path);
    let dir = if dir == "." { "" } else { dir };
    let file_name = file_path.rsplit('/').next().unwrap_or(file_path);
    if file_path == crate_root_file || matches!(file_name, "lib.rs" | "main.rs" | "mod.rs") {
        dir.to_string()
    } else {
        let stem = file_name.strip_suffix(".rs").unwrap_or(file_name);
        if dir.is_empty() {
            stem.to_string()
        } else {
            format!("{dir}/{stem}")
        }
    }
}

pub(super) fn resolve_rust_production_imports(
    real_root: &Path,
    file_path: &str,
    lexed: &LexedSource,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    static PATH_RE: OnceLock<Regex> = OnceLock::new();
    static BARE_RE: OnceLock<Regex> = OnceLock::new();
    static MOD_RE: OnceLock<Regex> = OnceLock::new();
    static LOCAL_MOD_RE: OnceLock<Regex> = OnceLock::new();
    let crates = rust_workspace_crates(real_root, repo_set);
    let owning_crate = crates
        .iter()
        .filter(|k| k.root.is_empty() || file_path.starts_with(&format!("{}/", k.root)))
        .max_by_key(|k| k.root.len());
    let own_target = owning_crate.and_then(|k| rust_target_of_file(k, file_path));
    let mod_re = MOD_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^\w:.])mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;").expect("re")
    });
    let local_mod_re = LOCAL_MOD_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^\w:.])mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*[;{]").expect("re")
    });
    // A module declared in this file shadows any crate of the same name.
    let local_mods: HashSet<&str> = local_mod_re
        .captures_iter(&lexed.code_only)
        .map(|cap| cap.get(1).expect("name").as_str())
        .collect();
    // Workspace crates this file can name: its own package's library, and the packages its
    // manifest depends on, by the name each dependency has in code.
    let extern_crate = |name: &str| -> Option<&RustCrate> {
        let own = owning_crate?;
        if own.name == name && own.lib_file != file_path {
            return Some(own);
        }
        own.deps.iter().find_map(|dep| {
            let target = crates.iter().find(|k| {
                k.root == dep.dir && k.package.replace('-', "_") == dep.package.replace('-', "_")
            })?;
            let code_name = if dep.renamed {
                &dep.code_name
            } else {
                &target.name
            };
            (code_name == name).then_some(target)
        })
    };
    // (module directory, root file) that a crate name refers to from this file.
    let crate_named = |name: &str| -> Option<(String, String)> {
        if name == "crate" {
            return own_target.clone();
        }
        if local_mods.contains(name) {
            return None;
        }
        let krate = extern_crate(name)?;
        let lib_dir = posix_dirname(&krate.lib_file);
        let lib_dir = if lib_dir == "." { "" } else { lib_dir };
        Some((lib_dir.to_string(), krate.lib_file.clone()))
    };
    // A `krate::m` path names the file of module `m` only when the crate root declares
    // `mod m;`; any other name is an item of the root file itself.
    let mut declared: std::collections::HashMap<String, HashSet<String>> =
        std::collections::HashMap::new();
    let mut declared_module = |root_file: &str, module: &str| -> bool {
        declared
            .entry(root_file.to_string())
            .or_insert_with(|| {
                let text = if root_file == file_path {
                    Some(lexed.code_only.clone())
                } else {
                    read_safe_utf8(real_root, root_file, DEFAULT_MAX_FILE_BYTES)
                        .map(|raw| lex_c_style_source(&raw, true, false).code_only)
                };
                text.map(|code| {
                    mod_re
                        .captures_iter(&code)
                        .map(|cap| cap[1].to_string())
                        .collect()
                })
                .unwrap_or_default()
            })
            .contains(module)
    };

    let mut prod = BTreeSet::new();
    let path_re = PATH_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^:\w])(?:::)?([A-Za-z_][A-Za-z0-9_]*)::([A-Za-z_][A-Za-z0-9_]*)?")
            .expect("re")
    });
    for cap in path_re.captures_iter(&lexed.code_only) {
        if let Some((dir, root_file)) = crate_named(&cap[1]) {
            let module = cap
                .get(2)
                .map(|m| m.as_str())
                .filter(|m| declared_module(&root_file, m));
            prod.extend(rust_module_target(&dir, module, Some(&root_file), repo_set));
        }
    }
    let bare_re = BARE_RE.get_or_init(|| {
        Regex::new(r"\b(?:use|extern\s+crate)\s+(?:::)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:;|\bas\b)")
            .expect("re")
    });
    for cap in bare_re.captures_iter(&lexed.code_only) {
        if let Some((dir, root_file)) = crate_named(&cap[1]) {
            prod.extend(rust_module_target(&dir, None, Some(&root_file), repo_set));
        }
    }
    if let Some((_, root_file)) = &own_target {
        let child_dir = rust_child_module_dir(file_path, root_file);
        for cap in mod_re.captures_iter(&lexed.code_only) {
            prod.extend(rust_module_target(
                &child_dir,
                Some(&cap[1]),
                None,
                repo_set,
            ));
        }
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

    fn subprocess_targets(file_path: &str, source: &str) -> Vec<String> {
        let repo_set = HashSet::from([
            "src/calc/core.py".to_string(),
            "tests/test_formal_cli.py".to_string(),
        ]);
        let lexed = match detect_language(file_path) {
            "python" => lex_python_source(source),
            lang => lex_c_style_source(source, lang == "rust", lang == "go"),
        };
        resolve_subprocess_production_targets(file_path, &lexed, &repo_set)
    }

    fn assert_binds(file_path: &str, source: &str) {
        assert_eq!(
            subprocess_targets(file_path, source),
            ["src/calc/core.py"],
            "{file_path}:\n{source}"
        );
    }

    fn assert_unbound(file_path: &str, source: &str) {
        assert!(
            subprocess_targets(file_path, source).is_empty(),
            "{file_path}:\n{source}"
        );
    }

    #[test]
    fn rust_raw_strings_and_go_backtick_strings_bind_subprocess_paths() {
        assert_binds(
            "tests/core_formal.rs",
            "fn t() { Command::new(\"python3\").arg(r\"src/calc/core.py\").status(); }\n",
        );
        assert_binds(
            "tests/core_formal.rs",
            "fn t() { Command::new(\"python3\").args([r#\"src/calc/core.py\"#]).status(); }\n",
        );
        assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let script = r##\"src/calc/core.py\"##;\n    Command::new(\"python3\").arg(script).status();\n}\n",
        );
        assert_binds(
            "core_formal_test.go",
            "func TestCore(t *testing.T) {\n\texec.Command(\"python3\", `src/calc/core.py`).Run()\n}\n",
        );
        assert_binds(
            "core_formal_test.go",
            "func TestCore(t *testing.T) {\n\targs := []string{`src/calc/core.py`}\n\texec.CommandContext(ctx, \"python3\", args...).Run()\n}\n",
        );
        // A raw string that spans lines is still one literal, not code.
        let lexed = lex_c_style_source("let s = r#\"a\n\"b\"#; x", true, false);
        assert_eq!(lexed.strings, ["a\n\"b"]);
    }

    #[test]
    fn subprocess_options_and_unrelated_literals_never_bind() {
        assert_unbound(
            "tests/test_formal_opts.py",
            "import subprocess\nsubprocess.run(['echo', 'ok'], cwd='src/calc/core.py', env={'P': 'src/calc/core.py'}, stdin=open('src/calc/core.py'))\n",
        );
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    Command::new(\"echo\").env(\"P\", \"src/calc/core.py\").current_dir(\"src/calc/core.py\").arg(\"ok\").status().expect(\"src/calc/core.py\");\n}\n",
        );
        assert_unbound(
            "tests/core.formal.test.mjs",
            "import { spawnSync, execSync } from 'node:child_process';\nspawnSync('echo', ['ok'], { cwd: 'src/calc/core.py', env: { P: 'src/calc/core.py' } });\nexecSync('echo ok', { cwd: 'src/calc/core.py' });\n",
        );
        assert_unbound(
            "core_formal_test.go",
            "func TestCore(t *testing.T) {\n\tcmd := exec.Command(\"echo\", \"ok\")\n\tcmd.Dir = \"src/calc/core.py\"\n\tcmd.Run()\n}\n",
        );
        // The same literals as the command do bind.
        assert_binds(
            "tests/test_formal_opts.py",
            "import subprocess\nsubprocess.run(args=['python3', 'src/calc/core.py'], cwd='.')\n",
        );
        assert_binds(
            "tests/core.formal.test.mjs",
            "const { spawnSync } = require('child_process');\nspawnSync('python3', ['src/calc/core.py'], { cwd: '.' });\n",
        );
    }

    #[test]
    fn subprocess_variables_use_only_the_definition_in_scope_before_the_call() {
        // A later assignment does not change what the call ran.
        assert_unbound(
            "tests/test_formal_later.py",
            "import subprocess\nCMD = ['echo', 'ok']\nsubprocess.run(CMD)\nCMD = ['python3', 'src/calc/core.py']\n",
        );
        // A definition in another function is not visible.
        assert_unbound(
            "tests/test_formal_scope.py",
            "import subprocess\ndef helper():\n    cmd = ['python3', 'src/calc/core.py']\n    return cmd\n\ndef test_x():\n    subprocess.run(cmd)\n",
        );
        // Module-level and same-function definitions are visible, also past an `if` block.
        assert_binds(
            "tests/test_formal_scope.py",
            "import subprocess\ndef test_x():\n    if True:\n        cmd = ['python3', 'src/calc/core.py']\n    subprocess.run(cmd)\n",
        );
        // Rust shadowing: the nearest earlier `let` wins, and it may use the shadowed value.
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"src/calc/core.py\";\n    let script = \"README.md\";\n    Command::new(\"python3\").arg(script).status();\n}\n",
        );
        assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"src/calc\";\n    let script = Path::new(script).join(\"core.py\");\n    Command::new(\"python3\").arg(&script).status();\n}\n",
        );
        // A `let` inside a closed block is out of scope at the call.
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"README.md\";\n    {\n        let script = \"src/calc/core.py\";\n    }\n    Command::new(\"python3\").arg(script).status();\n}\n",
        );
        // A keyword argument is not an assignment.
        assert_unbound(
            "tests/test_formal_kw.py",
            "import subprocess\nrun(cmd='src/calc/core.py')\nsubprocess.run(cmd)\n",
        );
    }

    #[test]
    fn subprocess_paths_join_only_inside_one_path_expression() {
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() { Command::new(\"python3\").arg(\"src\").arg(\"calc/core.py\").status(); }\n",
        );
        assert_unbound(
            "tests/test_formal_split.py",
            "import subprocess\nsubprocess.run(['python3', 'src', 'calc', 'core.py'])\n",
        );
        assert_unbound(
            "tests/core.formal.test.mjs",
            "import { execFileSync } from 'child_process';\nexecFileSync('src', ['calc/core.py']);\n",
        );
        assert_unbound(
            "core_formal_test.go",
            "func TestCore(t *testing.T) {\n\texec.Command(\"src/calc\", \"core.py\").Run()\n}\n",
        );
        for (file, source) in [
            (
                "tests/test_formal_join.py",
                "import os, subprocess\nsubprocess.run(['python3', os.path.join(os.path.dirname(__file__), '..', 'src', 'calc', 'core.py')])\n",
            ),
            (
                "tests/test_formal_join.py",
                "import subprocess, sys\nfrom pathlib import Path\nROOT = Path(__file__).resolve().parent.parent\nsubprocess.run([sys.executable, str(ROOT / 'src' / 'calc' / 'core.py')])\n",
            ),
            (
                "tests/test_formal_join.py",
                "import subprocess\nsubprocess.run('python3 ' 'src/calc/core.py', shell=True)\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst script = path.join(__dirname, '..', 'src', 'calc', 'core.py');\nexecFileSync('python3', [script]);\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import * as cp from 'child_process';\ncp.execFileSync('python3', ['src/calc/' + 'core.py']);\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() { Command::new(\"python3\").arg(PathBuf::from(\"src\").join(\"calc\").join(\"core.py\")).status(); }\n",
            ),
            (
                "core_formal_test.go",
                "func TestCore(t *testing.T) {\n\texec.Command(\"python3\", filepath.Join(\"src\", \"calc\", \"core.py\")).Run()\n}\n",
            ),
        ] {
            assert_binds(file, source);
        }
        // An unknown segment after a known one is not skipped over.
        assert_unbound(
            "tests/test_formal_join.py",
            "import os, subprocess\nsubprocess.run(['python3', os.path.join('src', name, 'calc', 'core.py')])\n",
        );
    }

    #[test]
    fn non_ascii_identifiers_never_split_a_utf8_character() {
        // #1: stepping one byte past `é` used to panic in the middle of the character.
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() { Command::new(\"python3\").arg(café()).status(); }\n",
        );
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() { Command::new(\"python3\").arg(naïve.to_string()).arg(ü).status(); }\n",
        );
        assert_unbound(
            "tests/test_formal_utf8.py",
            "import subprocess\nsubprocess.run(['python3', café(), données])\n",
        );
        // A known argv item next to a non-ASCII call still binds.
        assert_binds(
            "tests/test_formal_utf8.py",
            "import subprocess\nsubprocess.run([café(), 'src/calc/core.py'])\n",
        );
        assert_binds(
            "tests/core.formal.test.mjs",
            "import { spawnSync } from 'child_process';\nspawnSync('python3', ['src/calc/core.py', ñandú()]);\n",
        );
    }

    #[test]
    fn parameters_and_loop_variables_shadow_outer_definitions() {
        // #2: a parameter, loop variable or pattern binding hides the outer `cmd`.
        for (file, source) in [
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\n\ndef test_x(cmd):\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\n\ndef test_x(\n    tmp_path,\n    cmd=None,\n):\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nrun = lambda cmd: subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nfor cmd in [['echo', 'ok']]:\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nout = [subprocess.run(cmd) for cmd in [['echo', 'ok']]]\n",
            ),
            (
                "tests/test_formal_param.py",
                "import subprocess\ncmd = ['python3', 'src/calc/core.py']\nwith open('x') as cmd:\n    subprocess.run(cmd)\n",
            ),
            (
                "tests/core_formal.rs",
                "const CMD: &str = \"src/calc/core.py\";\nfn run(CMD: &str) {\n    Command::new(\"python3\").arg(CMD).status();\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    let run = |cmd: &str| Command::new(\"python3\").arg(cmd).status();\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    for cmd in [\"README.md\"] {\n        Command::new(\"python3\").arg(cmd).status();\n    }\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    if let Some(cmd) = other() {\n        Command::new(\"python3\").arg(cmd).status();\n    }\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() {\n    let cmd = \"src/calc/core.py\";\n    let (a, cmd) = pair();\n    Command::new(\"python3\").arg(cmd).status();\n}\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst cmd = 'src/calc/core.py';\nfunction run(cmd) {\n  execFileSync('python3', [cmd]);\n}\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst cmd = 'src/calc/core.py';\nconst run = (cmd) => execFileSync('python3', [cmd]);\nconst run2 = cmd => execFileSync('python3', [cmd]);\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nconst cmd = 'src/calc/core.py';\nfor (const cmd of ['README.md']) {\n  execFileSync('python3', [cmd]);\n}\n",
            ),
            (
                "core_formal_test.go",
                "var cmd = \"src/calc/core.py\"\nfunc run(cmd string) {\n\texec.Command(\"python3\", cmd).Run()\n}\n",
            ),
        ] {
            assert_unbound(file, source);
        }
        // An assignment inside the function after the parameter still binds, and the outer
        // value is visible again once the loop or closure has ended.
        assert_binds(
            "tests/test_formal_param.py",
            "import subprocess\n\ndef test_x(cmd):\n    cmd = ['python3', 'src/calc/core.py']\n    subprocess.run(cmd)\n",
        );
        assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let cmd = \"src/calc/core.py\";\n    for cmd in [\"README.md\"] {\n        drop(cmd);\n    }\n    Command::new(\"python3\").arg(cmd).status();\n}\n",
        );
        assert_binds(
            "tests/test_formal_param.py",
            "import subprocess\ncmd = ['python3', 'src/calc/core.py']\n\ndef helper(cmd):\n    return cmd\n\ndef test_x():\n    subprocess.run(cmd)\n",
        );
    }

    #[test]
    fn js_calls_count_only_when_bound_to_child_process() {
        // #3a: a local function or method named like a `child_process` call never binds.
        for source in [
            "function spawn(cmd, args) {}\nspawn('python3', ['src/calc/core.py']);\n",
            "const execFileSync = (c, a) => a;\nexecFileSync('python3', ['src/calc/core.py']);\n",
            "import { spawn } from './stubs.mjs';\nspawn('python3', ['src/calc/core.py']);\n",
            "import { spawn } from 'child_process';\nrunner.spawn('python3', ['src/calc/core.py']);\n",
            "const cp = require('./fake_cp');\ncp.spawnSync('python3', ['src/calc/core.py']);\n",
            "import type { spawn } from 'child_process';\nspawn('python3', ['src/calc/core.py']);\n",
        ] {
            assert_unbound("tests/core.formal.test.mjs", source);
        }
        for source in [
            "import { spawn } from 'child_process';\nspawn('python3', ['src/calc/core.py']);\n",
            "import { spawnSync as run } from 'node:child_process';\nrun('python3', ['src/calc/core.py']);\n",
            "const { execFileSync: efs } = require('child_process');\nefs('python3', ['src/calc/core.py']);\n",
            "import * as cp from 'node:child_process';\ncp.spawn('python3', ['src/calc/core.py']);\n",
            "import child_process from 'child_process';\nchild_process.execFile('python3', ['src/calc/core.py']);\n",
            "const cp = require('child_process');\ncp.execSync('python3 src/calc/core.py');\n",
            "require('child_process').spawnSync('python3', ['src/calc/core.py']);\n",
        ] {
            assert_binds("tests/core.formal.test.mjs", source);
        }
    }

    #[test]
    fn rust_command_variables_collect_later_arg_calls() {
        // #3b: arguments added to a `Command` held in a variable count.
        assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    cmd.arg(\"src/calc/core.py\");\n    cmd.status();\n}\n",
        );
        assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = std::process::Command::new(\"python3\");\n    cmd.arg(\"-u\").args([\"src/calc/core.py\"]);\n    cmd.status();\n}\n",
        );
        assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let script = \"src/calc/core.py\";\n    let mut cmd: Command = Command::new(\"python3\");\n    cmd.args(&[script]);\n    cmd.status();\n}\n",
        );
        // Another variable, a new `let` of the same name, or a closed block does not count.
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    other.arg(\"src/calc/core.py\");\n    cmd.status();\n}\n",
        );
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"echo\");\n    cmd.status();\n    let mut cmd = Builder::new();\n    cmd.arg(\"src/calc/core.py\");\n}\n",
        );
        assert_unbound(
            "tests/core_formal.rs",
            "fn a() {\n    let mut cmd = Command::new(\"echo\");\n    cmd.status();\n}\nfn b(cmd: &mut Builder) {\n    cmd.arg(\"src/calc/core.py\");\n}\n",
        );
    }

    #[test]
    fn argv_items_are_whole_words_and_only_shell_strings_split() {
        // #4: one argv item is one path; it is never split at spaces.
        for (file, source) in [
            (
                "core_formal_test.go",
                "func TestCore(t *testing.T) {\n\texec.Command(\"echo\", \"note src/calc/core.py\").Run()\n}\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() { Command::new(\"echo\").arg(\"note src/calc/core.py\").status(); }\n",
            ),
            (
                "tests/core_formal.rs",
                "fn t() { Command::new(\"python3 src/calc/core.py\").status(); }\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run(['echo', 'note src/calc/core.py'])\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run('python3 src/calc/core.py')\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run(['echo ok', 'note src/calc/core.py'], shell=True)\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execFileSync } from 'child_process';\nexecFileSync('echo', ['note src/calc/core.py']);\n",
            ),
        ] {
            assert_unbound(file, source);
        }
        // Shell command strings are split into words.
        for (file, source) in [
            (
                "tests/test_formal_argv.py",
                "import os\nos.system('python3 src/calc/core.py --fast')\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run('python3 src/calc/core.py', shell=True)\n",
            ),
            (
                "tests/test_formal_argv.py",
                "import subprocess\nsubprocess.run(['python3 src/calc/core.py'], shell=True)\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execSync } from 'child_process';\nexecSync('python3 src/calc/core.py');\n",
            ),
        ] {
            assert_binds(file, source);
        }
    }

    #[test]
    fn rust_block_comments_nest() {
        // #5: the inner `*/` does not end the outer comment.
        let lexed = lex_c_style_source("a /* x /* y */ z */ b", true, false);
        assert!(lexed.code_only.ends_with(" b"), "{:?}", lexed.code_only);
        assert!(!lexed.code_only.contains('z'), "{:?}", lexed.code_only);
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    /* old /* note */\n    Command::new(\"python3\").arg(\"src/calc/core.py\").status();\n    */\n}\n",
        );
        // JavaScript and Go block comments do not nest.
        let js = lex_c_style_source("a /* x /* y */ z */ b", false, false);
        assert!(js.code_only.contains('z'), "{:?}", js.code_only);
    }

    #[test]
    fn non_ascii_input_at_any_position_never_panics() {
        // A JS arrow parameter that ends in a multi-byte character.
        assert_binds(
            "tests/core.formal.test.mjs",
            "import { spawnSync } from 'child_process';\nconst f = café => spawnSync('python3', ['src/calc/core.py']);\n",
        );
        assert_binds(
            "tests/core.formal.test.mjs",
            "import { spawnSync } from 'child_process';\nconst f = (x, café) => spawnSync('python3', ['src/calc/core.py']);\n",
        );
        // An unfinished call at the end of the file, right after a multi-byte character.
        for source in [
            "fn t() { Command::new(\"python3\").arg(é",
            "fn t() { Command::new(\"python3\").arg(\"x\").arg(é",
            "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    cmd.arg(é",
            "fn t() { Command::new(é",
        ] {
            assert_unbound("tests/core_formal.rs", source);
        }
        assert_binds(
            "tests/core_formal.rs",
            "fn t() { Command::new(\"python3\").arg(\"src/calc/core.py\").arg(é",
        );
        for source in [
            "import subprocess\nsubprocess.run([é",
            "import subprocess\ndef f(é\nsubprocess.run(['python3', 'src/calc/core.py'])\n",
        ] {
            subprocess_targets("tests/test_formal_utf8.py", source);
        }
        for source in [
            "import { spawnSync } from 'child_process';\nfunction f(é",
            "import { spawnSync } from 'child_process';\nspawnSync(é",
            "import { spawnSync } from 'child_process';\nconst é => spawnSync('python3', ['src/calc/core.py'",
        ] {
            assert_unbound("tests/core.formal.test.mjs", source);
        }
        assert_unbound("core_formal_test.go", "func T() {\n\texec.Command(é");
        // Unclosed brackets that end in a multi-byte character.
        let ev = CmdEvaluator {
            code: "",
            strings: &[],
            language: "python",
        };
        for expr in ["[é", "(é", "vec![é", "f(é", "[]string{é"] {
            assert!(matches!(ev.eval(expr, 0, 0), CmdValue::Unknown), "{expr}");
        }
        assert_eq!(find_matching_close("(é", 0), None);
        assert_eq!(find_matching_close("(é)", 0), Some(4));
        assert!(contains_ident("é spawn", "spawn"));
        assert!(!contains_ident("spawné", "spawn_x"));
    }

    #[test]
    fn inner_block_let_shadows_the_command_only_inside_that_block() {
        assert_binds(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"python3\");\n    {\n        let cmd = 1;\n        cmd.arg(\"README.md\");\n    }\n    cmd.arg(\"src/calc/core.py\");\n    cmd.status();\n}\n",
        );
        assert_unbound(
            "tests/core_formal.rs",
            "fn t() {\n    let mut cmd = Command::new(\"echo\");\n    {\n        let mut cmd = Builder::new();\n        cmd.arg(\"src/calc/core.py\");\n    }\n    cmd.status();\n}\n",
        );
    }

    #[test]
    fn shell_strings_split_into_quote_aware_words() {
        assert_eq!(
            shell_words(r#"python3 'src/my script.py' "a b" c\ d  e"#),
            ["python3", "src/my script.py", "a b", "c d", "e"]
        );
        assert_eq!(shell_words("x '' y"), ["x", "", "y"]);
        assert_eq!(shell_words("'é unfinished"), ["é unfinished"]);
        let repo_set = HashSet::from(["src/my script.py".to_string()]);
        for (file, source) in [
            (
                "tests/test_formal_shell.py",
                "import os\nos.system(\"python3 'src/my script.py' --fast\")\n",
            ),
            (
                "tests/core.formal.test.mjs",
                "import { execSync } from 'child_process';\nexecSync('python3 \"src/my script.py\"');\n",
            ),
        ] {
            let lexed = match detect_language(file) {
                "python" => lex_python_source(source),
                lang => lex_c_style_source(source, lang == "rust", lang == "go"),
            };
            assert_eq!(
                resolve_subprocess_production_targets(file, &lexed, &repo_set),
                ["src/my script.py"],
                "{source}"
            );
        }
    }

    #[test]
    fn js_parameters_shadow_imported_child_process_names() {
        for source in [
            "import { spawnSync } from 'child_process';\nfunction run(spawnSync) {\n  spawnSync('python3', ['src/calc/core.py']);\n}\n",
            "const { spawnSync } = require('child_process');\nconst run = (spawnSync) => spawnSync('python3', ['src/calc/core.py']);\n",
            "const { spawnSync } = require('child_process');\nconst run = spawnSync => spawnSync('python3', ['src/calc/core.py']);\n",
            "import * as cp from 'child_process';\nfunction run(cp) {\n  cp.spawnSync('python3', ['src/calc/core.py']);\n}\n",
        ] {
            assert_unbound("tests/core.formal.test.mjs", source);
        }
        // Outside the shadowing scope the imported name still counts.
        for source in [
            "import { spawnSync } from 'child_process';\nfunction run(spawnSync) {\n  spawnSync('x');\n}\nspawnSync('python3', ['src/calc/core.py']);\n",
            "const { spawnSync } = require('child_process');\nfunction run(other) {\n  spawnSync('python3', ['src/calc/core.py']);\n}\n",
        ] {
            assert_binds("tests/core.formal.test.mjs", source);
        }
    }
}

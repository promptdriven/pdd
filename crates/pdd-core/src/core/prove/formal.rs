// Prompt: prompts/pdd-core/formal-verify.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::core::paths::{
    canonical_repo_path_checked, is_production_surface_file, is_test_owned_path,
};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FormalFileBinding {
    pub file: String,
    pub language: String,
    #[serde(rename = "importedProductionModules")]
    pub imported_production_modules: Vec<String>,
    #[serde(rename = "coversTargets")]
    pub covers_targets: bool,
    #[serde(rename = "codeBound")]
    pub code_bound: bool,
    #[serde(rename = "hasCodeBoundSolver")]
    pub has_code_bound_solver: bool,
    #[serde(rename = "hasPropertyTesting")]
    pub has_property_testing: bool,
    pub tier: String,
    #[serde(rename = "satisfiesCodeVerification")]
    pub satisfies_code_verification: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FormalScopeResult {
    pub applicable: bool,
    pub state: String,
    pub tier: String,
    pub ok: bool,
    pub summary: String,
    pub formal_files: Vec<String>,
    pub touched_production: Vec<String>,
}

pub fn is_formal_test_file(path: &str) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    let base = lower.rsplit('/').next().unwrap_or(&lower);

    if base.contains(".formal.test.") {
        return true;
    }
    if base.starts_with("test_formal_") && base.ends_with(".py") {
        return true;
    }
    if base.ends_with("_formal_test.py") {
        return true;
    }
    if (lower.starts_with("formal/test_") || lower.contains("/formal/test_"))
        && base.ends_with(".py")
    {
        return true;
    }
    if base.ends_with("_formal_test.go") {
        return true;
    }
    if lower.starts_with("tests/") && base.contains("formal") && base.ends_with(".rs") {
        return true;
    }
    false
}

pub fn detect_language(path: &str) -> &'static str {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".rs") {
        "rust"
    } else if lower.ends_with(".py") {
        "python"
    } else if lower.ends_with(".go") {
        "go"
    } else if lower.ends_with(".ts") || lower.ends_with(".tsx") || lower.ends_with(".mts") {
        "ts"
    } else {
        "js"
    }
}

fn is_non_production_target(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    is_test_owned_path(path)
        || lower.starts_with("specs/")
        || lower.contains("/specs/")
        || lower.starts_with("models/")
        || lower.contains("/models/")
        || lower.starts_with("fixtures/")
        || lower.contains("/fixtures/")
        || lower.starts_with("docs/")
        || lower.starts_with("prompts/")
        || lower.ends_with(".prompt.md")
        || lower.ends_with(".md")
}

/// Strip comments and string literals (replacing contents with spaces while keeping newlines)
/// so comments, docstrings, and string literals can NEVER spoof imports or solver markers.
pub fn strip_comments_and_strings(content: &str, language: &str) -> String {
    match language {
        "python" => strip_python(content),
        "rust" => strip_rust(content),
        "go" => strip_go(content),
        _ => strip_js_ts(content),
    }
}

fn strip_js_ts(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if bytes[i..].starts_with(b"/*") {
            out.push_str("  ");
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            if i + 1 < bytes.len() {
                out.push_str("  ");
                i += 2;
            }
        } else if matches!(bytes[i], b'"' | b'\'' | b'`') {
            let q = bytes[i];
            out.push(q as char);
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    out.push_str("  ");
                    i += 2;
                } else if bytes[i] == q {
                    out.push(q as char);
                    i += 1;
                    break;
                } else {
                    out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn strip_python(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if bytes[i..].starts_with(b"\"\"\"") || bytes[i..].starts_with(b"'''") {
            let delim = &bytes[i..i + 3];
            out.push_str("   ");
            i += 3;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    out.push_str("  ");
                    i += 2;
                } else if bytes[i..].starts_with(delim) {
                    out.push_str("   ");
                    i += 3;
                    break;
                } else {
                    out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else if bytes[i] == b'"' || bytes[i] == b'\'' {
            let q = bytes[i];
            out.push(q as char);
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    out.push_str("  ");
                    i += 2;
                } else if bytes[i] == q {
                    out.push(q as char);
                    i += 1;
                    break;
                } else {
                    out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn strip_go(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if bytes[i..].starts_with(b"/*") {
            out.push_str("  ");
            i += 2;
            while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            if i + 1 < bytes.len() {
                out.push_str("  ");
                i += 2;
            }
        } else if bytes[i] == b'`' {
            out.push('`');
            i += 1;
            while i < bytes.len() && bytes[i] != b'`' {
                out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            if i < bytes.len() {
                out.push('`');
                i += 1;
            }
        } else if bytes[i] == b'"' || bytes[i] == b'\'' {
            let q = bytes[i];
            out.push(q as char);
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    out.push_str("  ");
                    i += 2;
                } else if bytes[i] == q {
                    out.push(q as char);
                    i += 1;
                    break;
                } else {
                    out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn strip_rust(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if bytes[i..].starts_with(b"/*") {
            let mut depth = 1usize;
            out.push_str("  ");
            i += 2;
            while i < bytes.len() && depth > 0 {
                if bytes[i..].starts_with(b"/*") {
                    depth += 1;
                    out.push_str("  ");
                    i += 2;
                } else if bytes[i..].starts_with(b"*/") {
                    depth -= 1;
                    out.push_str("  ");
                    i += 2;
                } else {
                    out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else if (bytes[i] == b'r'
            || (bytes[i] == b'b' && i + 1 < bytes.len() && bytes[i + 1] == b'r'))
            && {
                let mut k = i + if bytes[i] == b'b' { 2 } else { 1 };
                while k < bytes.len() && bytes[k] == b'#' {
                    k += 1;
                }
                k < bytes.len() && bytes[k] == b'"'
            }
        {
            let prefix_len = if bytes[i] == b'b' { 2 } else { 1 };
            let mut hashes = 0usize;
            while i + prefix_len + hashes < bytes.len() && bytes[i + prefix_len + hashes] == b'#' {
                hashes += 1;
            }
            let open_len = prefix_len + hashes + 1;
            for _ in 0..open_len {
                out.push(' ');
            }
            i += open_len;
            while i < bytes.len() {
                if bytes[i] == b'"'
                    && i + hashes < bytes.len()
                    && bytes[i + 1..=i + hashes].iter().all(|&b| b == b'#')
                {
                    for _ in 0..=hashes {
                        out.push(' ');
                    }
                    i += hashes + 1;
                    break;
                }
                out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
        } else if bytes[i] == b'"' {
            out.push('"');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    out.push_str("  ");
                    i += 2;
                } else if bytes[i] == b'"' {
                    out.push('"');
                    i += 1;
                    break;
                } else {
                    out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else if bytes[i] == b'\'' {
            // Distinguish Rust char literal ('x', '\n', '\u{...}') from lifetime ('a, 'static)
            let is_char_lit = (i + 1 < bytes.len() && bytes[i + 1] == b'\\')
                || (i + 2 < bytes.len() && bytes[i + 2] == b'\'')
                || src[i + 1..].chars().next().is_some_and(|ch| {
                    i + 1 + ch.len_utf8() < bytes.len() && bytes[i + 1 + ch.len_utf8()] == b'\''
                });
            if is_char_lit {
                out.push('\'');
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        out.push_str("  ");
                        i += 2;
                    } else if bytes[i] == b'\'' {
                        out.push('\'');
                        i += 1;
                        break;
                    } else {
                        out.push(' ');
                        i += 1;
                    }
                }
            } else {
                out.push('\'');
                i += 1;
            }
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Strip ONLY comments (keeping string literals intact) for extracting quoted import specifiers in JS/TS/Go.
fn strip_comments_only(src: &str, language: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if language == "python" {
            if bytes[i] == b'#' {
                while i < bytes.len() && bytes[i] != b'\n' {
                    out.push(' ');
                    i += 1;
                }
                continue;
            }
            if bytes[i..].starts_with(b"\"\"\"") || bytes[i..].starts_with(b"'''") {
                let delim = &bytes[i..i + 3];
                out.push_str("   ");
                i += 3;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        out.push_str("  ");
                        i += 2;
                    } else if bytes[i..].starts_with(delim) {
                        out.push_str("   ");
                        i += 3;
                        break;
                    } else {
                        out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                        i += 1;
                    }
                }
                continue;
            }
        } else {
            if bytes[i..].starts_with(b"//") {
                while i < bytes.len() && bytes[i] != b'\n' {
                    out.push(' ');
                    i += 1;
                }
                continue;
            }
            if bytes[i..].starts_with(b"/*") {
                out.push_str("  ");
                i += 2;
                while i < bytes.len() && !bytes[i..].starts_with(b"*/") {
                    out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                    i += 1;
                }
                if i + 1 < bytes.len() {
                    out.push_str("  ");
                    i += 2;
                }
                continue;
            }
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn resolve_js_import(
    file_path: &str,
    spec: &str,
    all_repo_files: &BTreeSet<String>,
) -> Option<String> {
    if !spec.starts_with('.') {
        return None;
    }
    let dir = file_path.rfind('/').map(|i| &file_path[..i]).unwrap_or("");
    let base_res = crate::core::paths::resolve_user_path(dir, spec);
    let base = base_res.path?;
    if all_repo_files.contains(&base) {
        return Some(base);
    }
    for ext in [
        ".mjs",
        ".js",
        ".ts",
        ".tsx",
        ".cjs",
        "/index.js",
        "/index.mjs",
        "/index.ts",
    ] {
        let cand = format!("{base}{ext}");
        if all_repo_files.contains(&cand) {
            return Some(cand);
        }
    }
    None
}

fn resolve_rust_use_path(use_path: &str, all_repo_files: &BTreeSet<String>) -> Vec<String> {
    let segs: Vec<&str> = use_path
        .split("::")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    if segs.is_empty() {
        return Vec::new();
    }
    // Drop leading crate name or `crate`
    let mod_segs = if segs[0] == "crate" || segs[0] == "super" {
        &segs[1..]
    } else {
        // External crate or workspace lib crate name (e.g., pdd_core::core::paths)
        &segs[1..]
    };

    let mut matched = Vec::new();
    for len in (1..=mod_segs.len()).rev() {
        let prefix = mod_segs[..len].join("/");
        for cand in [format!("src/{prefix}.rs"), format!("src/{prefix}/mod.rs")] {
            if all_repo_files.contains(&cand) {
                matched.push(cand);
            }
        }
        if !matched.is_empty() {
            break;
        }
    }
    if matched.is_empty() && all_repo_files.contains("src/lib.rs") && !mod_segs.is_empty() {
        // Check if first segment is a known lib crate name from Cargo.toml or matches any src/<seg>.rs
        let first = mod_segs[0];
        let cand = format!("src/{first}.rs");
        if all_repo_files.contains(&cand) {
            matched.push(cand);
        }
    }
    matched
}

fn resolve_python_import(mod_name: &str, all_repo_files: &BTreeSet<String>) -> Option<String> {
    let rel = mod_name.replace('.', "/");
    [
        format!("{rel}.py"),
        format!("{rel}/__init__.py"),
        format!("src/{rel}.py"),
        format!("src/{rel}/__init__.py"),
    ]
    .into_iter()
    .find(|cand| all_repo_files.contains(cand))
}

pub fn inspect_formal_file_binding(
    file_path: &str,
    content: &str,
    language: &str,
    target_modules: &[String],
    all_repo_files: &[String],
) -> FormalFileBinding {
    let lang = if language.is_empty() {
        detect_language(file_path)
    } else {
        language
    };

    let repo_set: BTreeSet<String> = all_repo_files.iter().cloned().collect();
    let stripped_code = strip_comments_and_strings(content, lang);
    let no_comments = strip_comments_only(content, lang);

    let mut imported_set = BTreeSet::new();

    match lang {
        "rust" => {
            for line in stripped_code.lines() {
                let t = line.trim();
                if let Some(rest) = t.strip_prefix("use ") {
                    let body = rest.trim_end_matches(';').trim();
                    // Handle braces like `use pdd_core::core::{paths, glob};`
                    if let Some((prefix, brace_part)) = body.split_once('{') {
                        let base_prefix = prefix.trim().trim_end_matches("::");
                        let inner = brace_part.split('}').next().unwrap_or("");
                        for item in inner.split(',') {
                            let part = item.trim().split(" as ").next().unwrap_or("").trim();
                            if part.is_empty() || part == "self" || part == "*" {
                                for m in resolve_rust_use_path(base_prefix, &repo_set) {
                                    if !is_non_production_target(&m) {
                                        imported_set.insert(m);
                                    }
                                }
                            } else {
                                let full = format!("{base_prefix}::{part}");
                                for m in resolve_rust_use_path(&full, &repo_set) {
                                    if !is_non_production_target(&m) {
                                        imported_set.insert(m);
                                    }
                                }
                            }
                        }
                    } else {
                        let clean = body.split(" as ").next().unwrap_or(body).trim();
                        for m in resolve_rust_use_path(clean, &repo_set) {
                            if !is_non_production_target(&m) {
                                imported_set.insert(m);
                            }
                        }
                    }
                } else if let Some(rest) = t.strip_prefix("extern crate ") {
                    let _ = rest;
                    if repo_set.contains("src/lib.rs") {
                        imported_set.insert("src/lib.rs".to_string());
                    }
                }
            }
        }
        "python" => {
            for line in stripped_code.lines() {
                let t = line.trim();
                if let Some(rest) = t.strip_prefix("from ") {
                    if let Some((mod_part, _)) = rest.split_once(" import ") {
                        let m_name = mod_part.trim().trim_start_matches('.');
                        if let Some(resolved) = resolve_python_import(m_name, &repo_set) {
                            if !is_non_production_target(&resolved) {
                                imported_set.insert(resolved);
                            }
                        }
                    }
                } else if let Some(rest) = t.strip_prefix("import ") {
                    for item in rest.split(',') {
                        let m_name = item.split_whitespace().next().unwrap_or("");
                        if let Some(resolved) = resolve_python_import(m_name, &repo_set) {
                            if !is_non_production_target(&resolved) {
                                imported_set.insert(resolved);
                            }
                        }
                    }
                }
            }
        }
        "go" => {
            // Match package imports and sibling non-test .go files in same directory
            let dir = file_path.rfind('/').map(|i| &file_path[..i]).unwrap_or("");
            for f in &repo_set {
                if f.ends_with(".go") && !is_non_production_target(f) {
                    let f_dir = f.rfind('/').map(|i| &f[..i]).unwrap_or("");
                    if f_dir == dir && f != file_path {
                        imported_set.insert(f.clone());
                    }
                }
            }
            for line in no_comments.lines() {
                let t = line.trim();
                if let Some(q1) = t.find('"') {
                    if let Some(q2_rel) = t[q1 + 1..].find('"') {
                        let pkg = &t[q1 + 1..q1 + 1 + q2_rel];
                        if let Some(last) = pkg.rsplit('/').next() {
                            for f in &repo_set {
                                if f.ends_with(".go")
                                    && !is_non_production_target(f)
                                    && (f.starts_with(&format!("{last}/"))
                                        || f.contains(&format!("/{last}/")))
                                {
                                    imported_set.insert(f.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => {
            // JS/TS: extract quoted specifiers from `from '...'`, `require('...')`, `import('...')`
            let bytes = no_comments.as_bytes();
            let mut i = 0;
            while i < bytes.len() {
                let tail = &bytes[i..];
                let is_from = tail.starts_with(b"from ") || tail.starts_with(b"from\t");
                let is_req = tail.starts_with(b"require(");
                let is_dyn = tail.starts_with(b"import(");
                if is_from || is_req || is_dyn {
                    let rest = &no_comments[i..];
                    if let Some(q_pos) = rest.find(['\'', '"']) {
                        let quote = rest.as_bytes()[q_pos];
                        if let Some(end_rel) = rest[q_pos + 1..].find(quote as char) {
                            let spec = &rest[q_pos + 1..q_pos + 1 + end_rel];
                            if let Some(resolved) = resolve_js_import(file_path, spec, &repo_set) {
                                if !is_non_production_target(&resolved) {
                                    imported_set.insert(resolved);
                                }
                            }
                            i += q_pos + 1 + end_rel + 1;
                            continue;
                        }
                    }
                }
                i += 1;
            }
        }
    }

    let code_lower = stripped_code.to_ascii_lowercase();
    let has_code_bound_solver = code_lower.contains("crosshair")
        || code_lower.contains("hypothesis-crosshair")
        || code_lower.contains("#[kani::proof]")
        || code_lower.contains("kani::any");

    let has_property_testing = code_lower.contains("proptest")
        || code_lower.contains("quickcheck")
        || code_lower.contains("fast_check")
        || code_lower.contains("fast-check")
        || code_lower.contains("hypothesis")
        || code_lower.contains("rapid")
        || code_lower.contains("mulberry32")
        || code_lower.contains("xorshift");

    let imported_production_modules: Vec<String> = imported_set.into_iter().collect();
    let code_bound = !imported_production_modules.is_empty();
    let target_set: BTreeSet<&str> = target_modules.iter().map(String::as_str).collect();
    let covers_targets = if target_set.is_empty() {
        code_bound
    } else {
        imported_production_modules
            .iter()
            .any(|m| target_set.contains(m.as_str()))
    };

    let (tier, satisfies_code_verification) = if !code_bound {
        ("proved_spec_model".to_string(), false)
    } else if has_code_bound_solver {
        ("proved_solver_code".to_string(), true)
    } else {
        ("bounded".to_string(), true)
    };

    FormalFileBinding {
        file: file_path.to_string(),
        language: lang.to_string(),
        imported_production_modules,
        covers_targets,
        code_bound,
        has_code_bound_solver,
        has_property_testing,
        tier,
        satisfies_code_verification,
    }
}

pub fn discover_formal_scope(
    all_repo_files: &[String],
    touched_files: &[String],
    formal_contents: &BTreeMap<String, String>,
    touched_invariant_rules: bool,
    has_formal_command: bool,
) -> FormalScopeResult {
    let touched_production: Vec<String> = touched_files
        .iter()
        .filter(|f| is_production_surface_file(f))
        .cloned()
        .collect();

    let mut applicable_formal = BTreeSet::new();
    for f in touched_files {
        if is_formal_test_file(f) {
            applicable_formal.insert(f.clone());
        }
    }

    if !touched_production.is_empty() {
        for f in all_repo_files {
            if !is_formal_test_file(f) {
                continue;
            }
            if let Some(content) = formal_contents.get(f) {
                let lang = detect_language(f);
                let binding = inspect_formal_file_binding(
                    f,
                    content,
                    lang,
                    &touched_production,
                    all_repo_files,
                );
                if binding.covers_targets {
                    applicable_formal.insert(f.clone());
                }
            }
        }
    }

    if applicable_formal.is_empty() && !has_formal_command {
        if touched_invariant_rules {
            return FormalScopeResult {
                applicable: true,
                state: "missing".to_string(),
                tier: "missing".to_string(),
                ok: true,
                summary: "Formal: missing (advisory)".to_string(),
                formal_files: Vec::new(),
                touched_production,
            };
        }
        return FormalScopeResult {
            applicable: false,
            state: "not-applicable".to_string(),
            tier: "not-applicable".to_string(),
            ok: true,
            summary: "Formal: not-applicable".to_string(),
            formal_files: Vec::new(),
            touched_production,
        };
    }

    FormalScopeResult {
        applicable: true,
        state: "pending".to_string(),
        tier: "bounded".to_string(),
        ok: true,
        summary: format!("Formal: {} file(s) scheduled", applicable_formal.len()),
        formal_files: applicable_formal.into_iter().collect(),
        touched_production,
    }
}

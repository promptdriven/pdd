// Prompt: prompts/pdd-core/update.prompt.md

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChangedSymbol {
    pub kind: String,
    pub symbol: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffSummary {
    pub added: usize,
    pub removed: usize,
    pub changed_symbols: Vec<ChangedSymbol>,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b'$'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

fn take_ident(s: &str) -> Option<&str> {
    let trimmed = s.trim_start();
    let bytes = trimmed.as_bytes();
    if bytes.is_empty() || !is_ident_start(bytes[0]) {
        return None;
    }
    let len = bytes.iter().take_while(|&&b| is_ident_cont(b)).count();
    let ident = &trimmed[..len];
    if matches!(
        ident,
        "if" | "else"
            | "for"
            | "while"
            | "match"
            | "return"
            | "pub"
            | "async"
            | "unsafe"
            | "extern"
            | "export"
            | "default"
            | "declare"
    ) {
        return None;
    }
    Some(ident)
}

fn strip_word<'a>(s: &'a str, word: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(word)?;
    if rest.is_empty() {
        return None;
    }
    let next = rest.as_bytes()[0];
    if next.is_ascii_whitespace() || next == b'(' || next == b'<' || next == b'*' {
        Some(rest.trim_start())
    } else {
        None
    }
}

fn skip_balanced_parens(s: &str) -> Option<&str> {
    if !s.starts_with('(') {
        return None;
    }
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        if ch == '(' {
            depth += 1;
        } else if ch == ')' {
            depth -= 1;
            if depth == 0 {
                return Some(s[idx + 1..].trim_start());
            }
        }
    }
    None
}

fn extract_top_level_symbol(code_line: &str) -> Option<String> {
    if code_line.is_empty() {
        return None;
    }
    let indented = code_line.starts_with(' ') || code_line.starts_with('\t');
    let s_trimmed = code_line.trim();
    if s_trimmed.is_empty()
        || s_trimmed.starts_with("//")
        || s_trimmed.starts_with('#')
        || s_trimmed.starts_with("/*")
        || s_trimmed.starts_with('*')
    {
        return None;
    }

    // 1. JS/TS export (allows leading whitespace, matching JS SYMBOL_PATTERNS)
    if let Some(after_exp) = strip_word(s_trimmed, "export") {
        let mut cur = after_exp;
        if let Some(r) = strip_word(cur, "default") {
            cur = r;
        }
        if let Some(r) = strip_word(cur, "async") {
            cur = r;
        }
        if let Some(after_fn) = strip_word(cur, "function") {
            let after_star = after_fn.strip_prefix('*').unwrap_or(after_fn).trim_start();
            if let Some(id) = take_ident(after_star) {
                return Some(id.to_string());
            }
        }
        for kw in ["const", "let", "var", "class", "interface", "type", "enum"] {
            if let Some(after_kw) = strip_word(cur, kw) {
                if let Some(id) = take_ident(after_kw) {
                    return Some(id.to_string());
                }
            }
        }
    }

    // 2. Rust pub (allows leading whitespace for methods inside impl blocks, matching JS SYMBOL_PATTERNS)
    if let Some(after_pub) = s_trimmed.strip_prefix("pub") {
        let vis_rest = if after_pub.starts_with('(') {
            skip_balanced_parens(after_pub)
        } else if after_pub
            .as_bytes()
            .first()
            .is_some_and(|b| b.is_ascii_whitespace())
        {
            Some(after_pub.trim_start())
        } else {
            None
        };
        if let Some(mut cur) = vis_rest {
            if let Some(r) = strip_word(cur, "async") {
                cur = r;
            }
            for kw in ["fn", "struct", "enum", "trait", "type", "const"] {
                if let Some(after_kw) = strip_word(cur, kw) {
                    if let Some(id) = take_ident(after_kw) {
                        return Some(id.to_string());
                    }
                }
            }
        }
    }

    if indented {
        return None;
    }
    let s = code_line.trim_end();

    // 3. Go: ^func [(recv)] Name(
    if let Some(after_func) = strip_word(s, "func") {
        let target = if after_func.starts_with('(') {
            skip_balanced_parens(after_func)?
        } else {
            after_func
        };
        if let Some(id) = take_ident(target) {
            if target[id.len()..].trim_start().starts_with('(') {
                return Some(id.to_string());
            }
        }
    }

    // 4. Python / JS non-exported top-level: ^[async ]def Name(, ^[async ]function[*] Name(, ^class Name
    {
        let mut cur = s;
        if let Some(r) = strip_word(cur, "async") {
            cur = r;
        }
        if let Some(after_def) = strip_word(cur, "def") {
            if let Some(id) = take_ident(after_def) {
                if after_def[id.len()..].trim_start().starts_with('(') {
                    return Some(id.to_string());
                }
            }
        }
        if let Some(after_fn) = strip_word(cur, "function") {
            let after_star = after_fn.strip_prefix('*').unwrap_or(after_fn).trim_start();
            if let Some(id) = take_ident(after_star) {
                if after_star[id.len()..].trim_start().starts_with('(') {
                    return Some(id.to_string());
                }
            }
        }
    }
    if let Some(after_cls) = strip_word(s, "class") {
        if let Some(id) = take_ident(after_cls) {
            return Some(id.to_string());
        }
    }

    None
}

pub fn extract_diff_summary(diff_text: &str) -> DiffSummary {
    let mut added = 0usize;
    let mut removed = 0usize;
    let mut added_syms = BTreeSet::new();
    let mut removed_syms = BTreeSet::new();

    for raw_line in diff_text.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line.starts_with("+++ ") || line.starts_with("--- ") {
            continue;
        }
        if let Some(body) = line.strip_prefix('+') {
            added += 1;
            if let Some(sym) = extract_top_level_symbol(body) {
                added_syms.insert(sym);
            }
        } else if let Some(body) = line.strip_prefix('-') {
            removed += 1;
            if let Some(sym) = extract_top_level_symbol(body) {
                removed_syms.insert(sym);
            }
        }
    }

    let mut all_syms = BTreeSet::new();
    all_syms.extend(added_syms.iter().cloned());
    all_syms.extend(removed_syms.iter().cloned());

    let mut changed_symbols = Vec::with_capacity(all_syms.len());
    for sym in all_syms {
        let in_add = added_syms.contains(&sym);
        let in_rem = removed_syms.contains(&sym);
        let kind = match (in_add, in_rem) {
            (true, true) => "updated",
            (true, false) => "added",
            (false, true) => "removed",
            (false, false) => unreachable!(),
        };
        changed_symbols.push(ChangedSymbol {
            kind: kind.to_string(),
            symbol: sym,
        });
    }

    DiffSummary {
        added,
        removed,
        changed_symbols,
    }
}

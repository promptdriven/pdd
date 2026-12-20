// Prompt: prompts/cli/migration-plan.prompt.md

//! Static import and export facts for JavaScript and TypeScript files (ES modules and CommonJS).
//! This is a scanner, not a parser. It splits the text into tokens (so comments, strings, template
//! literals and regular expressions are never read as code), then matches the import forms that
//! name a module with one string literal. Forms it cannot follow are reported, never dropped.

use regex::Regex;
use std::sync::OnceLock;

/// File extensions the planner reads as JavaScript or TypeScript source.
pub const SOURCE_EXTENSIONS: &[&str] =
    &[".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"];

/// How one file refers to another module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportKind {
    /// `import … from 'x'` or `import 'x'`.
    Import,
    /// `import type … from 'x'`: needed by the contract, not at run time.
    Type,
    /// `export … from 'x'`.
    Reexport,
    /// `require('x')`.
    Require,
    /// `import('x')`: loaded later, so it is optional.
    Dynamic,
}

impl ImportKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            ImportKind::Import => "import",
            ImportKind::Type => "type",
            ImportKind::Reexport => "reexport",
            ImportKind::Require => "require",
            ImportKind::Dynamic => "dynamic",
        }
    }

    /// A required edge must resolve, and it orders migration.
    pub fn required(&self) -> bool {
        matches!(
            self,
            ImportKind::Import | ImportKind::Reexport | ImportKind::Require
        )
    }
}

/// One module reference with a string-literal specifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportRef {
    pub specifier: String,
    pub kind: ImportKind,
    pub line: usize,
    /// Names taken from the module: `default`, a named export, or `*` for the whole module.
    pub names: Vec<String>,
}

/// One exported name and, for functions, its parameter list.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExportEntry {
    pub name: String,
    /// `function`, `class`, `value`, `type` or `reexport`.
    pub kind: &'static str,
    pub signature: Option<String>,
    /// A TypeScript return type annotation, when the function has one.
    pub returns: Option<String>,
}

/// A form the scanner cannot follow, such as `require(name)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScanIssue {
    pub code: &'static str,
    pub line: usize,
    pub text: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ModuleFacts {
    pub imports: Vec<ImportRef>,
    pub exports: Vec<ExportEntry>,
    pub issues: Vec<ScanIssue>,
    /// String literals thrown as errors, such as `OUT_OF_STOCK` in `throw new Error('OUT_OF_STOCK')`.
    pub domain_errors: Vec<String>,
}

pub fn is_source_path(path: &str) -> bool {
    !path.ends_with(".d.ts")
        && !path.ends_with(".d.mts")
        && !path.ends_with(".d.cts")
        && SOURCE_EXTENSIONS.iter().any(|ext| path.ends_with(ext))
}

/// One token of the source text. Strings keep their raw contents; everything else that is not
/// a name or a punctuation mark is `Other` (numbers, regular expressions).
#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Punct(u8),
    Str { value: String, templated: bool },
    Other,
}

#[derive(Debug, Clone)]
struct Token {
    tok: Tok,
    start: usize,
}

/// Words after which a `/` starts a regular expression instead of a division.
const REGEX_AFTER_WORDS: &[&str] = &[
    "return",
    "typeof",
    "case",
    "do",
    "else",
    "in",
    "of",
    "new",
    "delete",
    "void",
    "throw",
    "instanceof",
    "yield",
    "await",
];

fn regex_allowed(prev: Option<&Tok>) -> bool {
    match prev {
        None => true,
        Some(Tok::Punct(c)) => !matches!(c, b')' | b']'),
        Some(Tok::Ident(word)) => REGEX_AFTER_WORDS.contains(&word.as_str()),
        Some(_) => false,
    }
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$' || b >= 0x80
}

/// Splits `text` into tokens. Also returns the text with comments and regular-expression bodies
/// replaced by spaces (line breaks kept), so offsets and line numbers still match.
fn lex(text: &str) -> (String, Vec<Token>) {
    let bytes = text.as_bytes();
    let mut out = bytes.to_vec();
    let mut tokens: Vec<Token> = Vec::new();
    let blank = |out: &mut Vec<u8>, from: usize, to: usize| {
        for b in &mut out[from..to] {
            if *b != b'\n' {
                *b = b' ';
            }
        }
    };
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            let from = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            blank(&mut out, from, i);
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let from = i;
            i += 2;
            while i < bytes.len() && !(bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/')) {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            blank(&mut out, from, i);
        } else if b == b'\'' || b == b'"' {
            let from = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b && bytes[i] != b'\n' {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            let end = i.min(bytes.len());
            tokens.push(Token {
                tok: Tok::Str {
                    value: text[from + 1..end].to_string(),
                    templated: false,
                },
                start: from,
            });
            if i < bytes.len() && bytes[i] == b {
                i += 1;
            }
        } else if b == b'`' {
            let from = i;
            i += 1;
            let mut templated = false;
            let mut depth = 0usize;
            while i < bytes.len() {
                let c = bytes[i];
                if c == b'\\' {
                    i += 2;
                    continue;
                }
                if depth == 0 && c == b'`' {
                    break;
                }
                if c == b'$' && bytes.get(i + 1) == Some(&b'{') {
                    templated = true;
                    depth += 1;
                    i += 2;
                    continue;
                }
                if depth > 0 && c == b'{' {
                    depth += 1;
                } else if depth > 0 && c == b'}' {
                    depth -= 1;
                }
                i += 1;
            }
            let end = i.min(bytes.len());
            tokens.push(Token {
                tok: Tok::Str {
                    value: text[from + 1..end].to_string(),
                    templated,
                },
                start: from,
            });
            i = (i + 1).min(bytes.len());
        } else if b == b'/' && regex_allowed(tokens.last().map(|t| &t.tok)) {
            // A regular expression: skip to the closing slash outside a character class.
            let from = i;
            let mut j = i + 1;
            let mut in_class = false;
            let mut closed = false;
            while j < bytes.len() && bytes[j] != b'\n' {
                match bytes[j] {
                    b'\\' => j += 1,
                    b'[' => in_class = true,
                    b']' => in_class = false,
                    b'/' if !in_class => {
                        closed = true;
                        break;
                    }
                    _ => {}
                }
                j += 1;
            }
            if closed {
                j += 1;
                while j < bytes.len() && bytes[j].is_ascii_alphabetic() {
                    j += 1;
                }
                blank(&mut out, from + 1, j - 1);
                tokens.push(Token {
                    tok: Tok::Other,
                    start: from,
                });
                i = j;
            } else {
                tokens.push(Token {
                    tok: Tok::Punct(b),
                    start: i,
                });
                i += 1;
            }
        } else if is_ident_byte(b) && !b.is_ascii_digit() {
            let from = i;
            while i < bytes.len() && is_ident_byte(bytes[i]) {
                i += 1;
            }
            tokens.push(Token {
                tok: Tok::Ident(text[from..i].to_string()),
                start: from,
            });
        } else if b.is_ascii_digit() {
            let from = i;
            while i < bytes.len() && (is_ident_byte(bytes[i]) || bytes[i] == b'.') {
                i += 1;
            }
            tokens.push(Token {
                tok: Tok::Other,
                start: from,
            });
        } else {
            tokens.push(Token {
                tok: Tok::Punct(b),
                start: i,
            });
            i += 1;
        }
    }
    (String::from_utf8(out).unwrap_or_default(), tokens)
}

fn line_at(text: &str, offset: usize) -> usize {
    text[..offset.min(text.len())]
        .bytes()
        .filter(|b| *b == b'\n')
        .count()
        + 1
}

fn collapse(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

macro_rules! re {
    ($name:ident, $pat:expr) => {
        fn $name() -> &'static Regex {
            static RE: OnceLock<Regex> = OnceLock::new();
            RE.get_or_init(|| Regex::new($pat).expect("valid regex"))
        }
    };
}

re!(
    export_function_re,
    r#"(?m)(?:^|[^.\w$])export\s+(default\s+)?(?:async\s+)?function\s*\*?\s*([\w$]*)\s*(?:<[^>(]*>)?\s*\(([^)]*)\)(?:\s*:\s*([^{;]+?)\s*\{)?"#
);
re!(
    export_class_re,
    r#"(?:^|[^.\w$])export\s+(default\s+)?(?:abstract\s+)?class\s+([\w$]+)"#
);
re!(
    export_value_re,
    r#"(?:^|[^.\w$])export\s+(?:declare\s+)?(?:const|let|var)\s+([\w$]+)\s*(?::[^=]+)?=\s*(?:async\s+)?(?:\(([^)]*)\)\s*(?::\s*([^=]+?)\s*)?=>|([\w$]+)\s*=>|function\s*\*?\s*[\w$]*\s*\(([^)]*)\)(?:\s*:\s*([^{;]+?)\s*\{)?)?"#
);
re!(
    export_type_re,
    r#"(?:^|[^.\w$])export\s+(?:declare\s+)?(?:interface|type|enum|const\s+enum)\s+([\w$]+)"#
);
re!(export_default_re, r#"(?:^|[^.\w$])export\s+default\s+"#);
re!(
    export_list_re,
    r#"(?:^|[^.\w$])export\s+(type\s+)?\{([^}]*)\}(\s*from)?"#
);
re!(
    cjs_exports_name_re,
    r#"(?:^|[^.\w$])(?:module\.)?exports\.([\w$]+)\s*=\s*(?:async\s+)?(?:function\s*\*?\s*[\w$]*\s*\(([^)]*)\)|\(([^)]*)\)\s*=>)?"#
);
re!(
    cjs_exports_object_re,
    r#"(?:^|[^.\w$])module\.exports\s*=\s*(\{[^}]*\}|[^;\n]*)"#
);

/// Names bound by an import clause such as `a, { b as c, type d }` or `* as ns`.
fn clause_names(clause: &str) -> Vec<String> {
    let clause = clause.trim();
    if clause.is_empty() {
        return Vec::new();
    }
    let mut names = Vec::new();
    let (default_part, rest) = match clause.find('{') {
        Some(i) => (&clause[..i], Some(&clause[i..])),
        None => (clause, None),
    };
    for part in default_part.split(',') {
        let part = part.trim();
        if part.is_empty() {
            continue;
        }
        if part.starts_with('*') {
            names.push("*".to_string());
        } else {
            names.push("default".to_string());
        }
    }
    if let Some(braced) = rest {
        let inner = braced
            .trim_start_matches('{')
            .split('}')
            .next()
            .unwrap_or("");
        for item in inner.split(',') {
            let item = item.trim().trim_start_matches("type ").trim();
            let imported = item.split_whitespace().next().unwrap_or("");
            if !imported.is_empty() {
                names.push(imported.to_string());
            }
        }
    }
    names.sort();
    names.dedup();
    names
}

/// Exported names in an export list such as `a, b as c`: the outside names.
fn export_list_names(list: &str) -> Vec<String> {
    list.split(',')
        .filter_map(|item| {
            let item = item.trim().trim_start_matches("type ").trim();
            if item.is_empty() {
                return None;
            }
            let mut words = item.split_whitespace();
            let first = words.next()?;
            match (words.next(), words.next()) {
                (Some("as"), Some(alias)) => Some(alias.to_string()),
                _ => Some(first.to_string()),
            }
        })
        .collect()
}

fn add_export(out: &mut Vec<ExportEntry>, name: &str, kind: &'static str, signature: Option<&str>) {
    add_export_returning(out, name, kind, signature, None);
}

fn add_export_returning(
    out: &mut Vec<ExportEntry>,
    name: &str,
    kind: &'static str,
    signature: Option<&str>,
    returns: Option<&str>,
) {
    if name.is_empty() || out.iter().any(|e| e.name == name) {
        return;
    }
    out.push(ExportEntry {
        name: name.to_string(),
        kind,
        signature: signature.map(collapse),
        returns: returns.map(collapse).filter(|r| !r.is_empty()),
    });
}

/// Names a `require` call binds: `const { a, b: c } = require(…)` takes `a` and `b`; anything
/// else takes the whole module (`*`).
fn require_names(tokens: &[Token], text: &str, at: usize) -> Vec<String> {
    let whole = vec!["*".to_string()];
    if at < 3 || tokens[at - 1].tok != Tok::Punct(b'=') {
        return whole;
    }
    let decl = |k: usize| matches!(&tokens[k].tok, Tok::Ident(x) if matches!(x.as_str(), "const" | "let" | "var"));
    if tokens[at - 2].tok != Tok::Punct(b'}') {
        return whole;
    }
    let close = at - 2;
    let mut depth = 0usize;
    let mut open = None;
    for k in (0..=close).rev() {
        match tokens[k].tok {
            Tok::Punct(b'}') => depth += 1,
            Tok::Punct(b'{') => {
                depth -= 1;
                if depth == 0 {
                    open = Some(k);
                    break;
                }
            }
            _ => {}
        }
    }
    match open {
        Some(o) if o > 0 && decl(o - 1) => {
            clause_names(&text[tokens[o].start..=tokens[close].start])
                .into_iter()
                .map(|n| n.split(':').next().unwrap_or("").trim().to_string())
                .collect()
        }
        _ => whole,
    }
}

fn is_punct(t: Option<&Token>, c: u8) -> bool {
    matches!(t, Some(Token { tok: Tok::Punct(p), .. }) if *p == c)
}

fn is_word(t: Option<&Token>, w: &str) -> bool {
    matches!(t, Some(Token { tok: Tok::Ident(x), .. }) if x == w)
}

/// The value of a plain string literal (no `${}`), if `t` is one.
fn literal(t: Option<&Token>) -> Option<&str> {
    match t {
        Some(Token {
            tok: Tok::Str {
                value,
                templated: false,
            },
            ..
        }) => Some(value.as_str()),
        _ => None,
    }
}

/// The index of the token that closes the bracket opened at `open`.
fn closing(tokens: &[Token], open: usize) -> Option<usize> {
    let (o, c) = match tokens[open].tok {
        Tok::Punct(b'{') => (b'{', b'}'),
        Tok::Punct(b'(') => (b'(', b')'),
        _ => return None,
    };
    let mut depth = 0usize;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        if t.tok == Tok::Punct(o) {
            depth += 1;
        } else if t.tok == Tok::Punct(c) {
            depth -= 1;
            if depth == 0 {
                return Some(k);
            }
        }
    }
    None
}

/// The rest of the line from `offset`, with runs of spaces collapsed.
fn line_text(code: &str, offset: usize) -> String {
    collapse(code[offset..].lines().next().unwrap_or(""))
}

/// Scans one source file.
pub fn scan_module(text: &str) -> ModuleFacts {
    let (code, tokens) = lex(text);
    let mut facts = ModuleFacts::default();
    let tok = |k: usize| tokens.get(k);
    let mut errors: Vec<String> = Vec::new();

    for (i, t) in tokens.iter().enumerate() {
        let Tok::Ident(word) = &t.tok else {
            continue;
        };
        // `obj.require(...)`, `import.meta` and `function require` are not module loads.
        if i > 0 && (is_punct(tok(i - 1), b'.') || is_word(tok(i - 1), "function")) {
            continue;
        }
        match word.as_str() {
            "import" if is_punct(tok(i + 1), b'(') => {
                if let (Some(spec), true) = (
                    literal(tok(i + 2)),
                    is_punct(tok(i + 3), b')') || is_punct(tok(i + 3), b','),
                ) {
                    facts.imports.push(ImportRef {
                        specifier: spec.to_string(),
                        kind: ImportKind::Dynamic,
                        line: line_at(&code, tokens[i + 2].start),
                        names: vec!["*".to_string()],
                    });
                } else {
                    facts.issues.push(ScanIssue {
                        code: "dynamic-import",
                        line: line_at(&code, t.start),
                        text: line_text(&code, t.start),
                    });
                }
            }
            "import" if is_punct(tok(i + 1), b'.') => {}
            "import" => {
                if let Some(spec) = literal(tok(i + 1)) {
                    facts.imports.push(ImportRef {
                        specifier: spec.to_string(),
                        kind: ImportKind::Import,
                        line: line_at(&code, tokens[i + 1].start),
                        names: Vec::new(),
                    });
                    continue;
                }
                // `import type X from` is a type import; `import type from` imports a default
                // named `type`.
                let is_type = is_word(tok(i + 1), "type")
                    && (is_punct(tok(i + 2), b'{')
                        || is_punct(tok(i + 2), b'*')
                        || matches!(tok(i + 2), Some(Token { tok: Tok::Ident(x), .. }) if x != "from"));
                let clause_start = if is_type { i + 2 } else { i + 1 };
                let mut k = clause_start;
                let mut found = None;
                while let Some(t) = tok(k) {
                    match &t.tok {
                        Tok::Punct(b'{') => match closing(&tokens, k) {
                            Some(end) => k = end,
                            None => break,
                        },
                        Tok::Ident(x) if x == "from" && k > clause_start => {
                            if let Some(spec) = literal(tok(k + 1)) {
                                found = Some((k, spec));
                            }
                            break;
                        }
                        Tok::Ident(_) | Tok::Punct(b',') | Tok::Punct(b'*') => {}
                        _ => break,
                    }
                    k += 1;
                }
                if let Some((from, spec)) = found {
                    let clause = &text[tokens[clause_start].start..tokens[from].start];
                    facts.imports.push(ImportRef {
                        specifier: spec.to_string(),
                        kind: if is_type {
                            ImportKind::Type
                        } else {
                            ImportKind::Import
                        },
                        line: line_at(&code, tokens[from + 1].start),
                        names: clause_names(clause),
                    });
                }
            }
            "export" => {
                let is_type = is_word(tok(i + 1), "type");
                let at = if is_type { i + 2 } else { i + 1 };
                let (names, after) = if is_punct(tok(at), b'*') {
                    let after = if is_word(tok(at + 1), "as") {
                        at + 3
                    } else {
                        at + 1
                    };
                    (vec!["*".to_string()], after)
                } else if is_punct(tok(at), b'{') {
                    match closing(&tokens, at) {
                        Some(end) => {
                            let inner_end = tokens[end].start + 1;
                            (clause_names(&text[tokens[at].start..inner_end]), end + 1)
                        }
                        None => continue,
                    }
                } else {
                    continue;
                };
                if !is_word(tok(after), "from") {
                    continue;
                }
                if let Some(spec) = literal(tok(after + 1)) {
                    facts.imports.push(ImportRef {
                        specifier: spec.to_string(),
                        kind: if is_type {
                            ImportKind::Type
                        } else {
                            ImportKind::Reexport
                        },
                        line: line_at(&code, tokens[after + 1].start),
                        names,
                    });
                }
            }
            "require" if is_punct(tok(i + 1), b'(') => {
                let simple = literal(tok(i + 2)).filter(|_| is_punct(tok(i + 3), b')'));
                let Some(spec) = simple else {
                    facts.issues.push(ScanIssue {
                        code: "dynamic-require",
                        line: line_at(&code, t.start),
                        text: line_text(&code, t.start),
                    });
                    continue;
                };
                facts.imports.push(ImportRef {
                    specifier: spec.to_string(),
                    kind: ImportKind::Require,
                    line: line_at(&code, tokens[i + 2].start),
                    names: require_names(&tokens, text, i),
                });
            }
            "throw" if is_word(tok(i + 1), "new") => {
                // `throw new [ns.]SomeError('MESSAGE')`.
                let mut k = i + 2;
                let mut last = String::new();
                while let Some(Token {
                    tok: Tok::Ident(x), ..
                }) = tok(k)
                {
                    last = x.clone();
                    if is_punct(tok(k + 1), b'.') {
                        k += 2;
                    } else {
                        k += 1;
                        break;
                    }
                }
                if last.ends_with("Error") && is_punct(tok(k), b'(') {
                    if let Some(msg) = literal(tok(k + 1)) {
                        if !msg.is_empty() && msg.len() <= 120 {
                            errors.push(msg.to_string());
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let exports = &mut facts.exports;
    for caps in export_function_re().captures_iter(&code) {
        let is_default = caps.get(1).is_some();
        let name = caps.get(2).map(|m| m.as_str()).unwrap_or("");
        let params = caps.get(3).map(|m| m.as_str());
        let returns = caps.get(4).map(|m| m.as_str());
        let name = if is_default { "default" } else { name };
        add_export_returning(exports, name, "function", params, returns);
    }
    for caps in export_class_re().captures_iter(&code) {
        let name = if caps.get(1).is_some() {
            "default"
        } else {
            caps.get(2).expect("name").as_str()
        };
        add_export(exports, name, "class", None);
    }
    for caps in export_value_re().captures_iter(&code) {
        let name = caps.get(1).expect("name").as_str();
        let params = caps
            .get(2)
            .or_else(|| caps.get(4))
            .or_else(|| caps.get(5))
            .map(|m| m.as_str());
        let returns = caps.get(3).or_else(|| caps.get(6)).map(|m| m.as_str());
        let kind = if params.is_some() {
            "function"
        } else {
            "value"
        };
        add_export_returning(exports, name, kind, params, returns);
    }
    for caps in export_type_re().captures_iter(&code) {
        add_export(exports, caps.get(1).expect("name").as_str(), "type", None);
    }
    if export_default_re().is_match(&code) {
        add_export(exports, "default", "value", None);
    }
    for caps in export_list_re().captures_iter(&code) {
        let kind = if caps.get(1).is_some() {
            "type"
        } else if caps.get(3).is_some() {
            "reexport"
        } else {
            "value"
        };
        for name in export_list_names(caps.get(2).expect("list").as_str()) {
            add_export(exports, &name, kind, None);
        }
    }
    for import in &facts.imports {
        if import.kind == ImportKind::Reexport && import.names == ["*"] {
            add_export(exports, &format!("*{}", import.specifier), "reexport", None);
        }
    }
    for caps in cjs_exports_name_re().captures_iter(&code) {
        let name = caps.get(1).expect("name").as_str();
        let params = caps.get(2).or_else(|| caps.get(3)).map(|m| m.as_str());
        let kind = if params.is_some() {
            "function"
        } else {
            "value"
        };
        add_export(exports, name, kind, params);
    }
    for caps in cjs_exports_object_re().captures_iter(&code) {
        let value = caps.get(1).expect("value").as_str().trim();
        if let Some(inner) = value.strip_prefix('{') {
            let inner = inner.trim_end_matches('}');
            for item in inner.split(',') {
                let key = item.split(':').next().unwrap_or("").trim();
                let key = key
                    .split('(')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_start_matches("async ")
                    .trim();
                if !key.is_empty()
                    && key
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '_' || c == '$')
                {
                    add_export(exports, key, "value", None);
                }
            }
        } else if !value.is_empty() {
            add_export(exports, "default", "value", None);
        }
    }
    exports.sort();
    errors.sort();
    errors.dedup();
    facts.domain_errors = errors;
    facts
}

/// Node built-in modules that reach outside the process: files, network, processes, databases.
pub fn effect_of(package: &str) -> Option<&'static str> {
    match package.trim_start_matches("node:") {
        "fs" | "fs/promises" => Some("filesystem"),
        "net" | "http" | "https" | "http2" | "dgram" | "dns" | "tls" => Some("network"),
        "child_process" | "worker_threads" | "cluster" => Some("process"),
        "sqlite" => Some("database"),
        _ => None,
    }
}

/// Joins `spec` onto the folder of `from` and removes `.` and `..` parts. `None` when the path
/// climbs above the repository root.
pub fn join_relative(from: &str, spec: &str) -> Option<String> {
    let mut parts: Vec<&str> = if spec.starts_with('/') {
        Vec::new()
    } else {
        let mut dir: Vec<&str> = from.split('/').collect();
        dir.pop();
        dir
    };
    for seg in spec.split('/') {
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

/// The files a relative specifier may name, most exact first.
pub fn resolution_candidates(base: &str) -> Vec<String> {
    let mut out = vec![base.to_string()];
    // TypeScript ES modules import `./x.js` for the source file `./x.ts`.
    for (js, ts) in [
        (".js", [".ts", ".tsx"]),
        (".mjs", [".mts", ".mts"]),
        (".cjs", [".cts", ".cts"]),
    ] {
        if let Some(stem) = base.strip_suffix(js) {
            for ext in ts {
                out.push(format!("{stem}{ext}"));
            }
        }
    }
    for ext in SOURCE_EXTENSIONS {
        out.push(format!("{base}{ext}"));
    }
    for ext in SOURCE_EXTENSIONS {
        out.push(format!("{base}/index{ext}"));
    }
    out.dedup();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_imports_and_skips_comments() {
        let facts = scan_module(
            "// import x from './gone.js'\nimport price, { quote as q } from './pricing.js';\n/* require('./no') */\nconst { reserve } = require('./inventory');\nexport { total } from './sum.js';\nimport type { Cart } from './types';\nconst later = () => import('./lazy.js');\n",
        );
        let specs: Vec<_> = facts
            .imports
            .iter()
            .map(|i| (i.specifier.as_str(), i.kind.as_str(), i.line))
            .collect();
        assert_eq!(
            specs,
            [
                ("./pricing.js", "import", 2),
                ("./inventory", "require", 4),
                ("./sum.js", "reexport", 5),
                ("./types", "type", 6),
                ("./lazy.js", "dynamic", 7),
            ]
        );
        assert_eq!(facts.imports[0].names, ["default", "quote"]);
        assert_eq!(facts.imports[1].names, ["reserve"]);
        assert!(facts.issues.is_empty(), "{:?}", facts.issues);
    }

    #[test]
    fn reports_non_literal_require_and_import() {
        let facts = scan_module(
            "const m = require(name);\nconst n = await import(path);\nobj.require(x);\n",
        );
        let codes: Vec<_> = facts.issues.iter().map(|i| (i.code, i.line)).collect();
        assert_eq!(codes, [("dynamic-require", 1), ("dynamic-import", 2)]);
    }

    #[test]
    fn tokens_keep_strings_regexes_and_tight_spacing_apart() {
        let facts = scan_module(
            "import{a}from'./a.js';import*as ns from\"./ns.js\";export*from'./all.js';\nconst re = /x\\/*y/g, half = 4 / 2 / 1;\nimport type from './t.js';\nconst s = \"require('./no')\", t = `${import('./no2')}`;\nimport('./dyn.js', { with: {} });\nthrow new errors.DomainError('NOPE');\n",
        );
        let specs: Vec<_> = facts
            .imports
            .iter()
            .map(|i| (i.specifier.as_str(), i.kind.as_str(), i.names.clone()))
            .collect();
        assert_eq!(
            specs,
            [
                ("./a.js", "import", vec!["a".to_string()]),
                ("./ns.js", "import", vec!["*".to_string()]),
                ("./all.js", "reexport", vec!["*".to_string()]),
                ("./t.js", "import", vec!["default".to_string()]),
                ("./dyn.js", "dynamic", vec!["*".to_string()]),
            ]
        );
        assert!(facts.issues.is_empty(), "{:?}", facts.issues);
        assert_eq!(facts.domain_errors, ["NOPE"]);
        let facts = scan_module("const f = require('./p/' + n);\nimport(`./p/${n}`);\n");
        let codes: Vec<_> = facts.issues.iter().map(|i| i.code).collect();
        assert_eq!(codes, ["dynamic-require", "dynamic-import"]);
    }

    #[test]
    fn lists_exports_with_signatures() {
        let facts = scan_module(
            "export async function checkout(cart, { coupon }) {}\nexport const total = (items) => 1;\nexport class Cart {}\nexport interface Line {}\nconst a = 1, b = 2;\nexport { a, b as bee };\nexport default checkout;\n",
        );
        let names: Vec<_> = facts
            .exports
            .iter()
            .map(|e| (e.name.as_str(), e.kind, e.signature.as_deref()))
            .collect();
        assert_eq!(
            names,
            [
                ("Cart", "class", None),
                ("Line", "type", None),
                ("a", "value", None),
                ("bee", "value", None),
                ("checkout", "function", Some("cart, { coupon }")),
                ("default", "value", None),
                ("total", "function", Some("items")),
            ]
        );
    }

    #[test]
    fn lists_commonjs_exports() {
        let facts =
            scan_module("exports.reserve = function (sku, qty) {};\nmodule.exports.stock = 3;\n");
        let names: Vec<_> = facts
            .exports
            .iter()
            .map(|e| (e.name.as_str(), e.signature.as_deref()))
            .collect();
        assert_eq!(names, [("reserve", Some("sku, qty")), ("stock", None)]);
        let facts = scan_module("module.exports = { reserve, stock: 3 };\n");
        let names: Vec<_> = facts.exports.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(names, ["reserve", "stock"]);
    }

    #[test]
    fn joins_and_lists_candidates() {
        assert_eq!(
            join_relative("src/shop/checkout.js", "../lib/./a").as_deref(),
            Some("src/lib/a")
        );
        assert_eq!(join_relative("a.js", "../x"), None);
        let c = resolution_candidates("src/x.js");
        assert_eq!(&c[..3], ["src/x.js", "src/x.ts", "src/x.tsx"]);
    }
}

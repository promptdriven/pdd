// Prompt: prompts/cli/migration-plan.prompt.md

//! Static import and export facts for JavaScript and TypeScript files (ES modules and CommonJS).
//! This is a scanner, not a parser. It splits the text into tokens (so comments, strings, template
//! literals and regular expressions are never read as code), then matches the import forms that
//! name a module with one string literal. Forms it cannot follow are reported, never dropped.

use super::exports::read_exports;
pub use super::tokens::ExportEntry;
use super::tokens::{closing, collapse, is_punct, is_word, lex, unloadable_at, Tok, Token};
use std::collections::BTreeSet;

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
    /// The `names` marked `type`, as in `import { type Line }`. They are gone at run time.
    pub type_names: Vec<String>,
    /// `export * from 'x'`: every name of the module is exported here too.
    pub star: bool,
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
    /// TypeScript that Node's type stripping cannot run, such as an `enum`. Each `text` says why.
    pub unloadable: Vec<ScanIssue>,
    /// Exported names that exist only as types, so Node cannot import them as values.
    pub erased: BTreeSet<String>,
    /// The file is CommonJS, so its default import is the whole of `module.exports`.
    pub commonjs: bool,
    /// `module.exports` spreads another object, so it may hold names that are not in `exports`.
    pub open_exports: bool,
}

pub fn is_source_path(path: &str) -> bool {
    !path.ends_with(".d.ts")
        && !path.ends_with(".d.mts")
        && !path.ends_with(".d.cts")
        && SOURCE_EXTENSIONS.iter().any(|ext| path.ends_with(ext))
}

fn line_at(text: &str, offset: usize) -> usize {
    text[..offset.min(text.len())]
        .bytes()
        .filter(|b| *b == b'\n')
        .count()
        + 1
}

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

/// The names of an import clause marked `type`, such as `Line` in `{ type Line, TAX }`, and the
/// local names they bind.
fn clause_type_names(clause: &str) -> (Vec<String>, Vec<String>) {
    let inner = clause.split_once('{').map_or("", |(_, rest)| rest);
    let inner = inner.split('}').next().unwrap_or("");
    let mut names = Vec::new();
    let mut locals = Vec::new();
    for item in inner.split(',') {
        let words: Vec<&str> = item.split_whitespace().collect();
        if words.len() > 1 && words[0] == "type" && words[1] != "as" {
            names.push(words[1].to_string());
            locals.push(words[words.len() - 1].to_string());
        }
    }
    (names, locals)
}

/// Every local name an import clause binds: `a` and `c` in `a, { b as c }`.
fn clause_locals(clause: &str) -> Vec<String> {
    clause
        .split(['{', '}', ','])
        .filter_map(|item| item.split_whitespace().last())
        .map(str::to_string)
        .collect()
}

/// Names a `require` call binds: `const { a, b: c } = require(…)` takes `a` and `b`; anything
/// else takes the whole module (`*`).
fn require_names(tokens: &[Token], code: &str, at: usize) -> Vec<String> {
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
            clause_names(&code[tokens[o].start..=tokens[close].start])
                .into_iter()
                .map(|n| n.split(':').next().unwrap_or("").trim().to_string())
                .collect()
        }
        _ => whole,
    }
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
    let mut type_imports: BTreeSet<String> = BTreeSet::new();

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
                        type_names: Vec::new(),
                        star: false,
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
                        type_names: Vec::new(),
                        star: false,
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
                    let clause = &code[tokens[clause_start].start..tokens[from].start];
                    let (type_names, type_locals) = clause_type_names(clause);
                    if is_type {
                        type_imports.extend(clause_locals(clause));
                    }
                    type_imports.extend(type_locals);
                    facts.imports.push(ImportRef {
                        specifier: spec.to_string(),
                        kind: if is_type {
                            ImportKind::Type
                        } else {
                            ImportKind::Import
                        },
                        line: line_at(&code, tokens[from + 1].start),
                        names: clause_names(clause),
                        type_names,
                        star: false,
                    });
                }
            }
            "export" => {
                let is_type = is_word(tok(i + 1), "type");
                let at = if is_type { i + 2 } else { i + 1 };
                let mut star = false;
                let mut type_names = Vec::new();
                let (names, after) = if is_punct(tok(at), b'*') {
                    star = !is_word(tok(at + 1), "as");
                    (vec!["*".to_string()], if star { at + 1 } else { at + 3 })
                } else if is_punct(tok(at), b'{') {
                    match closing(&tokens, at) {
                        Some(end) => {
                            let inner_end = tokens[end].start + 1;
                            let clause = &code[tokens[at].start..inner_end];
                            type_names = clause_type_names(clause).0;
                            (clause_names(clause), end + 1)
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
                        type_names,
                        star,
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
                    names: require_names(&tokens, &code, i),
                    type_names: Vec::new(),
                    star: false,
                });
            }
            "enum" | "namespace" | "module" | "constructor" => {
                if let Some(why) = unloadable_at(&tokens, i) {
                    facts.unloadable.push(ScanIssue {
                        code: "node-cannot-load",
                        line: line_at(&code, t.start),
                        text: why.to_string(),
                    });
                }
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

    let read = read_exports(&code, &tokens, &type_imports);
    facts.exports = read.exports;
    facts.erased = read.erased;
    facts.commonjs = read.commonjs;
    facts.open_exports = read.open;
    for (k, why) in read.unloadable {
        facts.unloadable.push(ScanIssue {
            code: "node-cannot-load",
            line: line_at(&code, tokens[k].start),
            text: why.to_string(),
        });
    }
    for import in facts.imports.iter().filter(|i| i.star) {
        let name = format!("*{}", import.specifier);
        if !facts.exports.iter().any(|e| e.name == name) {
            facts.exports.push(ExportEntry {
                name,
                kind: "reexport",
                signature: None,
                returns: None,
                overloads: Vec::new(),
            });
        }
    }
    facts.exports.sort();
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
                ("default", "function", Some("cart, { coupon }")),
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
    fn signatures_match_brackets_and_skip_strings() {
        let facts = scan_module(
            "export function on<T extends (x: T) => void>(event: string, cb: (msg: string) => void, opts: { retries: number } = { retries: 1 }, sep = ')'): Map<string, () => void> {}\nexport const run = async ({ a, b }: Args, ...rest: Array<[number, string]>): Promise<{ ok: boolean }> => ({ ok: true });\nexport const handler: (e: Event) => void = (e) => {};\nexport const pick = (a = 1 < 2) => a;\nexport const sum = (1 + 2);\nexports.load = function (path: string, cb: (err: Error) => void) {};\n",
        );
        let got: Vec<_> = facts
            .exports
            .iter()
            .map(|e| {
                (
                    e.name.as_str(),
                    e.kind,
                    e.signature.as_deref(),
                    e.returns.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            got,
            [
                ("handler", "function", Some("e"), None),
                ("load", "function", Some("path: string, cb: (err: Error) => void"), None),
                (
                    "on",
                    "function",
                    Some("event: string, cb: (msg: string) => void, opts: { retries: number } = { retries: 1 }, sep = ')'"),
                    Some("Map<string, () => void>")
                ),
                ("pick", "function", Some("a = 1 < 2"), None),
                (
                    "run",
                    "function",
                    Some("{ a, b }: Args, ...rest: Array<[number, string]>"),
                    Some("Promise<{ ok: boolean }>")
                ),
                ("sum", "value", None, None),
            ]
        );
    }

    #[test]
    fn finds_typescript_that_node_cannot_strip() {
        let unloadable = |text: &str| -> Vec<(usize, String)> {
            scan_module(text)
                .unloadable
                .into_iter()
                .map(|i| (i.line, i.text))
                .collect()
        };
        assert_eq!(
            unloadable("export enum Status { Open }\nconst enum Dir { Up }\n"),
            [(1, "an enum".to_string()), (2, "an enum".to_string())]
        );
        assert_eq!(
            unloadable("namespace Util { export const x = 1; }\nclass Db { constructor(private url: string) {} }\n"),
            [
                (1, "a namespace that holds values".to_string()),
                (2, "a constructor parameter property".to_string())
            ]
        );
        // Types only: erased, so Node runs them.
        assert!(unloadable("declare enum E { A }\nexport declare const enum F { B }\nnamespace T { export type X = 1; }\ndeclare module 'm' { const y: 1; }\nclass C { constructor(readonly) {} }\nconst e = obj.enum; module.exports = { enum: 1 };\n").is_empty());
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

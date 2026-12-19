// Prompt: prompts/cli/migration-plan.prompt.md

//! Static import and export facts for JavaScript and TypeScript files (ES modules and CommonJS).
//! This is a scanner, not a parser: it blanks comments, then matches the import and export
//! forms that name a module with a string literal. Forms it cannot follow are reported, never
//! dropped.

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

/// Replaces comments with spaces and keeps line breaks, so offsets and line numbers still
/// match. String and template literals are kept, because specifiers live in them.
pub fn blank_comments(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            out.extend_from_slice(b"  ");
            i += 2;
            while i < bytes.len() && !(bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/')) {
                out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            if i < bytes.len() {
                out.extend_from_slice(b"  ");
                i += 2;
            }
        } else if b == b'\'' || b == b'"' || b == b'`' {
            out.push(b);
            i += 1;
            while i < bytes.len() && bytes[i] != b {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    out.push(bytes[i]);
                    i += 1;
                } else if bytes[i] == b'\n' && b != b'`' {
                    break;
                }
                out.push(bytes[i]);
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b {
                out.push(b);
                i += 1;
            }
        } else {
            out.push(b);
            i += 1;
        }
    }
    String::from_utf8(out).unwrap_or_default()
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
    static_import_re,
    r#"(?m)(?:^|[^.\w$])import\s+(type\s+)?(?:([\w$*{}\s,]+?)\s+from\s+)?(['"])([^'"\n]+)['"]"#
);
re!(
    reexport_re,
    r#"(?:^|[^.\w$])export\s+(type\s+)?(\*(?:\s+as\s+[\w$]+)?|\{[^}]*\})\s+from\s+['"]([^'"\n]+)['"]"#
);
re!(
    require_re,
    r#"(?:^|[^.\w$])require\s*\(\s*(['"])([^'"\n]+)['"]\s*\)"#
);
re!(require_any_re, r#"(?:^|[^.\w$])require\s*\(\s*([^)\s]?)"#);
re!(
    dynamic_import_re,
    r#"(?:^|[^.\w$])import\s*\(\s*(['"])([^'"\n]+)['"]\s*\)"#
);
re!(dynamic_any_re, r#"(?:^|[^.\w$])import\s*\(\s*([^)\s]?)"#);
re!(
    require_binding_re,
    r#"(?:const|let|var)\s+(\{[^}]*\}|[\w$]+)\s*=\s*require\s*\(\s*['"]([^'"\n]+)['"]\s*\)"#
);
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
    r#"(?:^|[^.\w$])export\s+(?:declare\s+)?(?:const|let|var)\s+([\w$]+)\s*(?::[^=]+)?=\s*(?:async\s+)?(?:\(([^)]*)\)\s*(?::[^=]+)?=>|([\w$]+)\s*=>|function\s*\*?\s*[\w$]*\s*\(([^)]*)\))?"#
);
re!(
    export_type_re,
    r#"(?:^|[^.\w$])export\s+(?:declare\s+)?(?:interface|type|enum|const\s+enum)\s+([\w$]+)"#
);
re!(export_default_re, r#"(?:^|[^.\w$])export\s+default\s+"#);
re!(
    thrown_re,
    r#"(?:^|[^.\w$])throw\s+new\s+[\w$.]*Error\s*\(\s*['"]([^'"\n]{1,120})['"]"#
);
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

/// Scans one source file.
pub fn scan_module(text: &str) -> ModuleFacts {
    let code = blank_comments(text);
    let mut facts = ModuleFacts::default();

    let mut taken = Vec::new();
    for caps in static_import_re().captures_iter(&code) {
        let whole = caps.get(0).expect("match");
        let spec = caps.get(4).expect("specifier");
        taken.push(spec.start());
        let kind = if caps.get(1).is_some() {
            ImportKind::Type
        } else {
            ImportKind::Import
        };
        facts.imports.push(ImportRef {
            specifier: spec.as_str().to_string(),
            kind,
            line: line_at(&code, whole.end()),
            names: caps
                .get(2)
                .map(|c| clause_names(c.as_str()))
                .unwrap_or_default(),
        });
    }
    for caps in reexport_re().captures_iter(&code) {
        let spec = caps.get(3).expect("specifier");
        if taken.contains(&spec.start()) {
            continue;
        }
        let clause = caps.get(2).expect("clause").as_str();
        let names = if clause.starts_with('*') {
            vec!["*".to_string()]
        } else {
            clause_names(clause)
        };
        facts.imports.push(ImportRef {
            specifier: spec.as_str().to_string(),
            kind: if caps.get(1).is_some() {
                ImportKind::Type
            } else {
                ImportKind::Reexport
            },
            line: line_at(&code, spec.start()),
            names,
        });
    }
    let mut require_names: Vec<(usize, Vec<String>)> = Vec::new();
    for caps in require_binding_re().captures_iter(&code) {
        let spec = caps.get(2).expect("specifier");
        let binding = caps.get(1).expect("binding").as_str();
        let names = if binding.starts_with('{') {
            clause_names(binding)
                .into_iter()
                .map(|n| n.split(':').next().unwrap_or("").trim().to_string())
                .collect()
        } else {
            vec!["*".to_string()]
        };
        require_names.push((spec.start(), names));
    }
    for caps in require_re().captures_iter(&code) {
        let spec = caps.get(2).expect("specifier");
        let names = require_names
            .iter()
            .find(|(at, _)| *at == spec.start())
            .map(|(_, n)| n.clone())
            .unwrap_or_else(|| vec!["*".to_string()]);
        facts.imports.push(ImportRef {
            specifier: spec.as_str().to_string(),
            kind: ImportKind::Require,
            line: line_at(&code, spec.start()),
            names,
        });
    }
    for caps in require_any_re().captures_iter(&code) {
        let first = caps.get(1).map(|m| m.as_str()).unwrap_or("");
        if first != "'" && first != "\"" {
            let at = caps.get(0).expect("match").end();
            facts.issues.push(ScanIssue {
                code: "dynamic-require",
                line: line_at(&code, at),
                text: collapse(
                    code[caps.get(0).expect("match").start()..]
                        .lines()
                        .next()
                        .unwrap_or(""),
                ),
            });
        }
    }
    for caps in dynamic_import_re().captures_iter(&code) {
        let spec = caps.get(2).expect("specifier");
        facts.imports.push(ImportRef {
            specifier: spec.as_str().to_string(),
            kind: ImportKind::Dynamic,
            line: line_at(&code, spec.start()),
            names: vec!["*".to_string()],
        });
    }
    for caps in dynamic_any_re().captures_iter(&code) {
        let first = caps.get(1).map(|m| m.as_str()).unwrap_or("");
        if first != "'" && first != "\"" {
            let at = caps.get(0).expect("match").end();
            facts.issues.push(ScanIssue {
                code: "dynamic-import",
                line: line_at(&code, at),
                text: collapse(
                    code[caps.get(0).expect("match").start()..]
                        .lines()
                        .next()
                        .unwrap_or(""),
                ),
            });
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
            .or_else(|| caps.get(3))
            .or_else(|| caps.get(4))
            .map(|m| m.as_str());
        let kind = if params.is_some() {
            "function"
        } else {
            "value"
        };
        add_export(exports, name, kind, params);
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
    let mut errors: Vec<String> = thrown_re()
        .captures_iter(&code)
        .map(|c| c.get(1).expect("message").as_str().to_string())
        .collect();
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
                ("./types", "type", 6),
                ("./sum.js", "reexport", 5),
                ("./inventory", "require", 4),
                ("./lazy.js", "dynamic", 7),
            ]
        );
        assert_eq!(facts.imports[0].names, ["default", "quote"]);
        assert_eq!(facts.imports[3].names, ["reserve"]);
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

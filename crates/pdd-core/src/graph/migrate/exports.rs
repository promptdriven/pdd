// Prompt: prompts/cli/migration-plan.prompt.md

//! What a JavaScript or TypeScript file exports, and the TypeScript forms Node refuses to load.
//! It reads the tokens from `tokens.rs`. An exported name that is declared elsewhere in the file, as in
//! `export { quote }` or `module.exports = { quote }`, takes the kind and parameters of its
//! declaration, so a change to them reaches every caller.

use super::tokens::{
    annotation_end, closing, collapse, function_tail, function_value, is_punct, is_word,
    match_bracket, skip_space, unloadable_at, ExportEntry, Tok, Token,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Default)]
pub(super) struct ExportFacts {
    pub exports: Vec<ExportEntry>,
    /// Exported names that exist only as types, so they are gone when Node runs the file.
    pub erased: BTreeSet<String>,
    /// Token index and description of each form that Node's type stripping cannot run.
    pub unloadable: Vec<(usize, &'static str)>,
    /// The file assigns `module.exports` or `exports.x` and has no ES module export.
    pub commonjs: bool,
    /// `module.exports = { ...other }`: the file may export names that are not listed.
    pub open: bool,
}

/// One declaration. An overloaded function gives several with the same name.
#[derive(Debug, Clone)]
struct Decl {
    entry: ExportEntry,
    /// False for a function signature without a body, such as an overload.
    body: bool,
    /// Gone when the types are stripped.
    erased: bool,
}

struct Source<'a> {
    code: &'a str,
    tokens: &'a [Token],
}

fn entry(name: &str, kind: &'static str) -> ExportEntry {
    ExportEntry {
        name: name.to_string(),
        kind,
        signature: None,
        returns: None,
        overloads: Vec::new(),
    }
}

fn plain(name: &str, kind: &'static str, erased: bool) -> Decl {
    Decl {
        entry: entry(name, kind),
        body: true,
        erased,
    }
}

fn function(name: &str, params: &str, returns: Option<&str>, body: bool) -> Decl {
    let mut entry = entry(name, "function");
    entry.signature = Some(collapse(params));
    entry.returns = returns.map(collapse).filter(|r| !r.is_empty());
    Decl {
        entry,
        body,
        erased: false,
    }
}

/// One declaration per name. A value wins over a type of the same name. For an overloaded
/// function the first signature is `signature`, the others are `overloads`, and the one with the
/// body is left out, because callers cannot see it.
fn merge(decls: Vec<Decl>) -> BTreeMap<String, Decl> {
    let mut groups: BTreeMap<String, Vec<Decl>> = BTreeMap::new();
    for decl in decls {
        if !decl.entry.name.is_empty() {
            groups
                .entry(decl.entry.name.clone())
                .or_default()
                .push(decl);
        }
    }
    groups
        .into_iter()
        .map(|(name, group)| {
            let first = group.iter().find(|d| d.entry.kind != "type");
            let mut out = first.unwrap_or(&group[0]).clone();
            if out.entry.kind == "function" && !out.body {
                out.entry.overloads = group
                    .iter()
                    .filter(|d| d.entry.kind == "function" && !d.body)
                    .skip(1)
                    .map(|d| {
                        let params = d.entry.signature.as_deref().unwrap_or("");
                        match &d.entry.returns {
                            Some(returns) => format!("({params}): {returns}"),
                            None => format!("({params})"),
                        }
                    })
                    .collect();
            }
            (name, out)
        })
        .collect()
}

impl<'a> Source<'a> {
    fn tok(&self, k: usize) -> Option<&'a Token> {
        self.tokens.get(k)
    }

    fn ident(&self, k: usize) -> Option<&'a str> {
        match self.tok(k) {
            Some(Token {
                tok: Tok::Ident(x), ..
            }) => Some(x),
            _ => None,
        }
    }

    /// A name in an export list or an object: an identifier or a string.
    fn name(&self, k: usize) -> Option<&'a str> {
        match self.tok(k) {
            Some(Token {
                tok:
                    Tok::Str {
                        value,
                        templated: false,
                    },
                ..
            }) => Some(value),
            _ => self.ident(k),
        }
    }

    fn bytes(&self) -> &'a [u8] {
        self.code.as_bytes()
    }

    fn start(&self, k: usize) -> usize {
        self.tok(k).map_or(self.code.len(), |t| t.start)
    }

    /// The offset just after the name or punctuation mark at token `k`.
    fn end(&self, k: usize) -> usize {
        self.start(k) + self.ident(k).map_or(1, str::len)
    }

    /// The first token at or after a byte offset.
    fn token_at(&self, offset: usize) -> usize {
        self.tokens.partition_point(|t| t.start < offset)
    }

    /// The token after the bracket pair that opens at `k`, or `k + 1` for any other token.
    fn after(&self, k: usize) -> usize {
        match self.tokens[k].tok {
            Tok::Punct(b'(' | b'[' | b'{') => {
                closing(self.tokens, k).map_or(self.tokens.len(), |end| end + 1)
            }
            _ => k + 1,
        }
    }

    /// Whether token `k` starts a new line, so a statement may end before it.
    fn new_line(&self, k: usize) -> bool {
        k > 0 && self.code[self.start(k - 1)..self.start(k)].contains('\n')
    }

    /// Whether the value at token `k` is one name and nothing more.
    fn lone_name(&self, k: usize) -> Option<&'a str> {
        let ends = match self.tok(k + 1) {
            None => true,
            Some(next) => {
                matches!(next.tok, Tok::Punct(b';' | b',' | b'}'))
                    || (self.new_line(k + 1) && !matches!(next.tok, Tok::Punct(_)))
            }
        };
        self.ident(k).filter(|_| ends)
    }

    /// The function at byte `at`, just after its name: its parameters, return type and body.
    fn function_at(&self, name: &str, at: usize) -> Decl {
        match function_tail(self.bytes(), at) {
            Some((params, returns, end)) => {
                let body = self.bytes().get(end) == Some(&b'{');
                function(name, &params, returns.as_deref(), body)
            }
            None => plain(name, "function", false),
        }
    }

    /// A class, with the parameters of its constructor as `constructor(…)`.
    fn class_at(&self, name: &str, at: usize) -> Decl {
        let mut out = plain(name, "class", false);
        let b = self.bytes();
        let mut i = at;
        while i < b.len() && b[i] != b'{' {
            i = match b[i] {
                b'(' | b'[' | b'<' => match match_bracket(b, i) {
                    Some(end) => end + 1,
                    None => return out,
                },
                b';' => return out,
                _ => i + 1,
            };
        }
        let open = self.token_at(i);
        if !is_punct(self.tok(open), b'{') {
            return out;
        }
        let mut found = Vec::new();
        let mut k = open + 1;
        while k < self.tokens.len() && !is_punct(self.tok(k), b'}') {
            if self.ident(k) == Some("constructor") && is_punct(self.tok(k + 1), b'(') {
                found.push(self.function_at("constructor", self.end(k)));
            }
            k = self.after(k);
        }
        if let Some(made) = merge(found).remove("constructor") {
            let shape = |params: &str| format!("constructor({params})");
            out.entry.signature = made.entry.signature.as_deref().map(shape);
            let rest = made.entry.overloads.iter();
            out.entry.overloads = rest.map(|o| format!("constructor{o}")).collect();
        }
        out
    }

    /// The names that a pattern such as `{ a, b: c, ...rest }` or `[a, b]` binds.
    fn pattern_names(&self, open: usize, out: &mut Vec<String>) {
        let object = is_punct(self.tok(open), b'{');
        let end = self.after(open) - 1;
        let mut k = open + 1;
        while k < end {
            while is_punct(self.tok(k), b'.') {
                k += 1;
            }
            if object && is_punct(self.tok(k + 1), b':') {
                k += 2;
            }
            if let Some(name) = self.ident(k) {
                out.push(name.to_string());
            } else if is_punct(self.tok(k), b'{') || is_punct(self.tok(k), b'[') {
                self.pattern_names(k, out);
            }
            while k < end && !is_punct(self.tok(k), b',') {
                k = self.after(k);
            }
            k += 1;
        }
    }

    /// The names of `const a = 1, { b } = api`, starting after the keyword.
    fn variables(&self, mut k: usize) -> Vec<Decl> {
        let b = self.bytes();
        let mut out = Vec::new();
        let mut assigned = false;
        while k < self.tokens.len() {
            let mut end = self.start(k) + 1;
            if is_punct(self.tok(k), b'{') || is_punct(self.tok(k), b'[') {
                let mut names = Vec::new();
                self.pattern_names(k, &mut names);
                out.extend(names.iter().map(|name| plain(name, "value", false)));
                end = self.end(self.after(k) - 1);
            } else if let Some(name) = self.ident(k) {
                end = self.end(k);
                let next = b.get(skip_space(b, end));
                // `new Map<string, number>()` has a comma too. A name counts only with a value,
                // a type, or in a list of names without values.
                if !out.is_empty() && assigned && !matches!(next, Some(b'=' | b':')) {
                    break;
                }
                let value = annotation_end(b, end)
                    .filter(|at| b.get(*at) == Some(&b'='))
                    .and_then(|at| function_value(b, at + 1));
                out.push(match value {
                    Some((params, returns)) => function(name, &params, returns.as_deref(), true),
                    None => plain(name, "value", false),
                });
            }
            if let Some(at) = annotation_end(b, end) {
                assigned |= b.get(at) == Some(&b'=');
                end = at.max(end);
            }
            match self.next_variable(self.token_at(end)) {
                Some(next) => k = next,
                None => break,
            }
        }
        out
    }

    /// From inside one variable's value, the token after the comma that ends it, if any.
    fn next_variable(&self, from: usize) -> Option<usize> {
        let mut k = from;
        while let Some(t) = self.tok(k) {
            match t.tok {
                Tok::Punct(b',') => return Some(k + 1),
                Tok::Punct(b';' | b')' | b']' | b'}') => return None,
                // Type arguments, as in `new Map<string, number>()`.
                Tok::Punct(b'<') if k > from && self.ident(k - 1).is_some() => {
                    if let Some(end) = match_bracket(self.bytes(), t.start) {
                        if self.bytes().get(end + 1) == Some(&b'(') {
                            k = self.token_at(end + 1);
                            continue;
                        }
                    }
                }
                Tok::Punct(_) => {}
                // Two values in a row on two lines: the first statement ended.
                _ if k > from
                    && self.new_line(k)
                    && !matches!(self.ident(k), Some("in" | "instanceof"))
                    && self.ends_value(k - 1) =>
                {
                    return None
                }
                _ => {}
            }
            k = self.after(k);
        }
        None
    }

    fn ends_value(&self, k: usize) -> bool {
        match &self.tokens[k].tok {
            Tok::Punct(c) => matches!(c, b')' | b']' | b'}'),
            Tok::Ident(word) => !matches!(
                word.as_str(),
                "new" | "await" | "typeof" | "void" | "delete" | "in" | "instanceof" | "yield"
            ),
            _ => true,
        }
    }

    /// The declarations that start at keyword `k`, such as `function` or `const`.
    fn declared_at(&self, k: usize, declare: bool) -> Vec<Decl> {
        let Some(word) = self.ident(k) else {
            return Vec::new();
        };
        let one = |decl: Decl| {
            vec![Decl {
                erased: decl.erased || declare,
                ..decl
            }]
        };
        let named = self.ident(k + 1);
        match word {
            "function" => {
                let star = is_punct(self.tok(k + 1), b'*') as usize;
                let name = self.ident(k + 1 + star);
                let last = if name.is_some() {
                    k + 1 + star
                } else {
                    k + star
                };
                one(self.function_at(name.unwrap_or(""), self.end(last)))
            }
            "class" => {
                let name = named.filter(|n| !matches!(*n, "extends" | "implements"));
                let last = if name.is_some() { k + 1 } else { k };
                one(self.class_at(name.unwrap_or(""), self.end(last)))
            }
            "const" if named == Some("enum") => self.declared_at(k + 1, declare),
            "const" | "let" | "var" => self.variables(k + 1).into_iter().flat_map(one).collect(),
            // An enum is reported as unloadable where it is declared.
            "enum" => named.map_or(Vec::new(), |n| one(plain(n, "type", false))),
            "interface" => named.map_or(Vec::new(), |n| one(plain(n, "type", true))),
            "namespace" => named.map_or(Vec::new(), |n| {
                one(plain(n, "type", unloadable_at(self.tokens, k).is_none()))
            }),
            "type" if is_punct(self.tok(k + 2), b'=') || is_punct(self.tok(k + 2), b'<') => {
                named.map_or(Vec::new(), |n| one(plain(n, "type", true)))
            }
            _ => Vec::new(),
        }
    }

    /// Everything declared at the top level of the file.
    fn locals(&self) -> BTreeMap<String, Decl> {
        let mut out = Vec::new();
        let mut k = 0;
        while k < self.tokens.len() {
            let member = k > 0 && is_punct(self.tok(k - 1), b'.');
            if !member {
                out.extend(self.declared_at(k, k > 0 && is_word(self.tok(k - 1), "declare")));
            }
            k = self.after(k);
        }
        merge(out)
    }

    /// What a value at token `k` is, exported as `name`.
    fn value_at(&self, name: &str, k: usize, locals: &BTreeMap<String, Decl>) -> Decl {
        if let Some(local) = self.lone_name(k) {
            return local_as(name, local, locals).unwrap_or(plain(name, "value", false));
        }
        if self.ident(k) == Some("class") {
            let mut found = self.declared_at(k, false);
            if let Some(mut class) = found.pop() {
                class.entry.name = name.to_string();
                return class;
            }
        }
        match function_value(self.bytes(), self.start(k)) {
            Some((params, returns)) => function(name, &params, returns.as_deref(), true),
            None => plain(name, "value", false),
        }
    }

    /// The names of `module.exports = { a, b: c, d() {} }`. True when it spreads another object.
    fn object_names(
        &self,
        open: usize,
        locals: &BTreeMap<String, Decl>,
        out: &mut Vec<Decl>,
    ) -> bool {
        let mut spread = false;
        let end = self.after(open) - 1;
        let mut k = open + 1;
        while k < end {
            spread |= is_punct(self.tok(k), b'.');
            let mut getter = false;
            while is_punct(self.tok(k), b'*')
                || (matches!(self.ident(k), Some("async" | "get" | "set"))
                    && (self.name(k + 1).is_some() || is_punct(self.tok(k + 1), b'*')))
            {
                getter |= matches!(self.ident(k), Some("get" | "set"));
                k += 1;
            }
            if let Some(name) = self.name(k) {
                match self.tok(k + 1).map(|t| &t.tok) {
                    Some(Tok::Punct(b':')) => out.push(self.value_at(name, k + 2, locals)),
                    Some(Tok::Punct(b'(')) if getter => out.push(plain(name, "value", false)),
                    Some(Tok::Punct(b'(')) => {
                        out.push(self.function_at(name, self.start(k + 1)));
                    }
                    _ => out.push(self.value_at(name, k, locals)),
                }
            }
            while k < end && !is_punct(self.tok(k), b',') {
                k = self.after(k);
            }
            k += 1;
        }
        spread
    }
}

fn local_as(name: &str, local: &str, locals: &BTreeMap<String, Decl>) -> Option<Decl> {
    let mut decl = locals.get(local)?.clone();
    decl.entry.name = name.to_string();
    Some(decl)
}

/// Reads the exports of one file. `type_imports` are the local names bound by `import type`.
pub(super) fn read_exports(
    code: &str,
    tokens: &[Token],
    type_imports: &BTreeSet<String>,
) -> ExportFacts {
    let src = Source { code, tokens };
    let locals = src.locals();
    let mut facts = ExportFacts::default();
    let mut found: Vec<Decl> = Vec::new();
    let mut commonjs: Vec<Decl> = Vec::new();
    let mut assigns = false;
    let mut esm = false;
    for i in 0..tokens.len() {
        let member = i > 0 && is_punct(src.tok(i - 1), b'.');
        match src.ident(i) {
            Some("export") if !member => {
                let mut k = i + 1;
                if is_punct(src.tok(k), b'=') {
                    facts.unloadable.push((i, "`export =`"));
                    continue;
                }
                let is_type = is_word(src.tok(k), "type")
                    && (is_punct(src.tok(k + 1), b'{') || is_punct(src.tok(k + 1), b'*'));
                k += is_type as usize;
                if is_punct(src.tok(k), b'*') {
                    esm = true;
                    if is_word(src.tok(k + 1), "as") {
                        if let Some(name) = src.name(k + 2) {
                            let kind = if is_type { "type" } else { "reexport" };
                            found.push(plain(name, kind, is_type));
                        }
                    }
                } else if is_punct(src.tok(k), b'{') {
                    esm = true;
                    read_list(
                        &src,
                        k,
                        is_type,
                        &locals,
                        type_imports,
                        &mut found,
                        &mut facts,
                    );
                } else {
                    let default = is_word(src.tok(k), "default");
                    k += default as usize;
                    let mut declare = false;
                    while matches!(src.ident(k), Some("declare" | "abstract" | "async"))
                        && src.ident(k + 1).is_some()
                        && !src.new_line(k + 1)
                    {
                        declare |= src.ident(k) == Some("declare");
                        k += 1;
                    }
                    let mut decls = src.declared_at(k, declare);
                    if default {
                        if decls.is_empty() {
                            // `async` was skipped above, but it does not change the parameters.
                            decls.push(src.value_at("default", k, &locals));
                        }
                        for decl in &mut decls {
                            decl.entry.name = "default".to_string();
                        }
                    }
                    esm |= default || !decls.is_empty();
                    found.extend(decls);
                }
            }
            Some("exports") => {
                let of_module = member && i > 1 && is_word(src.tok(i - 2), "module");
                if member && !of_module {
                    continue;
                }
                let assigned = |k: usize| {
                    is_punct(src.tok(k), b'=')
                        && !matches!(src.bytes().get(src.end(k)), Some(b'=' | b'>'))
                };
                if is_punct(src.tok(i + 1), b'.') && assigned(i + 3) {
                    if let Some(name) = src.ident(i + 2) {
                        assigns = true;
                        commonjs.push(src.value_at(name, i + 4, &locals));
                    }
                } else if of_module && assigned(i + 1) && src.tok(i + 2).is_some() {
                    assigns = true;
                    if is_punct(src.tok(i + 2), b'{') {
                        facts.open |= src.object_names(i + 2, &locals, &mut commonjs);
                    } else {
                        commonjs.push(src.value_at("default", i + 2, &locals));
                    }
                }
            }
            _ => {}
        }
    }
    facts.commonjs = assigns && !esm;
    found.extend(commonjs);
    for (name, decl) in merge(found) {
        if decl.erased {
            facts.erased.insert(name);
        }
        facts.exports.push(decl.entry);
    }
    facts.unloadable.extend(refused_syntax(&src));
    facts
}

/// `export { a, b as c, type D }`, with or without `from`.
fn read_list(
    src: &Source<'_>,
    open: usize,
    all_types: bool,
    locals: &BTreeMap<String, Decl>,
    type_imports: &BTreeSet<String>,
    found: &mut Vec<Decl>,
    facts: &mut ExportFacts,
) {
    let after = src.after(open);
    let from = is_word(src.tok(after), "from");
    let mut k = open + 1;
    while k + 1 < after {
        let mut end = k;
        while end + 1 < after && !is_punct(src.tok(end), b',') {
            end += 1;
        }
        let one_type = is_word(src.tok(k), "type") && end > k + 1 && !is_word(src.tok(k + 1), "as");
        let first = k + one_type as usize;
        if let Some(local) = src.name(first) {
            let renamed = is_word(src.tok(first + 1), "as") && first + 2 < end;
            let name = if renamed { src.name(first + 2) } else { None }.unwrap_or(local);
            if all_types || one_type {
                found.push(plain(name, "type", true));
            } else if from {
                found.push(plain(name, "reexport", false));
            } else {
                let mut decl = local_as(name, local, locals).unwrap_or(plain(name, "value", false));
                if decl.erased || (type_imports.contains(local) && !locals.contains_key(local)) {
                    facts
                        .unloadable
                        .push((first, "a type in an export list without `type`"));
                    decl.erased = false;
                }
                found.push(decl);
            }
        }
        k = end + 1;
    }
}

/// Syntax that type stripping refuses, beyond the declarations `unloadable_at` reads. Only the
/// first decorator and the first cast of a file are reported.
fn refused_syntax(src: &Source<'_>) -> Vec<(usize, &'static str)> {
    let mut out = Vec::new();
    let decorator =
        (0..src.tokens.len()).find(|k| is_punct(src.tok(*k), b'@') && src.ident(*k + 1).is_some());
    out.extend(decorator.map(|k| (k, "a decorator")));
    let cast = (1..src.tokens.len()).find(|k| is_cast(src, *k));
    out.extend(cast.map(|k| (k, "a `<type>value` cast")));
    for k in 0..src.tokens.len() {
        // `import db = require('./db')` and `import Row = Db.Row`, but not `import type X = …`.
        if is_word(src.tok(k), "import")
            && !(k > 0 && is_punct(src.tok(k - 1), b'.'))
            && src.ident(k + 1).is_some()
            && is_punct(src.tok(k + 2), b'=')
        {
            out.push((k, "`import name =`"));
        }
    }
    out
}

/// `<string>value`, where a value is expected. A generic arrow function, `<T>(x: T) => x`, and a
/// function type look alike up to the closing parenthesis.
fn is_cast(src: &Source<'_>, k: usize) -> bool {
    if !is_punct(src.tok(k), b'<') {
        return false;
    }
    let b = src.bytes();
    let expects_value = match &src.tokens[k - 1].tok {
        Tok::Ident(word) => matches!(word.as_str(), "return" | "await" | "typeof" | "throw"),
        Tok::Punct(b'>') => src.start(k - 1) > 0 && b[src.start(k - 1) - 1] == b'=',
        Tok::Punct(c) => matches!(c, b'=' | b'(' | b',' | b'[' | b'?' | b':' | b'&' | b'|'),
        _ => false,
    };
    if !expects_value || src.ident(k + 1).is_none() {
        return false;
    }
    let Some(end) = match_bracket(b, src.start(k)) else {
        return false;
    };
    let next = src.token_at(end + 1);
    match src.tok(next).map(|t| &t.tok) {
        Some(Tok::Punct(b'(')) => {
            let after = src.after(next);
            !is_punct(src.tok(after), b':')
                && !(is_punct(src.tok(after), b'=') && b.get(src.end(after)) == Some(&b'>'))
        }
        Some(Tok::Punct(c)) => matches!(c, b'{' | b'[' | b'<'),
        Some(_) => true,
        None => false,
    }
}

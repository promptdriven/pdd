// Prompt: prompts/cli/migration-plan.prompt.md

//! The tokens of a JavaScript or TypeScript file, and the bracket matching that reads parameter
//! lists and types. Both `js.rs` and `exports.rs` build on it.

/// One exported name and, for functions, its parameter list.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExportEntry {
    pub name: String,
    /// `function`, `class`, `value`, `type` or `reexport`.
    pub kind: &'static str,
    pub signature: Option<String>,
    /// A TypeScript return type annotation, when the function has one.
    pub returns: Option<String>,
    /// The other signatures of an overloaded function, in the order written, such as
    /// `(lines: string[]): number`.
    pub overloads: Vec<String>,
}

/// One token of the source text. Strings keep their raw contents; everything else that is not
/// a name or a punctuation mark is `Other` (numbers, regular expressions).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Tok {
    Ident(String),
    Punct(u8),
    Str { value: String, templated: bool },
    Other,
}

#[derive(Debug, Clone)]
pub(super) struct Token {
    pub(super) tok: Tok,
    pub(super) start: usize,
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
pub(super) fn lex(text: &str) -> (String, Vec<Token>) {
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
    // A byte order mark is not part of the first word.
    let mut i = if text.starts_with('\u{feff}') { 3 } else { 0 };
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

pub(super) fn collapse(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

pub(super) fn is_punct(t: Option<&Token>, c: u8) -> bool {
    matches!(t, Some(Token { tok: Tok::Punct(p), .. }) if *p == c)
}

pub(super) fn is_word(t: Option<&Token>, w: &str) -> bool {
    matches!(t, Some(Token { tok: Tok::Ident(x), .. }) if x == w)
}

/// The index of the token that closes the bracket opened at `open`.
pub(super) fn closing(tokens: &[Token], open: usize) -> Option<usize> {
    let (o, c) = match tokens[open].tok {
        Tok::Punct(b'{') => (b'{', b'}'),
        Tok::Punct(b'(') => (b'(', b')'),
        Tok::Punct(b'[') => (b'[', b']'),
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

/// Whether the declaration at token `i` is TypeScript that Node's type stripping cannot run:
/// an `enum`, a `namespace` that holds values, or a constructor parameter property such as
/// `constructor(private db: Db)`. Each needs code generated by a compiler. `declare` forms are
/// types only, so they are fine.
pub(super) fn unloadable_at(tokens: &[Token], i: usize) -> Option<&'static str> {
    let tok = |k: usize| tokens.get(k);
    let declared = |k: usize| {
        let mut k = k;
        while k > 0 {
            k -= 1;
            match &tokens[k].tok {
                Tok::Ident(x) if x == "declare" => return true,
                Tok::Ident(x) if matches!(x.as_str(), "export" | "const" | "default") => {}
                _ => return false,
            }
        }
        false
    };
    let Tok::Ident(word) = &tokens[i].tok else {
        return None;
    };
    match word.as_str() {
        "enum" => {
            let named = matches!(
                tok(i + 1),
                Some(Token {
                    tok: Tok::Ident(_),
                    ..
                })
            );
            (named && is_punct(tok(i + 2), b'{') && !declared(i)).then_some("an enum")
        }
        "namespace" | "module" => {
            // `namespace A.B { … }`: the body starts after the dotted name.
            let mut k = i + 1;
            while matches!(
                tok(k),
                Some(Token {
                    tok: Tok::Ident(_),
                    ..
                })
            ) {
                if is_punct(tok(k + 1), b'.') {
                    k += 2;
                } else {
                    k += 1;
                    break;
                }
            }
            if k == i + 1 || !is_punct(tok(k), b'{') || declared(i) {
                return None;
            }
            let end = closing(tokens, k)?;
            let holds_values = tokens[k..end].iter().any(|t| {
                matches!(&t.tok, Tok::Ident(x) if matches!(x.as_str(), "const" | "let" | "var" | "function" | "class" | "enum"))
            });
            holds_values.then_some("a namespace that holds values")
        }
        "constructor" if is_punct(tok(i + 1), b'(') => {
            let end = closing(tokens, i + 1)?;
            let property = (i + 2..end).any(|k| {
                matches!(&tokens[k].tok, Tok::Ident(x) if matches!(x.as_str(), "public" | "private" | "protected" | "readonly"))
                    && (is_punct(tok(k - 1), b'(') || is_punct(tok(k - 1), b','))
                    && matches!(tok(k + 1), Some(Token { tok: Tok::Ident(_), .. }))
            });
            property.then_some("a constructor parameter property")
        }
        _ => None,
    }
}

// Bracket matching over the comment-free text, for parameter lists and type annotations. A
// parameter such as `cb: (msg: string) => void` holds its own parentheses and an arrow, so a
// list ends only at its matching `)`, never at the first one.

/// The index just after the string or template literal that starts at `i`.
fn skip_quoted(b: &[u8], i: usize) -> usize {
    let quote = b[i];
    let mut j = i + 1;
    let mut depth = 0usize;
    while j < b.len() {
        let c = b[j];
        if c == b'\\' {
            j += 2;
            continue;
        }
        if quote == b'`' {
            if depth == 0 && c == b'`' {
                return j + 1;
            }
            if c == b'$' && b.get(j + 1) == Some(&b'{') {
                depth += 1;
                j += 2;
                continue;
            }
            if depth > 0 && c == b'{' {
                depth += 1;
            } else if depth > 0 && c == b'}' {
                depth -= 1;
            }
        } else if c == quote || c == b'\n' {
            return j + 1;
        }
        j += 1;
    }
    b.len()
}

/// Whether the `>` at `i` is the end of an arrow `=>`, not a closing angle bracket.
fn is_arrow_head(b: &[u8], i: usize) -> bool {
    i > 0 && b[i - 1] == b'='
}

/// The index of the bracket that closes the one at `open`: `(`, `[`, `{` or `<`. Strings are
/// skipped, and the `>` of an arrow does not close an angle bracket.
pub(super) fn match_bracket(b: &[u8], open: usize) -> Option<usize> {
    let mut stack: Vec<u8> = Vec::new();
    let mut i = open;
    while i < b.len() {
        let c = b[i];
        match c {
            b'\'' | b'"' | b'`' => {
                i = skip_quoted(b, i);
                continue;
            }
            b'(' | b'[' | b'{' => stack.push(c),
            // Inside parentheses or braces, `<` may be a comparison; only an angle bracket
            // that opens the walk, or sits directly in one, is tracked.
            b'<' if stack.last().is_none_or(|t| *t == b'<') => stack.push(c),
            b'>' if !is_arrow_head(b, i) && stack.last() == Some(&b'<') => {
                stack.pop();
            }
            b')' | b']' | b'}' => {
                let want = match c {
                    b')' => b'(',
                    b']' => b'[',
                    _ => b'{',
                };
                while stack.last() == Some(&b'<') {
                    stack.pop();
                }
                if stack.pop() != Some(want) {
                    return None;
                }
            }
            _ => {}
        }
        if stack.is_empty() {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub(super) fn skip_space(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && b[i].is_ascii_whitespace() {
        i += 1;
    }
    i
}

fn word_at(b: &[u8], i: usize, word: &str) -> bool {
    let w = word.as_bytes();
    b.len() >= i + w.len()
        && &b[i..i + w.len()] == w
        && b.get(i + w.len()).is_none_or(|c| !is_ident_byte(*c))
}

/// Whether a new statement starts at `i`, so a type on the line before it has ended.
fn starts_declaration(b: &[u8], i: usize) -> bool {
    [
        "export",
        "function",
        "async",
        "declare",
        "const",
        "let",
        "var",
        "class",
        "import",
        "interface",
        "type",
        "constructor",
    ]
    .iter()
    .any(|word| word_at(b, i, word))
}

/// A parameter list without its parentheses, spaces collapsed and a trailing comma removed.
fn params_text(b: &[u8], open: usize, close: usize) -> String {
    let inner = String::from_utf8_lossy(&b[open + 1..close]);
    collapse(&inner)
        .trim_end_matches(',')
        .trim_end()
        .to_string()
}

/// Reads a type from `start` up to a stop at bracket depth zero: `{` or `;` for a function
/// body (`body`), or the arrow `=>` otherwise. A `{` where a type is expected (at the start,
/// or after `|`, `&`, `,`, `:`, `=>`) is an object type, not a body. Returns the type and the
/// index of the stop.
fn read_type(b: &[u8], start: usize, body: bool) -> Option<(String, usize)> {
    let mut i = skip_space(b, start);
    let from = i;
    while i < b.len() {
        let c = b[i];
        let so_far = String::from_utf8_lossy(&b[from..i]).trim_end().to_string();
        let expecting =
            so_far.is_empty() || so_far.ends_with(['|', '&', ',', ':']) || so_far.ends_with("=>");
        match c {
            b'\'' | b'"' | b'`' => {
                i = skip_quoted(b, i);
                continue;
            }
            b'{' if body && !expecting => break,
            b';' if body => break,
            // An overload without a semicolon ends where the next declaration starts.
            b'\n' if body && !expecting && starts_declaration(b, skip_space(b, i)) => break,
            b'=' if !body && b.get(i + 1) == Some(&b'>') && !expecting => break,
            b'(' | b'[' | b'{' | b'<' => {
                i = match_bracket(b, i)? + 1;
                continue;
            }
            b')' | b']' | b'}' => return None,
            _ => {}
        }
        i += 1;
    }
    let text = collapse(&String::from_utf8_lossy(&b[from..i]));
    Some((text, i))
}

/// After a function's name: optional type parameters, the parameter list, and an optional
/// return type before the body. Also returns the index of what follows: `{` when it has a body.
pub(super) fn function_tail(b: &[u8], at: usize) -> Option<(String, Option<String>, usize)> {
    let mut i = skip_space(b, at);
    if b.get(i) == Some(&b'<') {
        i = skip_space(b, match_bracket(b, i)? + 1);
    }
    if b.get(i) != Some(&b'(') {
        return None;
    }
    let close = match_bracket(b, i)?;
    let params = params_text(b, i, close);
    let j = skip_space(b, close + 1);
    if b.get(j) != Some(&b':') {
        return Some((params, None, j));
    }
    Some(match read_type(b, j + 1, true) {
        Some((returns, end)) => (params, Some(returns), end),
        None => (params, None, b.len()),
    })
}

/// The index just after a variable's type annotation (`: T`), or `at` when there is none. A
/// type may hold arrows, so it ends at a `=` at depth zero that is not part of `=>`.
pub(super) fn annotation_end(b: &[u8], at: usize) -> Option<usize> {
    let mut i = skip_space(b, at);
    if b.get(i) != Some(&b':') {
        return Some(i);
    }
    i += 1;
    while i < b.len() {
        match b[i] {
            b'\'' | b'"' | b'`' => {
                i = skip_quoted(b, i);
                continue;
            }
            b'(' | b'[' | b'{' | b'<' => {
                i = match_bracket(b, i)? + 1;
                continue;
            }
            b'=' if b.get(i + 1) == Some(&b'>') => i += 1,
            b'=' => return Some(i),
            b';' | b')' | b']' | b'}' => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

/// The parameters and return type of a function value after `=`: `async (a: T): R => …`,
/// `x => …`, or `function name(a) {…}`. `None` when the value is not a function.
pub(super) fn function_value(b: &[u8], at: usize) -> Option<(String, Option<String>)> {
    let mut i = skip_space(b, at);
    if word_at(b, i, "async") {
        i = skip_space(b, i + 5);
    }
    if word_at(b, i, "function") {
        i = skip_space(b, i + 8);
        if b.get(i) == Some(&b'*') {
            i = skip_space(b, i + 1);
        }
        while i < b.len() && is_ident_byte(b[i]) {
            i += 1;
        }
        return function_tail(b, i).map(|(params, returns, _)| (params, returns));
    }
    if b.get(i) == Some(&b'<') {
        i = skip_space(b, match_bracket(b, i)? + 1);
    }
    if b.get(i) == Some(&b'(') {
        let close = match_bracket(b, i)?;
        let params = params_text(b, i, close);
        let j = skip_space(b, close + 1);
        let (returns, arrow) = if b.get(j) == Some(&b':') {
            let (t, stop) = read_type(b, j + 1, false)?;
            (Some(t), stop)
        } else {
            (None, j)
        };
        return (b.get(arrow) == Some(&b'=') && b.get(arrow + 1) == Some(&b'>'))
            .then_some((params, returns));
    }
    let from = i;
    while i < b.len() && is_ident_byte(b[i]) {
        i += 1;
    }
    let j = skip_space(b, i);
    (i > from && b.get(j) == Some(&b'=') && b.get(j + 1) == Some(&b'>'))
        .then(|| (String::from_utf8_lossy(&b[from..i]).into_owned(), None))
}

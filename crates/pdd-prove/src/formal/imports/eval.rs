//! Static evaluation of subprocess command expressions into path-like values.

use super::*;

/// Byte offset just past the bracket that closes the one opening at `open`, or the end of
/// `code` when it is never closed.
pub(super) fn matching_close(code: &str, open: usize) -> usize {
    find_matching_close(code, open).unwrap_or(code.len())
}

/// Byte offset just past the bracket that closes the one opening at `open`, or `None` when it
/// is never closed. The byte before a returned offset is always that ASCII closing bracket,
/// so `offset - 1` is a valid `str` slice end.
pub(super) fn find_matching_close(code: &str, open: usize) -> Option<usize> {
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
pub(super) fn matching_open(code: &str, close: usize) -> Option<usize> {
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
pub(super) fn expression_end(code: &str, start: usize) -> usize {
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
pub(super) fn split_top_level(text: &str, sep: u8) -> Vec<&str> {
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
pub(super) fn split_items(body: &str) -> Vec<&str> {
    let mut items = split_top_level(body, b',');
    if items.last().is_some_and(|s| s.is_empty()) {
        items.pop();
    }
    items
}

pub(super) fn is_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The statically known value of an expression that builds a subprocess command.
#[derive(Debug, Clone)]
pub(super) enum CmdValue {
    Text(String),
    List(Vec<CmdValue>),
    Unknown,
}

impl CmdValue {
    pub(super) fn texts(&self, out: &mut Vec<String>) {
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
pub(super) fn join_path(segments: impl IntoIterator<Item = CmdValue>) -> CmdValue {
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
pub(super) fn concat_values(values: Vec<CmdValue>) -> CmdValue {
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
pub(super) const TRANSPARENT_METHODS: &[&str] = &[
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
pub(super) const WRAPPER_CALLS: &[&str] = &[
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
pub(super) const PATH_JOIN_CALLS: &[&str] = &[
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
pub(super) struct CmdEvaluator<'a> {
    pub(super) code: &'a str,
    pub(super) strings: &'a [String],
    pub(super) language: &'a str,
}

impl CmdEvaluator<'_> {
    const MAX_DEPTH: usize = 8;

    pub(super) fn literal(&self, expr: &str) -> Option<String> {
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
    pub(super) fn strip_transparent(expr: &str) -> Option<&str> {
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

    pub(super) fn eval(&self, expr: &str, at: usize, depth: usize) -> CmdValue {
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
    pub(super) fn collection_items<'e>(&self, expr: &'e str) -> Option<Vec<&'e str>> {
        static GO_SLICE_RE: OnceLock<Regex> = OnceLock::new();
        let go_slice =
            GO_SLICE_RE.get_or_init(|| Regex::new(r"^\[\]\s*[A-Za-z_][\w.]*\s*\{").expect("re"));
        let body_start = if let Some(m) = go_slice.find(expr) {
            m.end() - 1
        } else if expr.starts_with('[') || expr.starts_with('(') {
            0
        } else {
            let rest = expr.strip_prefix("vec!")?;
            expr.len() - rest.trim_start().len()
        };
        if find_matching_close(expr, body_start) != Some(expr.len()) {
            return None;
        }
        Some(split_items(&expr[body_start + 1..expr.len() - 1]))
    }

    pub(super) fn eval_call(
        &self,
        callee: &str,
        args: &[&str],
        at: usize,
        depth: usize,
    ) -> CmdValue {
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
    pub(super) fn resolve_variable(&self, name: &str, at: usize, depth: usize) -> CmdValue {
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
    pub(super) fn latest_unknown_binding(&self, name: &str, at: usize) -> Option<usize> {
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
    pub(super) fn in_scope(&self, def_at: usize, use_at: usize) -> bool {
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

pub(super) fn join_texts(items: &[CmdValue], sep: &str) -> CmdValue {
    items
        .iter()
        .map(|v| match v {
            CmdValue::Text(t) => Some(t.as_str()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
        .map_or(CmdValue::Unknown, |parts| CmdValue::Text(parts.join(sep)))
}

pub(super) fn line_indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Byte offset of the `def`/`class` line whose body holds byte `pos`, or `None` at module level.
pub(super) fn python_enclosing_scope(code: &str, pos: usize) -> Option<usize> {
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

//! Subprocess call discovery and resolution of the production files they execute.

use super::*;

/// Which arguments of a subprocess call carry the executable and its argv.
#[derive(Clone, Copy)]
pub(super) enum CommandArgs {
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
pub(super) struct SubprocessCall {
    at: usize,
    open: usize,
    kind: CommandArgs,
}

/// How the words of one command value are read.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum ArgMode {
    /// Each argv item is one whole word.
    Argv,
    /// A shell command string: its words are split at whitespace.
    Shell,
}

/// `child_process` functions that run a command, with the arguments that carry it.
pub(super) const JS_CHILD_PROCESS_CALLS: &[(&str, CommandArgs)] = &[
    ("execFileSync", CommandArgs::FileAndArgv),
    ("execFile", CommandArgs::FileAndArgv),
    ("spawnSync", CommandArgs::FileAndArgv),
    ("spawn", CommandArgs::FileAndArgv),
    ("execSync", CommandArgs::ShellString),
];

pub(super) fn js_child_process_kind(name: &str) -> Option<CommandArgs> {
    JS_CHILD_PROCESS_CALLS
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(_, kind)| *kind)
}

pub(super) fn is_child_process_module(spec: &str) -> bool {
    matches!(spec, "child_process" | "node:child_process")
}

/// Local names bound to the `child_process` module, as built by [`js_child_process_bindings`].
pub(super) struct JsChildProcessBindings {
    /// Function aliases: `local -> exported name`.
    functions: Vec<(String, &'static str)>,
    /// Namespace objects (`import * as cp`, `const cp = require(..)`).
    namespaces: HashSet<String>,
    /// Byte offsets of the `require` declarations that create these bindings.
    declarations: HashSet<usize>,
}

/// Local names bound to the `child_process` module: function aliases (`local -> exported
/// name`) and namespace objects (`import * as cp`, `const cp = require(..)`).
pub(super) fn js_child_process_bindings(lexed: &LexedSource) -> JsChildProcessBindings {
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

pub(super) fn is_js_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

/// JavaScript calls to `child_process` functions. A bare call counts only when its name was
/// imported or required from `child_process`; a member call only on a `child_process`
/// namespace. A local function that happens to be named `spawn` never counts.
pub(super) fn js_subprocess_calls(lexed: &LexedSource) -> Vec<SubprocessCall> {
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
pub(super) fn native_subprocess_calls(code: &str) -> Vec<SubprocessCall> {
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

pub(super) fn skip_ascii_ws(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    i
}

/// Arguments of the `.arg(..)` / `.args(..)` calls in the method chain that starts at byte
/// `start` (just after a receiver), each with the byte offset of its call. Returns the byte
/// offset where the chain ends.
pub(super) fn rust_chain_args<'c>(
    code: &'c str,
    start: usize,
    out: &mut Vec<(&'c str, usize)>,
) -> usize {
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
pub(super) fn rust_command_binding(code: &str, at: usize) -> Option<&str> {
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
pub(super) fn rust_command_variable_args<'c>(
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
pub(super) fn brace_depth_change(bytes: &[u8]) -> i32 {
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
pub(super) fn enclosing_brace(bytes: &[u8], pos: usize) -> Option<usize> {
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
pub(super) fn subprocess_command_values(
    lexed: &LexedSource,
    language: &str,
) -> Vec<(CmdValue, ArgMode)> {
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
pub(super) fn shell_words(text: &str) -> Vec<String> {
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
pub(super) fn command_words(value: &CmdValue, mode: ArgMode, out: &mut Vec<String>) {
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
pub(in crate::formal) fn resolve_subprocess_production_targets(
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
pub(super) fn python_block_end(code: &str, header_start: usize, header_end: usize) -> usize {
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
pub(super) fn enclosing_open(code: &str, pos: usize) -> Option<usize> {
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
pub(super) fn block_after(code: &str, from: usize) -> Option<(usize, usize)> {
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
pub(super) fn body_end(code: &str, from: usize) -> usize {
    let start = skip_ascii_ws(code.as_bytes(), from);
    if code.as_bytes().get(start) == Some(&b'{') {
        matching_close(code, start)
    } else {
        expression_end(code, start)
    }
}

pub(super) fn python_unknown_bindings(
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

pub(super) fn rust_unknown_bindings(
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

pub(super) fn js_unknown_bindings(
    ev: &CmdEvaluator<'_>,
    name: &str,
    at: usize,
    note: &mut dyn FnMut(usize),
) {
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

pub(super) fn go_unknown_bindings(code: &str, name: &str, at: usize, note: &mut dyn FnMut(usize)) {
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

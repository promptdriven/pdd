// Prompt: prompts/cli/prose-operations.prompt.md

use crate::discovery::PromptRead;
use regex::Regex;
use serde_json::Value;
use std::collections::BTreeSet;
use std::sync::LazyLock;

// Keep these patterns and the section scan aligned with Prompt Runtime's
// prompt_runtime/prose_calls.py, as exercised by the shared fixtures.
macro_rules! patterns {
    ($($name:ident = $pattern:literal;)*) => {
        $(static $name: LazyLock<Regex> = LazyLock::new(|| Regex::new($pattern).unwrap());)*
    };
}

patterns! {
    PDD_INTERFACE = r"(?is)<pdd-interface\b[^>]*>.*?</pdd-interface>";
    LEGACY_INTERFACE_JSON = r"(?is)<pdd-interface>(.*?)</pdd-interface>";
    DETAILS_INTERFACE = r"(?is)<details\b[^>]*>\s*<summary\b[^>]*>\s*(?:<strong\b[^>]*>\s*)?Runtime\s+interface(?:\s*:\s*[^<]+?)?\s*(?:</strong\s*>\s*)?(?:\s*:\s*[^<]+?)?\s*</summary\s*>\s*```json\b.*?```\s*</details\s*>";
    LINE_ENDING = r"\r\n|[\n\r\x0b\x0c\x1c-\x1e\x{85}\x{2028}\x{2029}]";
    FENCE = r"^ {0,3}(`{3,}|~{3,})(.*)$";
    HEADING = r"^ {0,3}(#{1,6})[ \t]+(.+?)[ \t]*$";
    HEADING_CLOSE = r"[ \t]+#+[ \t]*$";
    DETAILS_CLOSE = r"(?i)^ {0,3}</details\s*>$";
    OPS_SECTION = r"(?i)^(?:public[ \t]+)?(?:operations|interface|api|commands|functions|methods|handlers|triggers)\b";
    INTERFACE_SECTION = r"(?i)^(?:public[ \t]+)?interface$";
    NON_OP_SUBHEADING = r"(?i)^(?:(?:peer|child|prompt)[ \t]+)?(?:calls|ports|external[ \t]+ports|port[ \t]+bindings|resources|tools|controls?|routes?|screen[ \t]+state|shared[ \t]+state|errors?|error[ \t]+codes?|dependencies|limits|conventions|notes?|examples?|state|storage|environment|cli|routing|behavior|subcommands?|inputs?|outputs?|returns?|side[ \t]+effects?|error[ \t]+handling|validation|invariants?|overview|summary|contracts?|schemas?|types?)\b";
    INTERFACE_NON_OP_SUBHEADING = r"(?i)^(?:(?:peer|child|prompt)[ \t]+)?(?:calls|ports|external[ \t]+ports|port[ \t]+bindings|resources|tools|screen[ \t]+state|shared[ \t]+state|errors?|error[ \t]+codes?|dependencies|limits|conventions|notes?|examples?|state|storage|environment|cli|routing|behavior|subcommands?|inputs?|outputs?|returns?|side[ \t]+effects?|error[ \t]+handling|validation|invariants?|overview|summary|contracts?|schemas?|types?)\b";
    INTERFACE_CONTAINER_SUBHEADING = r"(?i)^(?:public[ \t]+)?(?:operations?|commands?|controls?|routes?|triggers?)$";
    OP_HEADING = r"^(?:Operation[ \t]+)?`?([A-Za-z][A-Za-z0-9_.-]{1,63})(?:\s*\([^)]*\))?`?(?:\s*\([^)]*\))?(?:[ \t]*[:—–-].*)?$";
    BACKTICK_H3_OP = r"^`([a-z][a-z0-9_]{1,63})(?:\s*\([^)]*\))?`$";
    NON_OP_TABLE = r"(?i)^(?:fields?|param(?:eter)?s?|arg(?:ument)?s?|inputs?|outputs?|errors?|codes?|exit[ \t]+codes?|ports?|resources?|calls?|controls?|routes?|tag#id|status(?:es)?|flags?|options?|keys?|propert(?:y|ies)|env(?:ironment)?|var(?:iable)?s?|types?|returns?|results?|states?|headers?|columns?|examples?|cases?|scenarios?|rules?|checks?|constraints?|targets?)\b";
    INTERFACE_NON_OP_TABLE = r"(?i)^(?:fields?|param(?:eter)?s?|arg(?:ument)?s?|inputs?|outputs?|errors?|codes?|exit[ \t]+codes?|ports?|resources?|calls?|status(?:es)?|flags?|options?|keys?|propert(?:y|ies)|env(?:ironment)?|var(?:iable)?s?|types?|returns?|results?|states?|headers?|columns?|examples?|cases?|scenarios?|rules?|checks?|constraints?|targets?)\b";
    INTERFACE_FLEX_TABLE = r"(?i)^(?:commands?|controls?|routes?|triggers?)\b";
    INTERFACE_ROUTE_TABLE = r"(?i)^routes?\b";
    BACKTICKED_ENTRY = r"^`([^`\r\n]+)`(?:[ \t]*(?:->|=>|→).*)?$";
    TABLE_SEPARATOR = r"^[ \t]*:?-{1,}:?[ \t]*$";
    TICKED_CELL = r"^`([A-Za-z_][A-Za-z0-9_.-]{0,63})(?:[ \t]*\([^)]*\))?`(?:[ \t]*(?:\([^)]*\))?(?:[ \t]*(?:->|=>|→).*)?)?$";
    PLAIN_CELL = r"^([A-Za-z_][A-Za-z0-9_.-]{0,63})(?:\([^)]*\))?$";
    LIST_BULLET = r"^([ \t]*)(?:[-*+]|\p{Nd}+\.)[ \t]+(.*)$";
    CALLS_FIELD = r"(?i)^[ \t]*(?:[-*+][ \t]+)?(?:\*\*)?(?:(?:Peer|Child|Prompt)[ \t]+)?Calls(?:\*\*)?[ \t]*:";
    PORTS_FIELD = r"(?i)^[ \t]*(?:[-*+][ \t]+)?(?:\*\*)?(?:(?:External|Resource)[ \t]+)?(?:Ports|Resources)(?:\*\*)?[ \t]*:";
    OPS_FIELD = r"(?i)^([ \t]*)(?:[-*+][ \t]+)?(?:\*\*)?(?:Public[ \t]+)?(?:Operations?|Commands?|Exports?)(?:\*\*)?[ \t]*:[ \t]*(?:\*\*)?[ \t]*(.*)$";
    FIELD_LABEL_BULLET = r"(?i)^[ \t]*[-*+][ \t]+(?:\*\*)?(?:Inputs?|Outputs?|Returns?|Result|Errors?|Calls|Peer[ \t]+calls|Child[ \t]+calls|Prompt[ \t]+calls|Ports|Resources|Side[ \t]+effects?|Notes?|Arguments?|Parameters?|Behavior|Example|Examples|Purpose|Preconditions?|Postconditions?|Requires?|Produces?|Writes?|Reads?|State|Env|Environment|Exit[ \t]+codes?|Flags?|Options?)(?:\*\*)?[ \t]*:";
    OP_BULLET = r"^[ \t]*[-*+][ \t]+(?:Operation[ \t]+)?(?:\*\*)?`([A-Za-z][A-Za-z0-9_.-]{1,63})(?:\s*\([^)]*\))?`(?:\*\*)?";
    INTERFACE_CALL_BULLET = r"^[ \t]*[-*+][ \t]+(?:Operation[ \t]+)?(?:\*\*)?([A-Za-z_][A-Za-z0-9_.-]{0,63})\([^()\r\n]*\)(?:\*\*)?(?:$|[ \t—–\-:→]|=>)";
    INTERFACE_BACKTICK_BULLET = r"^[ \t]*[-*+][ \t]+(?:Operation[ \t]+)?(?:\*\*)?`([A-Za-z][A-Za-z0-9_.-]{1,63})(?:\([^()\r\n]*\))?`(?:\([^()\r\n]*\))?(?:\*\*)?(?:$|[ \t—–\-:→]|=>)";
    OP_SPAN = r"`([A-Za-z][A-Za-z0-9_.-]{1,63})(?:\s*\([^)]*\))?`";
    BARE_OP = r"^[A-Za-z][A-Za-z0-9_-]{1,63}$";
    INLINE_OP = r"(?i)\b(?:Operation|Export|Exposes?)[ \t]+`([A-Za-z][A-Za-z0-9_.-]{1,63})(?:\s*\([^)]*\))?`";
    INLINE_SPAN = r"(?i)`(?:export|operation)[ \t]+([A-Za-z_$][\p{L}\p{N}_$-]{0,63})(?:[ \t]*\([^)]*\))?`";
    INLINE_SIGNATURE = r"(?i)\b(?:export|operation)[ \t]+([A-Za-z_$][\p{L}\p{N}_$-]{0,63})\(";
    MAIN_CLI = r"`?main\s*\(\s*(?:\{\s*)?argv\b";
    CODE_SIGNATURE = r"^[ \t]*(?:async[ \t]+)?(?:def|function)[ \t]+([A-Za-z][A-Za-z0-9_]{1,63})\s*\(";
}

const HEADER_WORDS: &[&str] = &[
    "operation",
    "operations",
    "op",
    "ops",
    "name",
    "names",
    "method",
    "methods",
    "port",
    "ports",
    "input",
    "inputs",
    "output",
    "outputs",
    "command",
    "commands",
    "field",
    "fields",
    "parameter",
    "parameters",
    "param",
    "params",
    "error",
    "errors",
    "status",
    "type",
    "types",
    "description",
    "call",
    "calls",
    "target",
    "targets",
    "action",
    "actions",
    "handler",
    "handlers",
    "function",
    "functions",
    "entry",
    "entries",
    "signature",
    "endpoint",
    "endpoints",
    "export",
    "exports",
    "return",
    "returns",
    "result",
    "none",
    "na",
    "null",
];

fn trim(text: &str) -> &str {
    text.trim_matches(|ch: char| ch.is_whitespace() || matches!(ch, '\u{1c}'..='\u{1f}'))
}

fn add_candidate(ops: &mut BTreeSet<String>, name: &str) {
    if name.chars().count() >= 2
        && !HEADER_WORDS.contains(&name.to_lowercase().as_str())
        && ![".md", ".json", ".py", ".js", ".ts", ".mjs", ".svg"]
            .iter()
            .any(|suffix| name.ends_with(suffix))
        && (!name.contains('.') || name.starts_with(|ch: char| ch.is_uppercase()))
    {
        ops.insert(name.to_owned());
    }
}

fn add_matches(ops: &mut BTreeSet<String>, pattern: &Regex, line: &str) {
    for captures in pattern.captures_iter(line) {
        add_candidate(ops, &captures[1]);
    }
}

fn prose_lines(source: &str, strict_fences: bool) -> Vec<&str> {
    let source = if strict_fences {
        source.trim_start_matches('\u{feff}')
    } else {
        source
    };
    let mut lines = Vec::new();
    let mut frontmatter = false;
    let mut fence: Option<(u8, usize)> = None;
    for (index, line) in LINE_ENDING.split(source).enumerate() {
        if index == 0 && trim(line) == "---" {
            frontmatter = true;
        }
        if frontmatter {
            lines.push("");
            if index > 0 && matches!(trim(line), "---" | "...") {
                frontmatter = false;
            }
            continue;
        }
        let marker = FENCE.captures(line);
        if let Some((character, length)) = fence {
            lines.push("");
            if let Some(marker) = marker {
                if marker[1].as_bytes()[0] == character
                    && marker[1].len() >= length
                    && trim(&marker[2]).is_empty()
                {
                    fence = None;
                }
            }
        } else if let Some(marker) = marker {
            let ch = marker[1].as_bytes()[0];
            if !strict_fences || ch != b'`' || !marker[2].contains('`') {
                fence = Some((ch, marker[1].len()));
                lines.push("");
            } else {
                lines.push(line);
            }
        } else {
            lines.push(line);
        }
    }
    lines
}

pub(crate) fn unfenced_prose(source: &str) -> String {
    prose_lines(source, true).join("\n")
}

fn first_cell(line: &str) -> Option<&str> {
    let line = trim(line);
    line.strip_prefix('|')
        .unwrap_or(line)
        .split_once('|')
        .map(|(cell, _)| trim(cell))
}

fn is_separator(line: &str) -> bool {
    let line = trim(line);
    if !line.contains('-') || !line.contains('|') {
        return false;
    }
    let line = line.strip_prefix('|').unwrap_or(line);
    line.strip_suffix('|')
        .unwrap_or(line)
        .split('|')
        .all(|cell| TABLE_SEPARATOR.is_match(cell))
}

fn unwrap_bold_cell(cell: &str) -> &str {
    ["**", "__"]
        .iter()
        .find_map(|marker| cell.strip_prefix(marker)?.strip_suffix(marker))
        .filter(|inner| !inner.is_empty())
        .map_or(cell, trim)
}

fn match_op_cell(cell: &str) -> Option<&str> {
    TICKED_CELL
        .captures(cell)
        .or_else(|| PLAIN_CELL.captures(cell))
        .and_then(|capture| capture.get(1).map(|m| m.as_str()))
}

fn add_table_cell(ops: &mut BTreeSet<String>, cell: &str) {
    let cell = unwrap_bold_cell(cell);
    if let Some(name) = match_op_cell(cell) {
        add_candidate(ops, name);
    }
}

#[derive(Clone, Copy)]
enum TableMode {
    Skip,
    Ops,
    FlexInterfaceEntry { is_route: bool },
}

fn is_valid_flex_entry(entry: &str, is_route: bool) -> bool {
    if is_route && entry == "/" {
        return true;
    }
    entry.chars().count() >= 2
        && entry.chars().any(char::is_alphanumeric)
        && !HEADER_WORDS.contains(&entry.to_lowercase().as_str())
}

fn add_flex_entry_cell(ops: &mut BTreeSet<String>, cell: &str, is_route: bool) {
    let cell = unwrap_bold_cell(cell);
    if let Some(name) = match_op_cell(cell) {
        add_candidate(ops, name);
        return;
    }
    if let Some(capture) = BACKTICKED_ENTRY.captures(cell) {
        let entry = trim(&capture[1]);
        if is_valid_flex_entry(entry, is_route) {
            ops.insert(entry.to_owned());
        }
        return;
    }
    if is_route && cell == "/" {
        ops.insert("/".to_owned());
        return;
    }
    let words: Vec<_> = cell.split_whitespace().collect();
    if (1..=4).contains(&words.len())
        && words.iter().all(|w| {
            w.chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '/' | ':'))
        })
        && is_valid_flex_entry(cell, is_route)
    {
        ops.insert(cell.to_owned());
    }
}

pub fn extract_prose_operations(source: &str) -> BTreeSet<String> {
    extract_operations(source, false)
}

pub(crate) fn extract_interface_operations(source: &str) -> BTreeSet<String> {
    extract_operations(source, true)
}

fn extract_operations(source: &str, interface_only: bool) -> BTreeSet<String> {
    let preserve_newlines = |matched: &regex::Captures<'_>| {
        "\n".repeat(matched[0].bytes().filter(|byte| *byte == b'\n').count())
    };
    let source = DETAILS_INTERFACE.replace_all(source, preserve_newlines);
    let source = PDD_INTERFACE.replace_all(&source, preserve_newlines);
    let lines = prose_lines(&source, interface_only);
    let mut ops = BTreeSet::new();
    let mut in_ops = false;
    let mut in_ignored_h2 = false;
    let mut ignored_depth = None;
    let mut collecting_indent = None;
    let mut table: Option<TableMode> = None;
    let mut lines = lines.into_iter().peekable();

    while let Some(line) = lines.next() {
        if DETAILS_CLOSE.is_match(trim(line)) {
            in_ops = false;
            in_ignored_h2 = false;
            ignored_depth = None;
            collecting_indent = None;
            table = None;
            continue;
        }
        if let Some(heading) = HEADING.captures(line) {
            let depth = heading[1].len();
            let title = HEADING_CLOSE.replace(&heading[2], "");
            let title = trim(&title);
            collecting_indent = None;
            table = None;
            if depth <= 2 {
                in_ops = depth == 2
                    && if interface_only {
                        INTERFACE_SECTION.is_match(title)
                    } else {
                        OPS_SECTION.is_match(title)
                    };
                in_ignored_h2 = depth == 2 && !in_ops && NON_OP_SUBHEADING.is_match(title);
                ignored_depth = None;
            } else if in_ops {
                if ignored_depth.is_some_and(|ignored| depth <= ignored) {
                    ignored_depth = None;
                }
                if if interface_only {
                    INTERFACE_NON_OP_SUBHEADING.is_match(title)
                } else {
                    NON_OP_SUBHEADING.is_match(title)
                } {
                    ignored_depth = Some(depth);
                } else if ignored_depth.is_none()
                    && !(interface_only && INTERFACE_CONTAINER_SUBHEADING.is_match(title))
                {
                    let prefix = title
                        .split_once(':')
                        .map_or(title, |(prefix, _)| trim(prefix));
                    if title.contains(['`', '(']) || !prefix.contains(' ') {
                        add_matches(&mut ops, &OP_HEADING, title);
                    }
                }
            } else if !interface_only && depth == 3 && !in_ignored_h2 {
                add_matches(&mut ops, &BACKTICK_H3_OP, title);
            }
            continue;
        }

        if !in_ops || ignored_depth.is_some() {
            continue;
        }
        if trim(line).is_empty() {
            table = None;
            continue;
        }
        if table.is_none() && lines.peek().is_some_and(|next| is_separator(next)) {
            if let Some(header) = first_cell(line) {
                let header = header.replace(['`', '*', '_'], "");
                let header = trim(&header);
                table = Some(if interface_only {
                    if INTERFACE_NON_OP_TABLE.is_match(header) {
                        TableMode::Skip
                    } else if INTERFACE_FLEX_TABLE.is_match(header) {
                        TableMode::FlexInterfaceEntry {
                            is_route: INTERFACE_ROUTE_TABLE.is_match(header),
                        }
                    } else {
                        TableMode::Ops
                    }
                } else if NON_OP_TABLE.is_match(header) {
                    TableMode::Skip
                } else {
                    TableMode::Ops
                });
                lines.next();
                continue;
            }
        }
        if is_separator(line) {
            continue;
        }
        if let Some(mode) = table {
            if line.contains('|') {
                if let Some(cell) = first_cell(line) {
                    match mode {
                        TableMode::Skip => {}
                        TableMode::Ops => add_table_cell(&mut ops, cell),
                        TableMode::FlexInterfaceEntry { is_route } => {
                            add_flex_entry_cell(&mut ops, cell, is_route);
                        }
                    }
                }
                continue;
            }
            table = None;
        } else if !interface_only && line.trim_start_matches([' ', '\t']).starts_with('|') {
            if let Some(cell) = first_cell(line) {
                add_table_cell(&mut ops, cell);
                continue;
            }
        }

        if interface_only {
            if !FIELD_LABEL_BULLET.is_match(line) {
                add_matches(&mut ops, &INTERFACE_CALL_BULLET, line);
                add_matches(&mut ops, &INTERFACE_BACKTICK_BULLET, line);
            }
            continue;
        }

        if let Some(indent) = collecting_indent.take() {
            if let Some(bullet) = LIST_BULLET.captures(line) {
                if bullet[1].len() > indent {
                    add_matches(&mut ops, &OP_SPAN, &bullet[2]);
                    collecting_indent = Some(indent);
                    continue;
                }
            }
        }
        if CALLS_FIELD.is_match(line) || PORTS_FIELD.is_match(line) {
            continue;
        }
        if let Some(field) = OPS_FIELD.captures(line) {
            let body = trim(&field[2]);
            if body.is_empty() {
                collecting_indent = Some(field[1].len());
            } else if body.contains('`') {
                add_matches(&mut ops, &OP_SPAN, body);
            } else {
                for part in body.trim_end_matches('.').split(',') {
                    let name = trim(part.split('(').next().unwrap_or_default());
                    if BARE_OP.is_match(name) {
                        add_candidate(&mut ops, name);
                    }
                }
            }
            continue;
        }
        if FIELD_LABEL_BULLET.is_match(line) {
            continue;
        }
        for pattern in [
            &OP_BULLET,
            &INLINE_OP,
            &INLINE_SPAN,
            &INLINE_SIGNATURE,
            &CODE_SIGNATURE,
        ] {
            add_matches(&mut ops, pattern, line);
        }
        if MAIN_CLI.is_match(line) {
            ops.insert("main".to_owned());
        }
    }

    ops
}

fn legacy_interface(text: &str) -> Option<serde_json::Map<String, Value>> {
    let captures = LEGACY_INTERFACE_JSON.captures(text)?;
    let mut interface: serde_json::Map<String, Value> = serde_json::from_str(&captures[1]).ok()?;
    match interface.remove("runtime") {
        Some(Value::Object(runtime)) => Some(runtime),
        _ => Some(interface),
    }
}

pub fn parse_plain_markdown_operations(prompt: &PromptRead) -> BTreeSet<String> {
    let prose = extract_prose_operations(prompt.text());
    if !prose.is_empty() {
        return prose;
    }
    let details = prompt.interface_obj().filter(|_| !prompt.is_frontmatter());
    let legacy;
    let interface = if details.is_some() {
        details
    } else {
        legacy = legacy_interface(prompt.text());
        legacy.as_ref()
    };
    if let Some(entries) = interface
        .and_then(|interface| interface.get("entries"))
        .and_then(Value::as_array)
        .filter(|entries| !entries.is_empty())
    {
        return entries
            .iter()
            .filter_map(|entry| entry.get("operation").and_then(Value::as_str))
            .filter(|operation| !operation.is_empty())
            .map(str::to_owned)
            .collect();
    }
    prose
}

//! Strict YAML frontmatter parser for `WORKFLOW.md`.

use super::{WorkflowError, FORBIDDEN_KEYS, MAX_YAML_DEPTH};
use regex::Regex;
use serde_json::{Map, Number, Value};
use std::sync::OnceLock;

fn is_seq_line(s: &str) -> bool {
    s == "-" || s.starts_with("- ")
}

fn read_quoted(s: &str, start: usize, line_no: usize) -> Result<(String, usize), WorkflowError> {
    let bytes = s.as_bytes();
    let q = bytes[start];
    let mut out = String::new();
    let mut i = start + 1;
    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        let ch_len = ch.len_utf8();
        if q == b'"' {
            if ch == '"' {
                return Ok((out, i + 1));
            }
            if ch == '\\' {
                i += 1;
                if i >= bytes.len() {
                    return Err(WorkflowError::new(
                        format!("Line {line_no}: unclosed escape"),
                        "yaml_syntax",
                        None,
                    ));
                }
                let esc = s[i..].chars().next().unwrap();
                match esc {
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    '/' => out.push('/'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'b' => out.push('\u{0008}'),
                    'f' => out.push('\u{000c}'),
                    '0' => out.push('\0'),
                    'u' if i + 5 <= bytes.len() => {
                        let hex = &s[i + 1..i + 5];
                        if let Ok(code) = u32::from_str_radix(hex, 16) {
                            if let Some(uc) = char::from_u32(code) {
                                out.push(uc);
                                i += 4;
                            } else {
                                return Err(WorkflowError::new(
                                    format!("Line {line_no}: invalid unicode escape"),
                                    "yaml_syntax",
                                    None,
                                ));
                            }
                        } else {
                            return Err(WorkflowError::new(
                                format!("Line {line_no}: invalid escape \"\\u\""),
                                "yaml_syntax",
                                None,
                            ));
                        }
                    }
                    other => {
                        return Err(WorkflowError::new(
                            format!("Line {line_no}: invalid escape \"\\{other}\""),
                            "yaml_syntax",
                            None,
                        ));
                    }
                }
                i += esc.len_utf8();
                continue;
            }
            out.push(ch);
            i += ch_len;
        } else if ch == '\'' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                out.push('\'');
                i += 2;
            } else {
                return Ok((out, i + 1));
            }
        } else {
            out.push(ch);
            i += ch_len;
        }
    }
    Err(WorkflowError::new(
        format!("Line {line_no}: unclosed quote"),
        "yaml_syntax",
        None,
    ))
}

fn strip_inline_comment(line: &str, line_no: usize) -> Result<String, WorkflowError> {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if (b == b'"' || b == b'\'')
            && (i == 0
                || matches!(
                    bytes[i - 1],
                    b' ' | b'\t' | b':' | b'[' | b']' | b'{' | b'}' | b',' | b'-'
                ))
        {
            let (_, end) = read_quoted(line, i, line_no)?;
            i = end;
            continue;
        }
        if b == b'#' && (i == 0 || bytes[i - 1] == b' ' || bytes[i - 1] == b'\t') {
            return Ok(line[..i].to_string());
        }
        i += 1;
    }
    Ok(line.to_string())
}

fn split_key_value(content: &str, line_no: usize) -> Result<(String, String), WorkflowError> {
    static KEY_RE: OnceLock<Regex> = OnceLock::new();
    let (key, rest) = if content.starts_with('"') || content.starts_with('\'') {
        let (k, end) = read_quoted(content, 0, line_no)?;
        let tail = &content[end..];
        if !tail.starts_with(':')
            || (tail.len() > 1 && !tail[1..].starts_with(' ') && !tail[1..].starts_with('\t'))
        {
            return Err(WorkflowError::new(
                format!("Line {line_no}: expected \":\" after quoted key"),
                "yaml_syntax",
                None,
            ));
        }
        (k, tail[1..].trim().to_string())
    } else {
        let re = KEY_RE
            .get_or_init(|| Regex::new(r"^([A-Za-z0-9_.-]+):(?:([ \t]+.*)|$)").expect("valid re"));
        let Some(caps) = re.captures(content) else {
            return Err(WorkflowError::new(
                format!("Line {line_no}: invalid YAML mapping entry"),
                "yaml_syntax",
                None,
            ));
        };
        let k = caps.get(1).map(|m| m.as_str()).unwrap_or("").to_string();
        let r = caps
            .get(2)
            .map(|m| m.as_str().trim())
            .unwrap_or("")
            .to_string();
        (k, r)
    };
    if key.is_empty() || FORBIDDEN_KEYS.contains(&key.as_str()) {
        return Err(WorkflowError::new(
            format!("Line {line_no}: forbidden YAML key \"{key}\""),
            "yaml_syntax",
            (!key.is_empty()).then_some(key.as_str()),
        ));
    }
    Ok((key, rest))
}

fn scan_flow(
    s: &str,
    open_ch: u8,
    close_ch: u8,
    line_no: usize,
    depth: usize,
) -> Result<Vec<String>, WorkflowError> {
    if depth > MAX_YAML_DEPTH {
        return Err(WorkflowError::new(
            format!("Line {line_no}: maximum YAML nesting depth exceeded"),
            "yaml_syntax",
            None,
        ));
    }
    let bytes = s.as_bytes();
    let mut b_depth = 0i32;
    let mut c_depth = 0i32;
    let mut start = 1usize;
    let mut parts = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            let (_, end) = read_quoted(s, i, line_no)?;
            i = end;
            continue;
        }
        match b {
            b'[' => b_depth += 1,
            b']' => b_depth -= 1,
            b'{' => c_depth += 1,
            b'}' => c_depth -= 1,
            _ => {}
        }
        if b_depth < 0 || c_depth < 0 {
            return Err(WorkflowError::new(
                format!("Line {line_no}: unmatched \"{}\"", b as char),
                "yaml_syntax",
                None,
            ));
        }
        if (b_depth + c_depth) as usize + depth > MAX_YAML_DEPTH {
            return Err(WorkflowError::new(
                format!("Line {line_no}: maximum YAML nesting depth exceeded"),
                "yaml_syntax",
                None,
            ));
        }
        if i > 0 && b == close_ch && b_depth == 0 && c_depth == 0 {
            if !s[i + 1..].trim().is_empty() {
                return Err(WorkflowError::new(
                    format!(
                        "Line {line_no}: trailing text after \"{}\"",
                        close_ch as char
                    ),
                    "yaml_syntax",
                    None,
                ));
            }
            let tail = s[start..i].trim();
            if !parts.is_empty() && tail.is_empty() {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: trailing comma in flow collection"),
                    "yaml_syntax",
                    None,
                ));
            }
            if !tail.is_empty() {
                parts.push(tail.to_string());
            }
            return Ok(parts);
        }
        if b == b','
            && ((open_ch == b'[' && b_depth == 1 && c_depth == 0)
                || (open_ch == b'{' && c_depth == 1 && b_depth == 0))
        {
            let seg = s[start..i].trim();
            if seg.is_empty() {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: empty flow collection element"),
                    "yaml_syntax",
                    None,
                ));
            }
            parts.push(seg.to_string());
            start = i + 1;
        }
        i += 1;
    }
    Err(WorkflowError::new(
        format!("Line {line_no}: unclosed \"{}\"", open_ch as char),
        "yaml_syntax",
        None,
    ))
}

fn parse_yaml_value(raw: &str, line_no: usize, depth: usize) -> Result<Value, WorkflowError> {
    static NUM_RE: OnceLock<Regex> = OnceLock::new();
    if depth > MAX_YAML_DEPTH {
        return Err(WorkflowError::new(
            format!("Line {line_no}: maximum YAML nesting depth exceeded"),
            "yaml_syntax",
            None,
        ));
    }
    let s = raw.trim();
    if s.is_empty() {
        return Err(WorkflowError::new(
            format!("Line {line_no}: empty YAML value"),
            "yaml_syntax",
            None,
        ));
    }
    let first = s.as_bytes()[0];
    if matches!(first, b'&' | b'*' | b'!' | b'%' | b'@' | b'`' | b'|' | b'>')
        || ((first == b'-' || first == b'?')
            && (s.len() == 1 || s.as_bytes()[1].is_ascii_whitespace()))
    {
        return Err(WorkflowError::new(
            format!(
                "Line {line_no}: unsupported YAML syntax \"{}\"",
                first as char
            ),
            "yaml_syntax",
            None,
        ));
    }
    if first == b'"' || first == b'\'' {
        let (val, end) = read_quoted(s, 0, line_no)?;
        if !s[end..].trim().is_empty() {
            return Err(WorkflowError::new(
                format!("Line {line_no}: trailing text after quoted string"),
                "yaml_syntax",
                None,
            ));
        }
        return Ok(Value::String(val));
    }
    if first == b'[' {
        let items = scan_flow(s, b'[', b']', line_no, depth)?;
        let mut out = Vec::with_capacity(items.len());
        for el in items {
            out.push(parse_yaml_value(&el, line_no, depth + 1)?);
        }
        return Ok(Value::Array(out));
    }
    if first == b'{' {
        let items = scan_flow(s, b'{', b'}', line_no, depth)?;
        let mut map = Map::new();
        for item in items {
            let (key, rest) = split_key_value(&item, line_no)?;
            if rest.is_empty() {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: missing value for \"{key}\""),
                    "yaml_syntax",
                    Some(&key),
                ));
            }
            if map.contains_key(&key) {
                return Err(WorkflowError::new(
                    format!("Line {line_no}: duplicate YAML key \"{key}\""),
                    "yaml_syntax",
                    Some(&key),
                ));
            }
            map.insert(key, parse_yaml_value(&rest, line_no, depth + 1)?);
        }
        return Ok(Value::Object(map));
    }
    let has_colon_ws = s.ends_with(':') || s.contains(": ") || s.contains(":\t");
    if first == b']' || first == b'}' || has_colon_ws || s.contains('"') || s.contains('\'') {
        return Err(WorkflowError::new(
            format!("Line {line_no}: malformed unquoted scalar"),
            "yaml_syntax",
            None,
        ));
    }
    if s == "true" {
        return Ok(Value::Bool(true));
    }
    if s == "false" {
        return Ok(Value::Bool(false));
    }
    if s == "null" || s == "~" {
        return Ok(Value::Null);
    }
    let num_re = NUM_RE.get_or_init(|| Regex::new(r"^-?(?:0|[1-9]\d*)(?:\.\d+)?$").expect("re"));
    if num_re.is_match(s) {
        if !s.contains('.') {
            if let Ok(iv) = s.parse::<i64>() {
                return Ok(Value::Number(Number::from(iv)));
            }
        }
        if let Ok(fv) = s.parse::<f64>() {
            if let Some(n) = Number::from_f64(if fv == 0.0 { 0.0 } else { fv }) {
                return Ok(Value::Number(n));
            }
        }
    }
    Ok(Value::String(s.to_string()))
}

struct YamlLine {
    line_no: usize,
    indent: usize,
    content: String,
}

fn parse_yaml_block(
    entries: &[YamlLine],
    start_idx: usize,
    indent: usize,
    is_arr: bool,
    allow_sibling_map: bool,
    depth: usize,
) -> Result<(Value, usize), WorkflowError> {
    if depth > MAX_YAML_DEPTH {
        let ln = entries.get(start_idx).map(|e| e.line_no).unwrap_or(1);
        return Err(WorkflowError::new(
            format!("Line {ln}: maximum YAML nesting depth exceeded"),
            "yaml_syntax",
            None,
        ));
    }
    let mut arr = Vec::new();
    let mut map = Map::new();
    let mut idx = start_idx;
    while idx < entries.len() {
        let cur = &entries[idx];
        if cur.indent < indent {
            break;
        }
        if cur.indent > indent {
            return Err(WorkflowError::new(
                format!("Line {}: unexpected indentation", cur.line_no),
                "yaml_syntax",
                None,
            ));
        }
        if is_arr && !is_seq_line(&cur.content) {
            if allow_sibling_map {
                break;
            }
            return Err(WorkflowError::new(
                format!("Line {}: expected \"- \"", cur.line_no),
                "yaml_syntax",
                None,
            ));
        }
        if !is_arr && is_seq_line(&cur.content) {
            return Err(WorkflowError::new(
                format!(
                    "Line {}: unexpected sequence item inside mapping",
                    cur.line_no
                ),
                "yaml_syntax",
                None,
            ));
        }
        let (key_opt, rest) = if is_arr {
            (None, cur.content[1..].trim().to_string())
        } else {
            let (k, r) = split_key_value(&cur.content, cur.line_no)?;
            if map.contains_key(&k) {
                return Err(WorkflowError::new(
                    format!("Line {}: duplicate YAML key \"{k}\"", cur.line_no),
                    "yaml_syntax",
                    Some(&k),
                ));
            }
            (Some(k), r)
        };
        let cur_line_no = cur.line_no;
        idx += 1;
        let val = if !rest.is_empty() {
            let v = parse_yaml_value(&rest, cur_line_no, depth + 1)?;
            if idx < entries.len() && entries[idx].indent > indent {
                return Err(WorkflowError::new(
                    format!(
                        "Line {}: unexpected indentation after value",
                        entries[idx].line_no
                    ),
                    "yaml_syntax",
                    None,
                ));
            }
            v
        } else if idx < entries.len() && entries[idx].indent > indent {
            let child_indent = entries[idx].indent;
            let child_arr = is_seq_line(&entries[idx].content);
            let (v, next_i) =
                parse_yaml_block(entries, idx, child_indent, child_arr, false, depth + 1)?;
            idx = next_i;
            v
        } else if !is_arr
            && idx < entries.len()
            && entries[idx].indent == indent
            && is_seq_line(&entries[idx].content)
        {
            let (v, next_i) = parse_yaml_block(entries, idx, indent, true, true, depth + 1)?;
            idx = next_i;
            v
        } else if is_arr {
            return Err(WorkflowError::new(
                format!("Line {cur_line_no}: empty sequence item is not allowed"),
                "yaml_syntax",
                None,
            ));
        } else {
            Value::Null
        };
        if is_arr {
            arr.push(val);
        } else if let Some(k) = key_opt {
            map.insert(k, val);
        }
    }
    Ok((
        if is_arr {
            Value::Array(arr)
        } else {
            Value::Object(map)
        },
        idx,
    ))
}

pub fn parse_yaml_frontmatter(
    markdown_text: &str,
) -> Result<(Map<String, Value>, String), WorkflowError> {
    let normalized = markdown_text.replace("\r\n", "\n").replace('\r', "\n");
    let lines: Vec<&str> = normalized.split('\n').collect();
    if lines.first().copied() != Some("---") {
        return Err(WorkflowError::new(
            "Missing opening \"---\" YAML frontmatter delimiter on line 1",
            "yaml_syntax",
            None,
        ));
    }
    let close_idx = lines
        .iter()
        .enumerate()
        .skip(1)
        .find(|(_, line)| **line == "---" || line.trim() == "...")
        .map(|(i, _)| i);
    let Some(close_idx) = close_idx else {
        return Err(WorkflowError::new(
            "Missing closing \"---\" or disallowed \"...\" marker",
            "yaml_syntax",
            None,
        ));
    };
    if lines[close_idx] != "---" {
        return Err(WorkflowError::new(
            "Missing closing \"---\" or disallowed \"...\" marker",
            "yaml_syntax",
            None,
        ));
    }
    let mut entries = Vec::new();
    for (i, raw) in lines.iter().enumerate().take(close_idx).skip(1) {
        let line_no = i + 1;
        if raw.trim_start_matches(' ').starts_with('\t') {
            return Err(WorkflowError::new(
                format!("Line {line_no}: tabs are not allowed for indentation"),
                "yaml_syntax",
                None,
            ));
        }
        let stripped = strip_inline_comment(raw, line_no)?;
        let content = stripped.trim();
        if content.is_empty() {
            continue;
        }
        if content == "..." {
            return Err(WorkflowError::new(
                format!("Line {line_no}: YAML document marker \"...\" is not allowed"),
                "yaml_syntax",
                None,
            ));
        }
        let indent = stripped.len() - stripped.trim_start().len();
        entries.push(YamlLine {
            line_no,
            indent,
            content: content.to_string(),
        });
    }
    let body = lines[close_idx + 1..].join("\n");
    if entries.is_empty() {
        return Ok((Map::new(), body));
    }
    if entries[0].indent != 0 || is_seq_line(&entries[0].content) {
        return Err(WorkflowError::new(
            format!(
                "Line {}: YAML root must be a column-0 mapping",
                entries[0].line_no
            ),
            "yaml_syntax",
            None,
        ));
    }
    let (val, next_idx) = parse_yaml_block(&entries, 0, 0, false, false, 0)?;
    if next_idx != entries.len() {
        return Err(WorkflowError::new(
            format!(
                "Line {}: unexpected trailing YAML content",
                entries[next_idx].line_no
            ),
            "yaml_syntax",
            None,
        ));
    }
    let Value::Object(map) = val else {
        return Err(WorkflowError::new(
            "YAML root must be a mapping",
            "yaml_syntax",
            None,
        ));
    };
    Ok((map, body))
}

pub(crate) fn replace_workflow_setting(
    raw: &str,
    key: &str,
    value: &Value,
) -> Result<String, WorkflowError> {
    let (mut expected, body) = parse_yaml_frontmatter(raw)?;
    expected.insert(key.into(), value.clone());
    let mut updated = String::new();
    let mut replaced = false;
    let mut lines = raw.split_inclusive('\n').enumerate();
    while let Some((index, line)) = lines.next() {
        if index == 0 {
            updated.push_str(line);
            continue;
        }
        let content = line.trim_end_matches(['\r', '\n']);
        let ending = &line[content.len()..];
        if content == "---" {
            if !replaced {
                let newline = if raw.starts_with("---\r\n") {
                    "\r\n"
                } else {
                    "\n"
                };
                updated.push_str(&format!("{key}: {value}{newline}"));
            }
            updated.push_str(line);
            for (_, remaining) in lines {
                updated.push_str(remaining);
            }
            break;
        }
        let uncommented = strip_inline_comment(content, index + 1)?;
        let entry = uncommented.trim_end();
        if !entry.is_empty()
            && !entry.starts_with(char::is_whitespace)
            && split_key_value(entry, index + 1)?.0 == key
        {
            updated.push_str(&format!(
                "{key}: {value}{}{ending}",
                &content[entry.len()..]
            ));
            replaced = true;
        } else {
            updated.push_str(line);
        }
    }
    let (actual, actual_body) = parse_yaml_frontmatter(&updated)?;
    if actual != expected || actual_body != body {
        return Err(WorkflowError::new(
            "Could not edit the setting without changing other workflow content",
            "invalid_field",
            Some(key),
        ));
    }
    super::validate_workflow_config(&actual)?;
    Ok(updated)
}

#[cfg(test)]
mod edit_tests {
    use super::*;

    #[test]
    fn repo_edit_preserves_comments_crlf_and_markdown() {
        let raw = super::super::read_bundled_playbook("WORKFLOW.md")
            .unwrap()
            .replace("mode: observe\n", "'mode': observe  # owner's note\n")
            .replace("max_open_prs: null\n", "")
            .replace('\n', "\r\n");
        let edited = replace_workflow_setting(&raw, "mode", &Value::String("auto".into())).unwrap();
        assert_eq!(edited, raw.replace("'mode': observe", "mode: \"auto\""));
        let with_limit =
            replace_workflow_setting(&edited, "max_open_prs", &Value::from(4)).unwrap();
        assert!(with_limit.contains("max_open_prs: 4\r\n---\r\n\r\n# PDD Autopilot Workflow"));
        assert!(replace_workflow_setting(&edited, "max_open_prs", &Value::from(0)).is_err());
    }
}

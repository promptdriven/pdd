// Prompt: prompts/cli/scenario-compile.prompt.md

use super::checks::is_py_space;

fn py_strip(text: &str) -> &str {
    text.trim_matches(is_py_space)
}

fn py_words(text: &str) -> String {
    text.split(is_py_space)
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn py_split_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let bytes = text.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < text.len() {
        let ch = text[i..].chars().next().expect("char");
        let is_break = matches!(
            ch,
            '\n' | '\r'
                | '\x0b'
                | '\x0c'
                | '\x1c'
                | '\x1d'
                | '\x1e'
                | '\u{0085}'
                | '\u{2028}'
                | '\u{2029}'
        );
        if is_break {
            lines.push(&text[start..i]);
            if ch == '\r' && bytes.get(i + 1) == Some(&b'\n') {
                i += 2;
            } else {
                i += ch.len_utf8();
            }
            start = i;
        } else {
            i += ch.len_utf8();
        }
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

fn ac_heading_level(line: &str) -> Option<usize> {
    let (level, rest) = if let Some(r) = line.strip_prefix("###") {
        (3usize, r)
    } else {
        let r = line.strip_prefix("##")?;
        (2usize, r)
    };
    let trimmed = rest.trim_start_matches([' ', '\t']);
    if trimmed.len() == rest.len() {
        return None;
    }
    let clean = trimmed
        .trim_end_matches([' ', '\t'])
        .strip_suffix(':')
        .unwrap_or(trimmed.trim_end_matches([' ', '\t']))
        .trim_end_matches([' ', '\t']);
    let mut parts = clean.split([' ', '\t']).filter(|p| !p.is_empty());
    let first = parts.next()?;
    if !first.eq_ignore_ascii_case("acceptance") {
        return None;
    }
    match parts.next() {
        None => Some(level),
        Some(second) if second.eq_ignore_ascii_case("criteria") && parts.next().is_none() => {
            Some(level)
        }
        _ => None,
    }
}

fn find_ac_heading_end_with_level(source: &str) -> Option<(usize, usize)> {
    let mut offset = 0usize;
    for raw_line in source.split_inclusive('\n') {
        let no_nl = raw_line.strip_suffix('\n').unwrap_or(raw_line);
        let line = no_nl.strip_suffix('\r').unwrap_or(no_nl);
        if let Some(level) = ac_heading_level(line) {
            return Some((offset + line.len(), level));
        }
        offset += raw_line.len();
    }
    None
}

fn find_ac_heading_end(source: &str) -> Option<usize> {
    find_ac_heading_end_with_level(source).map(|(end, _)| end)
}

fn parse_numbered_item_line(line: &str) -> Option<(usize, &str)> {
    let bytes = line.as_bytes();
    if bytes.is_empty() || !(b'1'..=b'9').contains(&bytes[0]) {
        return None;
    }
    let mut i = 1usize;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i >= bytes.len() || (bytes[i] != b'.' && bytes[i] != b')') {
        return None;
    }
    let n = line[..i].parse::<usize>().ok()?;
    i += 1;
    let ws_start = i;
    while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
        i += 1;
    }
    if i == ws_start || i >= bytes.len() {
        return None;
    }
    Some((n, &line[i..]))
}

pub fn normalize_line_endings(text: &str) -> String {
    if text.is_empty() {
        return String::new();
    }
    let without_bom = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    if !without_bom.contains('\r') {
        return without_bom.to_string();
    }
    without_bom.replace("\r\n", "\n").replace('\r', "\n")
}

// Keep metadata byte-for-byte when writing, and ignore Markdown examples
// inside it when identifying the actual acceptance section.
fn story_body(source: &str) -> &str {
    let text = source.strip_prefix('\u{feff}').unwrap_or(source);
    let mut lines = text.split_inclusive(['\r', '\n']);
    let Some(first) = lines.next().filter(|line| line.trim_end() == "---") else {
        return text;
    };
    let mut offset = first.len();
    for line in lines {
        offset += line.len();
        if matches!(line.trim_end(), "---" | "...") {
            return &text[offset..];
        }
    }
    text
}

pub fn has_acceptance_heading(text: &str) -> bool {
    let normalized = normalize_line_endings(story_body(text));
    if normalized.is_empty() {
        return false;
    }
    find_ac_heading_end(&normalized).is_some()
}

pub fn numbered_story_criteria(source: Option<&str>, require_heading: bool) -> Vec<String> {
    let Some(src) = source else {
        return Vec::new();
    };
    let normalized = normalize_line_endings(story_body(src));
    if normalized.is_empty() {
        return Vec::new();
    }
    let heading_end = find_ac_heading_end_with_level(&normalized);
    if require_heading && heading_end.is_none() {
        return Vec::new();
    }
    let body = match heading_end {
        Some((idx, level)) => {
            let body = &normalized[idx..];
            &body[..find_next_heading_offset(body, level).unwrap_or(body.len())]
        }
        None => normalized.as_str(),
    };

    let mut result = Vec::new();
    let mut current: Option<Vec<&str>> = None;
    let mut expected = 1usize;

    for line in py_split_lines(body) {
        if let Some((n, rest)) = parse_numbered_item_line(line) {
            if n != expected {
                if !result.is_empty() || current.is_some() {
                    break;
                }
                continue;
            }
            if let Some(prev) = current.take() {
                result.push(prev.join(" "));
            }
            current = Some(vec![py_strip(rest)]);
            expected += 1;
        } else if let Some(ref mut cur) = current {
            let stripped = py_strip(line);
            if stripped.is_empty() || line.starts_with('#') {
                result.push(cur.join(" "));
                current = None;
            } else {
                cur.push(stripped);
            }
        }
    }
    if let Some(cur) = current {
        result.push(cur.join(" "));
    }
    result
}

fn find_next_heading_offset(body: &str, max_level: usize) -> Option<usize> {
    let mut offset = 0usize;
    for raw_line in body.split_inclusive('\n') {
        let bytes = raw_line.as_bytes();
        let mut hashes = 0usize;
        while hashes < bytes.len() && bytes[hashes] == b'#' {
            hashes += 1;
        }
        if hashes >= 1
            && hashes <= max_level
            && hashes < bytes.len()
            && (bytes[hashes] == b' ' || bytes[hashes] == b'\t')
        {
            return Some(offset);
        }
        offset += raw_line.len();
    }
    None
}

fn parse_bullet_line(line: &str) -> Option<&str> {
    let trimmed = line.trim_start_matches([' ', '\t']);
    let after_marker = trimmed
        .strip_prefix('-')
        .or_else(|| trimmed.strip_prefix('*'))
        .or_else(|| trimmed.strip_prefix('+'))?;
    let rest = after_marker.trim_start_matches([' ', '\t']);
    if rest.len() == after_marker.len() || rest.is_empty() {
        return None;
    }
    Some(rest)
}

pub fn extract_story_criteria(source: Option<&str>) -> Vec<String> {
    let Some(src) = source else {
        return Vec::new();
    };
    let normalized = normalize_line_endings(story_body(src));
    if normalized.is_empty() {
        return Vec::new();
    }
    if let Some(items) = named_story_items(&normalized) {
        return items;
    }
    let numbered = numbered_story_criteria(Some(&normalized), false);
    if !numbered.is_empty() {
        return numbered;
    }
    let Some((heading_end, level)) = find_ac_heading_end_with_level(&normalized) else {
        return Vec::new();
    };
    let body = &normalized[heading_end..];
    let section = match find_next_heading_offset(body, level) {
        Some(idx) => &body[..idx],
        None => body,
    };

    let mut bullets: Vec<String> = Vec::new();
    for raw_line in section.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(rest) = parse_bullet_line(line) {
            bullets.push(rest.to_string());
        } else if let Some(last) = bullets.last_mut() {
            last.push('\n');
            last.push_str(line);
        }
    }
    bullets
        .into_iter()
        .map(|item| py_words(&item))
        .filter(|s| !s.is_empty())
        .collect()
}

pub fn criterion_name(text: &str) -> Option<&str> {
    let (name, body) = text.strip_prefix("**")?.split_once("**")?;
    if !body.starts_with(char::is_whitespace) || body.trim().is_empty() {
        return None;
    }
    name.split('-')
        .all(|word| {
            !word.is_empty()
                && word
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        })
        .then_some(name)
}

// Keep the legacy reader for existing positional references. Named Stories use
// the acceptance section even when its display numbering has gaps.
fn named_story_items(normalized: &str) -> Option<Vec<String>> {
    let mut heading = None;
    let mut fence: Option<(char, usize)> = None;
    let mut comment = false;
    let mut items: Vec<String> = Vec::new();
    let mut continuing = false;
    for raw in normalized.lines() {
        let mut remainder = raw;
        let mut visible = String::new();
        loop {
            let marker = if comment { "-->" } else { "<!--" };
            if let Some((head, tail)) = remainder.split_once(marker) {
                if !comment {
                    visible.push_str(head);
                }
                comment = !comment;
                remainder = tail;
            } else {
                if !comment {
                    visible.push_str(remainder);
                }
                break;
            }
        }
        let line = visible.trim_start();
        if let Some(ch) = line.chars().next().filter(|c| matches!(c, '`' | '~')) {
            let len = line.chars().take_while(|&c| c == ch).count();
            if len >= 3 {
                if fence.is_none() {
                    fence = Some((ch, len));
                } else if fence.is_some_and(|(marker, open)| marker == ch && len >= open) {
                    fence = None;
                }
                continue;
            }
        }
        if fence.is_some() {
            continue;
        }
        let Some(level) = heading else {
            heading = ac_heading_level(&visible);
            continue;
        };
        if find_next_heading_offset(&visible, level) == Some(0) {
            break;
        }
        if let Some((_, text)) = parse_numbered_item_line(&visible) {
            items.push(py_strip(text).to_string());
            continuing = true;
        } else if continuing && !line.is_empty() && !line.starts_with('#') {
            if let Some(item) = items.last_mut() {
                item.push(' ');
                item.push_str(py_strip(line));
            }
        } else {
            continuing = false;
        }
    }
    items
        .iter()
        .any(|item| criterion_name(item).is_some())
        .then_some(items)
}

use super::checks::{positional_index, ScenarioRefusal};
use super::criterion_content_id;
use super::exact_json::{ExactJson, ExactObj};
use std::collections::BTreeMap;

const LEGACY_KEYS: &[&str] = &[
    "schema_version",
    "story_path",
    "criteria",
    "criteria_scope",
    "check_exemptions",
];

pub(super) fn named_criterion_ids(
    doc: &ExactObj,
    items: &[String],
    story_path: Option<&str>,
) -> Result<Option<BTreeMap<String, String>>, ScenarioRefusal> {
    let items_have_names = items.iter().any(|text| criterion_name(text).is_some());
    if !items_have_names || LEGACY_KEYS.iter().any(|key| doc.contains_key(key)) {
        return Ok(None);
    }
    let named = doc
        .get("steps")
        .and_then(ExactJson::as_array)
        .into_iter()
        .flatten()
        .filter_map(|step| step.get("checks").and_then(ExactJson::as_object))
        .flat_map(ExactObj::keys)
        .any(|key| {
            items
                .iter()
                .any(|text| criterion_name(text) == Some(key.as_str()))
                || positional_index(&ExactJson::Str(key.to_string())) == 0
        });
    if !named {
        return Ok(None);
    }
    let mut ids = BTreeMap::new();
    for (index, item) in items.iter().enumerate() {
        let section = format!("Acceptance criteria item {}", index + 1);
        let name = criterion_name(item).ok_or_else(|| {
            ScenarioRefusal::new(
                "unknown-criterion",
                &section,
                "Start this criterion with a bold name.",
                None,
                None,
            )
        })?;
        let id = story_path.map_or_else(
            || format!("AC{}", index + 1),
            |path| criterion_content_id(item, path),
        );
        if ids.insert(name.to_string(), id).is_some() {
            return Err(ScenarioRefusal::new(
                "duplicate-criterion",
                section,
                format!("The Story names {name:?} more than once."),
                None,
                None,
            ));
        }
    }
    Ok(Some(ids))
}

pub(super) fn resolve_name(
    ids: &BTreeMap<String, String>,
    raw: &ExactJson,
    section: &str,
    step: Option<usize>,
) -> Result<String, ScenarioRefusal> {
    let name = raw.as_str().unwrap_or_default();
    ids.get(name).cloned().ok_or_else(|| {
        let available = ids.keys().cloned().collect::<Vec<_>>().join(", ");
        ScenarioRefusal::new(
            "unknown-criterion",
            section,
            format!("The Story has no criterion named {name:?}. Available names: {available}."),
            None,
            step,
        )
    })
}

pub fn legacy_criteria(doc: &serde_json::Value, story: Option<&str>) -> bool {
    if LEGACY_KEYS.iter().any(|key| doc.get(*key).is_some()) {
        return true;
    }
    let items = extract_story_criteria(story);
    let names: std::collections::HashSet<_> = items
        .iter()
        .filter_map(|text| criterion_name(text))
        .collect();
    names.is_empty()
        || doc["steps"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|step| step.get("checks"))
            .any(|checks| {
                checks.as_object().is_none_or(|groups| {
                    groups.keys().any(|key| {
                        !names.contains(key.as_str())
                            && positional_index(&ExactJson::Str(key.clone())) > 0
                    })
                })
            })
}

pub(crate) fn name_story_criteria(source: &str) -> Result<String, String> {
    let items = extract_story_criteria(Some(source));
    if items.is_empty() {
        return Ok(source.to_string());
    }
    let mut used = std::collections::HashSet::new();
    for name in items.iter().filter_map(|item| criterion_name(item)) {
        if !used.insert(name.to_string()) {
            return Err(format!("The Story names {name:?} more than once."));
        }
    }
    if used.len() == items.len() {
        return Ok(source.to_string());
    }
    let mut output = String::with_capacity(source.len());
    let body = story_body(source);
    output.push_str(&source[..source.len() - body.len()]);
    let mut heading = None;
    let mut index = 0;
    for line in body.split_inclusive(['\r', '\n']) {
        let content = line
            .trim_end_matches(['\r', '\n'])
            .trim_start_matches('\u{feff}');
        if heading.is_none() {
            heading = ac_heading_level(content);
        } else if heading.is_some_and(|level| find_next_heading_offset(content, level) == Some(0)) {
            heading = None;
        } else if let (Some(first), Some(item)) = (
            parse_numbered_item_line(content)
                .map(|(_, text)| text)
                .or_else(|| parse_bullet_line(content)),
            items.get(index),
        ) {
            if item.starts_with(py_strip(first)) {
                index += 1;
                if criterion_name(item).is_none() {
                    let words = item.to_ascii_lowercase();
                    let mut candidate = words
                        .split(|ch: char| !ch.is_ascii_alphanumeric())
                        .filter(|word| !word.is_empty())
                        .take(3)
                        .collect::<Vec<_>>()
                        .join("-");
                    if candidate.is_empty()
                        || positional_index(&ExactJson::Str(candidate.clone())) > 0
                    {
                        candidate = format!("criterion-{index}");
                    }
                    let base = candidate.clone();
                    let mut suffix = 2;
                    while !used.insert(candidate.clone()) {
                        candidate = format!("{base}-{suffix}");
                        suffix += 1;
                    }
                    let prefix = content.len() - first.len();
                    output.push_str(&line[..prefix]);
                    output.push_str(&format!("**{candidate}** "));
                    output.push_str(&line[prefix..]);
                    continue;
                }
            }
        }
        output.push_str(line);
    }
    let revised = extract_story_criteria(Some(&output));
    let preserved = revised.len() == items.len()
        && revised.iter().zip(&items).all(|(new, old)| {
            criterion_name(new).is_some()
                && if criterion_name(old).is_some() {
                    new == old
                } else {
                    new.strip_prefix("**")
                        .and_then(|item| item.split_once("**"))
                        .is_some_and(|(_, text)| text.trim_start() == old)
                }
        });
    if preserved {
        Ok(output)
    } else {
        Err(
            "Could not give every acceptance criterion a name without changing its text."
                .to_string(),
        )
    }
}

/// The v1 interpreter still reads a contiguous numbered list. Give it that
/// view when a named Story uses gaps or has an example with its own heading.
pub(crate) fn hosted_story_text(source: &str) -> Option<String> {
    let items = extract_story_criteria(Some(source));
    if items.is_empty()
        || items.iter().any(|item| criterion_name(item).is_none())
        || numbered_story_criteria(Some(source), true) == items
    {
        return None;
    }
    let end = source.find('\n').map_or(source.len(), |index| index + 1);
    let (title, remainder) = source.split_at(end);
    let mut text = format!("{title}\n## Acceptance criteria\n\n");
    for (index, item) in items.iter().enumerate() {
        use std::fmt::Write as _;
        let _ = writeln!(text, "{}. {item}", index + 1);
    }
    text.push_str("\n## Story text\n\n");
    text.push_str(remainder);
    Some(text)
}

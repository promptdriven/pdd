// Prompt: prompts/cli/owner-migrate.prompt.md

use super::{
    file_ext, header_entries_for_path, is_blocked_secret_path, split_lines_with_eol, HEAD_LIMIT,
};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus};
use pdd_infra::path::{is_canonical_repo_path, posix_basename};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{ErrorKind, Write};
use std::path::Path;
use tempfile::NamedTempFile;

const OWNER_LIST: &str = "pdd-bindings.json";
const LIST_LIMIT: usize = 1024 * 1024;
const INVALID_LIST: &str = "Invalid owner list: pdd-bindings.json.";
pub const MIGRATION_REQUIRED: &str = "This repo uses the old owner list. Run `pdd migrate` once.";

pub fn has_owner_list(root: &Path) -> bool {
    !matches!(
        fs::symlink_metadata(root.join(OWNER_LIST)),
        Err(err) if err.kind() == ErrorKind::NotFound
    )
}

#[derive(Deserialize)]
struct OwnerList {
    schema_version: String,
    modules: Vec<ModuleEntry>,
}

#[derive(Deserialize)]
struct ModuleEntry {
    module: String,
    prompt: Option<String>,
}

#[derive(Debug)]
pub enum Migration {
    NoList,
    Migrated { unowned: BTreeSet<String> },
}

#[derive(Debug)]
pub enum MigrationError {
    Invalid(String),
    Write(String),
}

fn safe_path(path: &str) -> bool {
    is_canonical_repo_path(path)
        && !path.starts_with('-')
        && !path.contains(':')
        && !is_blocked_secret_path(path)
        && path != OWNER_LIST
}

fn comment_style(path: &str, text: &str) -> Option<(&'static str, &'static str)> {
    let name = posix_basename(path);
    let extension = file_ext(path).to_ascii_lowercase();
    match extension.as_str() {
        ".rs" | ".js" | ".jsx" | ".mjs" | ".cjs" | ".ts" | ".tsx" | ".mts" | ".cts" | ".go"
        | ".c" | ".h" | ".cpp" | ".cc" | ".cxx" | ".hpp" | ".java" | ".kt" | ".kts" | ".swift"
        | ".cs" | ".dart" | ".scala" | ".zig" | ".proto" => Some(("// ", "")),
        ".py" | ".pyw" | ".sh" | ".bash" | ".zsh" | ".fish" | ".rb" | ".pl" | ".pm" | ".yaml"
        | ".yml" | ".toml" | ".service" | ".timer" | ".nix" | ".tf" | ".hcl" | ".ps1" | ".r" => {
            Some(("# ", ""))
        }
        ".md" | ".markdown" | ".html" | ".htm" | ".xml" | ".svg" | ".xsl" | ".xsd" => {
            Some(("<!-- ", " -->"))
        }
        ".mdx" => Some(("{/* ", " */}")),
        ".css" => Some(("/* ", " */")),
        ".scss" | ".sass" | ".less" => Some(("// ", "")),
        ".sql" | ".lua" | ".hs" => Some(("-- ", "")),
        ".ini" | ".asm" => Some(("; ", "")),
        ".tex" | ".erl" => Some(("% ", "")),
        ".ex" | ".exs" => Some(("# ", "")),
        _ if matches!(
            name,
            "Caddyfile" | "Dockerfile" | "Containerfile" | "Makefile" | "GNUmakefile" | "Justfile"
        ) || name.starts_with("Dockerfile.")
            || name.starts_with("Caddyfile.") =>
        {
            Some(("# ", ""))
        }
        "" if text.trim_start_matches('\u{FEFF}').starts_with("#!") => {
            let shebang = text.lines().next().unwrap_or_default();
            let interpreters = shebang.split(|ch: char| ch == '/' || ch.is_whitespace());
            for interpreter in interpreters {
                if matches!(interpreter, "node" | "deno" | "bun") {
                    return Some(("// ", ""));
                }
                if matches!(
                    interpreter,
                    "sh" | "bash" | "zsh" | "fish" | "ruby" | "perl" | "awk"
                ) || interpreter.starts_with("python")
                {
                    return Some(("# ", ""));
                }
            }
            None
        }
        _ => None,
    }
}

fn preamble_end(path: &str, text: &str) -> Option<usize> {
    let extension = file_ext(path).to_ascii_lowercase();
    let mut position = usize::from(text.starts_with('\u{FEFF}')) * '\u{FEFF}'.len_utf8();
    let text_head = text.get(..text.floor_char_boundary(text.len().min(HEAD_LIMIT)))?;
    let lines = split_lines_with_eol(&text_head[position..]);
    let mut remaining = lines.as_slice();
    let mut advance = |line: &str, eol: &str| position += line.len() + eol.len();

    if let Some(((line, eol), rest)) = remaining.split_first() {
        if line.starts_with("#!") {
            advance(line, eol);
            remaining = rest;
        }
    }
    if matches!(extension.as_str(), ".py" | ".pyw") {
        for (index, &(line, _)) in remaining
            .iter()
            .take(if remaining.len() == lines.len() { 2 } else { 1 })
            .enumerate()
        {
            if line.trim_start().starts_with('#')
                && (line.contains("coding:") || line.contains("coding="))
            {
                for &(line, eol) in &remaining[..=index] {
                    advance(line, eol);
                }
                break;
            }
            if !line.trim().is_empty() && !line.trim_start().starts_with('#') {
                break;
            }
        }
    } else if let Some(delimiter) =
        remaining
            .first()
            .map(|(line, _)| line.trim_end())
            .filter(|line| {
                matches!(extension.as_str(), ".md" | ".markdown" | ".mdx")
                    && matches!(*line, "---" | "+++")
            })
    {
        let end = remaining
            .iter()
            .enumerate()
            .skip(1)
            .find(|(_, (line, _))| {
                let line = line.trim_end();
                line == delimiter || (delimiter == "---" && line == "...")
            })?
            .0;
        for &(line, eol) in &remaining[..=end] {
            advance(line, eol);
        }
    } else if let Some(end_marker) = remaining.first().and_then(|(line, _)| {
        if line.starts_with("<?xml") {
            Some("?>")
        } else if extension == ".css" && line.starts_with("@charset ") {
            Some(";")
        } else {
            None
        }
    }) {
        let declaration = &text_head[position..];
        let end = declaration.find(end_marker)? + end_marker.len();
        let after = &declaration[end..];
        position += end
            + if after.starts_with("\r\n") {
                2
            } else {
                usize::from(after.starts_with(['\r', '\n']))
            };
    } else {
        let directive = |line: &str| match extension.as_str() {
            ".go" => line.starts_with("//go:build ") || line.starts_with("// +build "),
            ".js" | ".jsx" | ".mjs" | ".cjs" | ".ts" | ".tsx" | ".mts" | ".cts" => {
                let literal = line.trim_end_matches(';').trim_end();
                let quote = literal.chars().next().filter(|ch| matches!(ch, '\'' | '"'));
                quote
                    .and_then(|ch| literal.strip_prefix(ch)?.strip_suffix(ch))
                    .is_some_and(|text| !text.contains(['\'', '"', '\\']))
                    || line.starts_with("/// <")
                    || matches!(line, "// @ts-check" | "// @ts-nocheck")
            }
            _ => ["# syntax=", "# escape=", "# check="]
                .iter()
                .any(|prefix| line.starts_with(prefix)),
        };
        let mut end = 0;
        for (index, (line, _)) in remaining.iter().enumerate() {
            let line = line.trim();
            if directive(line) {
                end = index + 1;
            } else if !line.is_empty() && !line.starts_with("//") {
                break;
            }
        }
        if extension == ".go" && end > 0 {
            end += remaining[end..]
                .iter()
                .take_while(|(line, _)| line.trim().is_empty())
                .count();
        }
        for &(line, eol) in &remaining[..end] {
            advance(line, eol);
        }
    }
    Some(position)
}

fn add_owner_line(path: &str, text: &str, prompt: &str, style: (&str, &str)) -> Option<String> {
    let (prefix, suffix) = style;
    if (suffix.contains("-->") && prompt.contains("--"))
        || (suffix.contains("*/") && prompt.contains("*/"))
    {
        return None;
    }
    let offset = preamble_end(path, text)?;
    let (before, after) = text.split_at(offset);
    let newline =
        split_lines_with_eol(&text[..text.floor_char_boundary(text.len().min(HEAD_LIMIT))])
            .into_iter()
            .find_map(|(_, eol)| (!eol.is_empty()).then_some(eol))
            .unwrap_or("\n");
    let separator =
        if before.trim_start_matches('\u{FEFF}').is_empty() || before.ends_with(['\r', '\n']) {
            ""
        } else {
            newline
        };
    let updated =
        format!("{before}{separator}{prefix}Prompt: {prompt}{suffix}{newline}{newline}{after}");
    header_entries_for_path(path, updated.as_bytes())
        .iter()
        .any(|entry| entry.prompt() == prompt)
        .then_some(updated)
}

pub fn migrate(root: &Path) -> Result<Migration, MigrationError> {
    migrate_with_stories(root, || Ok(0)).map(|(owners, _)| owners)
}

/// Validate the list first. Commit owner changes only after Story writes succeed.
pub fn migrate_with_stories(
    root: &Path,
    apply: impl FnOnce() -> Result<usize, MigrationError>,
) -> Result<(Migration, usize), MigrationError> {
    let invalid = |message: &str| MigrationError::Invalid(message.to_owned());
    let bytes = match read_regular_bytes(root, OWNER_LIST, LIST_LIMIT, false) {
        ReadStatus::Missing => return Ok((Migration::NoList, apply()?)),
        ReadStatus::Ok(bytes) => bytes,
        _ => return Err(invalid(INVALID_LIST)),
    };
    let list: OwnerList = serde_json::from_slice(&bytes).map_err(|_| invalid(INVALID_LIST))?;
    if list.schema_version != "pdd.bindings.v1" {
        return Err(invalid(INVALID_LIST));
    }

    let mut proposed = BTreeMap::new();
    for ModuleEntry { module, prompt } in list.modules {
        if !safe_path(&module) {
            return Err(invalid("The owner list contains an unsafe module path."));
        }
        let Some(prompt) = prompt.filter(|path| !path.is_empty()) else {
            continue;
        };
        if !safe_path(&prompt)
            || !prompt.ends_with(".prompt.md")
            || prompt.contains(char::is_whitespace)
        {
            return Err(invalid("The owner list contains an invalid prompt path."));
        }
        if proposed
            .insert(module.clone(), prompt.clone())
            .is_some_and(|old| old != prompt)
        {
            return Err(invalid(&format!("Conflicting owners for {module}.")));
        }
    }

    let mut unowned = BTreeSet::new();
    let mut edits = Vec::new();
    let mut checked_prompts = BTreeSet::new();
    for (module, prompt) in proposed {
        let read_error = || invalid(&format!("Cannot read owned file: {module}."));
        let ReadStatus::Ok(head) = read_regular_bytes(root, &module, HEAD_LIMIT + 1, true) else {
            return Err(read_error());
        };
        let Some(style) = comment_style(&module, &String::from_utf8_lossy(&head)) else {
            unowned.insert(module);
            continue;
        };
        if head.contains(&0)
            || std::str::from_utf8(&head).is_err_and(|err| err.error_len().is_some())
        {
            unowned.insert(module);
            continue;
        }
        let original = if head.len() <= HEAD_LIMIT {
            head
        } else {
            let ReadStatus::Ok(bytes) = read_regular_bytes(root, &module, usize::MAX, false) else {
                return Err(read_error());
            };
            bytes
        };
        let Ok(text) = std::str::from_utf8(&original) else {
            unowned.insert(module);
            continue;
        };
        if text.contains('\0') {
            unowned.insert(module);
            continue;
        }
        if checked_prompts.insert(prompt.clone())
            && !matches!(
                read_regular_bytes(root, &prompt, 0, true),
                ReadStatus::Ok(_)
            )
        {
            return Err(invalid(&format!("Cannot read owning prompt: {prompt}.")));
        }
        let headers = header_entries_for_path(&module, &original);
        if !headers.is_empty() {
            if headers.iter().any(|header| header.prompt() != prompt) {
                return Err(invalid(&format!("Conflicting owners for {module}.")));
            }
            continue;
        }
        let updated = add_owner_line(&module, text, &prompt, style)
            .ok_or_else(|| invalid(&format!("Cannot add a readable owner line to {module}.")))?;
        edits.push((module, original, updated));
    }

    let changed = apply()?;
    let mut prepared = Vec::new();
    for (module, original, updated) in &edits {
        let path = root.join(module);
        let write_error = |_| MigrationError::Write(format!("Cannot save owner line in {module}."));
        if !matches!(read_regular_bytes(root, module, usize::MAX, false), ReadStatus::Ok(current) if &current == original)
        {
            return Err(MigrationError::Write(format!(
                "Owned file changed during migration: {module}."
            )));
        }
        let permissions = fs::symlink_metadata(&path)
            .map_err(write_error)?
            .permissions();
        let mut file = NamedTempFile::new_in(path.parent().unwrap_or(root)).map_err(write_error)?;
        file.write_all(updated.as_bytes()).map_err(write_error)?;
        file.as_file()
            .set_permissions(permissions)
            .map_err(write_error)?;
        prepared.push((file, path));
    }
    for ((module, original, updated), (file, path)) in edits.iter().zip(prepared) {
        match read_regular_bytes(root, module, usize::MAX, false) {
            ReadStatus::Ok(current) if &current == original => {
                file.persist(path).map_err(|_| {
                    MigrationError::Write(format!("Cannot save owner line in {module}."))
                })?;
            }
            ReadStatus::Ok(current) if current == updated.as_bytes() => {}
            _ => {
                return Err(MigrationError::Write(format!(
                    "Owned file changed during migration: {module}."
                )))
            }
        }
    }
    match read_regular_bytes(root, OWNER_LIST, LIST_LIMIT, false) {
        ReadStatus::Missing => {}
        ReadStatus::Ok(current) if current == bytes => {
            match fs::remove_file(root.join(OWNER_LIST)) {
                Ok(()) => {}
                Err(err) if err.kind() == ErrorKind::NotFound => {}
                Err(_) => {
                    return Err(MigrationError::Write(
                        "Cannot remove pdd-bindings.json.".to_string(),
                    ))
                }
            }
        }
        _ => {
            return Err(MigrationError::Write(
                "The owner list changed during migration.".to_string(),
            ))
        }
    }
    Ok((Migration::Migrated { unowned }, changed))
}

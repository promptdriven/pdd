// Prompt: prompts/cli/live-local.prompt.md

//! Prompt Space <-> Sandbox Live-Local Bridge.

mod clients;
mod manifest_synth;
mod server;

pub use manifest_synth::synthesize_prompt_runtime_manifest;
#[cfg(unix)]
pub use server::SandboxExecBridge;

use pdd_core::discovery::discover_project;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

/// Whether the Prompt Space live-local session is a `pdd test` Check or `pdd <STORY|.>` Try.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PromptSpaceLiveKind {
    Check,
    Try,
}

/// Outcome returned from invoking the Hosted Prompt Interpreter inside `execute_live_local`.
pub struct PromptBridgeRunOutput {
    pub exit_code: i32,
    pub stdout_json: Option<String>,
    pub passed_tests: BTreeSet<String>,
    pub verification: Option<pdd_core::verification_records::VerificationRun>,
}

impl PromptBridgeRunOutput {
    pub fn from_exit(exit_code: i32) -> Self {
        Self {
            exit_code,
            stdout_json: None,
            passed_tests: BTreeSet::new(),
            verification: None,
        }
    }
}

/// Callback descriptor passed by `authoring.rs` so `execute_live_local` can run the Hosted
/// Prompt Interpreter inside its verified sandbox (or alongside `verify.checks`) without
/// circular crate dependencies.
pub type PromptBridgeRunFn<'a> = dyn Fn(Option<&Path>, &[String], &BTreeMap<String, String>, Option<u64>) -> PromptBridgeRunOutput
    + 'a;

pub struct PromptSpaceBridgeConfig<'a> {
    pub kind: PromptSpaceLiveKind,
    pub operands: &'a [String],
    pub run_fn: &'a PromptBridgeRunFn<'a>,
}

/// One discovered Story test target with its unique path key, stem, test path, and entry ports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredStoryTarget {
    pub story_key: String,
    pub stem: String,
    pub test_path: String,
    pub ports: BTreeSet<String>,
}

/// Per-Story execution telemetry captured from `SandboxExecBridge`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BridgeObservation {
    pub executed_calls: u64,
    pub executed_needs: BTreeSet<String>,
    pub executed_ports: BTreeSet<String>,
}

/// One discovered external port (`<resource>.<operation>`) from a `.prompt.md` file.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DiscoveredPromptPort {
    pub resource: String,
    pub operation: String,
    pub params: Vec<String>,
}

/// Forbidden executables in `@promptdriven/runtime-client/src/runtime/live-local.mjs`.
pub fn is_runtime_client_forbidden_executable(exe: &str) -> bool {
    let lower = exe.to_ascii_lowercase();
    let stem = lower.strip_suffix(".exe").unwrap_or(&lower);
    if matches!(
        stem,
        "sh" | "bash"
            | "dash"
            | "zsh"
            | "fish"
            | "cmd"
            | "powershell"
            | "pwsh"
            | "node"
            | "nodejs"
            | "perl"
            | "ruby"
            | "php"
            | "lua"
            | "deno"
            | "bun"
            | "eval"
            | "exec"
            | "env"
            | "printenv"
            | "sudo"
            | "doas"
            | "xargs"
    ) {
        return true;
    }
    if let Some(rest) = stem.strip_prefix("python") {
        return rest.is_empty() || rest.chars().all(|c| c.is_ascii_digit() || c == '.');
    }
    false
}

/// Discover all external ports (`<resource>.<operation>`) declared in `.prompt.md` files
/// in `repo_root` (optionally scoped by CLI Story/prompt `operands`).
pub fn discover_prompt_external_ports(
    repo_root: &Path,
    operands: &[String],
) -> Vec<DiscoveredPromptPort> {
    let mut prompt_paths: BTreeSet<String> = BTreeSet::new();

    if let Ok(found) = discover_project(repo_root, false) {
        for test in found.tests() {
            let entry_path = read_safe_utf8(repo_root, test.path(), DEFAULT_MAX_FILE_BYTES)
                .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
                .and_then(|v| {
                    v.get("entry_path")
                        .and_then(Value::as_str)
                        .map(String::from)
                });
            if !operands.is_empty() {
                let matched = operands.iter().any(|op| {
                    let norm = op.trim_start_matches("./").replace('\\', "/");
                    norm == "."
                        || test.path() == norm
                        || test.story_path() == Some(norm.as_str())
                        || test.story_path().is_some_and(|sp| {
                            sp.ends_with(&format!("/{norm}.md")) || sp == format!("{norm}.md")
                        })
                        || entry_path.as_deref() == Some(norm.as_str())
                        || test.path().ends_with(&format!("/{norm}.json"))
                });
                if !matched {
                    continue;
                }
            }
            if let Some(entry) = entry_path {
                prompt_paths.insert(entry);
            }
        }
    }

    // Fallback walk of `prompts/` ONLY when no explicit Story/prompt operand narrowed scope.
    let allow_repo_fallback = operands.is_empty()
        || operands
            .iter()
            .any(|op| matches!(op.trim(), "" | "." | "./"));
    if prompt_paths.is_empty() && allow_repo_fallback {
        collect_prompt_files_under(repo_root, &repo_root.join("prompts"), &mut prompt_paths);
    }

    let mut ports_by_key: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    for rel in &prompt_paths {
        let Some(content) = read_safe_utf8(repo_root, rel, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        for port in parse_external_ports_from_prompt(&content) {
            let entry = ports_by_key
                .entry((port.resource, port.operation))
                .or_default();
            if entry.is_empty() && !port.params.is_empty() {
                *entry = port.params;
            }
        }
    }

    ports_by_key
        .into_iter()
        .map(|((resource, operation), params)| DiscoveredPromptPort {
            resource,
            operation,
            params,
        })
        .collect()
}

/// Discover runnable Story test targets scoped to `operands`, preserving both the full
/// path-qualified Story key (so duplicate filenames in different folders never collide)
/// and the short stem, plus each Story's declared entry-prompt external ports.
pub fn discover_story_test_targets(
    repo_root: &Path,
    operands: &[String],
) -> Vec<DiscoveredStoryTarget> {
    let Ok(found) = discover_project(repo_root, false) else {
        return Vec::new();
    };
    let explicit_operands: Vec<String> = operands
        .iter()
        .map(|s| s.trim().trim_start_matches("./").replace('\\', "/"))
        .filter(|s| !s.is_empty() && s != ".")
        .collect();

    let mut targets = Vec::new();
    for test in found.tests() {
        let test_path = test.path().replace('\\', "/");
        let story_source = test.story_path().unwrap_or(test.path()).replace('\\', "/");
        let story_key = story_source
            .strip_suffix(".md")
            .or_else(|| story_source.strip_suffix(".json"))
            .unwrap_or(&story_source)
            .to_string();
        let stem = Path::new(&story_source)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or(&story_key)
            .to_string();

        let entry_path = read_safe_utf8(repo_root, test.path(), DEFAULT_MAX_FILE_BYTES)
            .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
            .and_then(|v| {
                v.get("entry_path")
                    .and_then(Value::as_str)
                    .map(String::from)
            });

        if !explicit_operands.is_empty() {
            let matches_operand = explicit_operands.iter().any(|op| {
                let op_no_ext = op
                    .strip_suffix(".md")
                    .or_else(|| op.strip_suffix(".json"))
                    .unwrap_or(op);
                op == &test_path
                    || op == &story_source
                    || op_no_ext == story_key
                    || op == &stem
                    || op_no_ext == stem
                    || entry_path.as_deref().is_some_and(|e| e == op)
                    || story_key.ends_with(&format!("/{op_no_ext}"))
            });
            if !matches_operand {
                continue;
            }
        }

        let ports: BTreeSet<String> = entry_path
            .as_deref()
            .and_then(|ep| read_safe_utf8(repo_root, ep, DEFAULT_MAX_FILE_BYTES))
            .map(|content| {
                parse_external_ports_from_prompt(&content)
                    .into_iter()
                    .map(|p| format!("{}.{}", p.resource, p.operation))
                    .collect()
            })
            .unwrap_or_default();

        targets.push(DiscoveredStoryTarget {
            story_key,
            stem,
            test_path,
            ports,
        });
    }
    targets
}

fn collect_prompt_files_under(root: &Path, dir: &Path, out: &mut BTreeSet<String>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let path = entry.path();
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            collect_prompt_files_under(root, &path, out);
        } else if path
            .file_name()
            .and_then(|s| s.to_str())
            .is_some_and(|n| n.ends_with(".prompt.md"))
        {
            if let Ok(rel) = path.strip_prefix(root) {
                out.insert(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
}

/// Parse `## External ports` declarations (and optional inline parameter hints) from a `.prompt.md`.
pub fn parse_external_ports_from_prompt(content: &str) -> Vec<DiscoveredPromptPort> {
    let mut ports: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut in_ext_ports = false;

    for raw_line in content.lines() {
        let line = raw_line.trim();
        if line.starts_with('#') && line.trim_start_matches('#').starts_with(' ') {
            let heading = line.trim_start_matches('#').trim().to_ascii_lowercase();
            in_ext_ports = heading == "external ports";
            continue;
        }
        if line.starts_with("</details>") {
            in_ext_ports = false;
            continue;
        }
        if !in_ext_ports || line.is_empty() {
            continue;
        }
        // Strip leading markdown bullet `- ` or `* ` or table pipe `| `.
        let cleaned = line
            .trim_start_matches('-')
            .trim_start_matches('*')
            .trim_start_matches('|')
            .trim();
        // Extract first backticked or bare `<resource>.<operation>` token.
        let token = if let Some(after) = cleaned.strip_prefix('`') {
            after.split('`').next().unwrap_or("")
        } else {
            cleaned.split_whitespace().next().unwrap_or("")
        };
        let (port_id, inline_params) = split_port_and_params(token);
        if let Some((res, op)) = parse_qualified_port_id(port_id) {
            let mut params = inline_params;
            if params.is_empty() {
                params = extract_params_from_rest(cleaned);
            }
            ports.insert((res, op), params);
        }
    }

    // Also inspect body calls like `git.branch({ ref })` or `postgres.query({ sql })` for param hints.
    for ((res, op), params) in &mut ports {
        if params.is_empty() {
            let needle = format!("{res}.{op}(");
            if let Some(pos) = content.find(&needle) {
                let tail = &content[pos + needle.len()..];
                if let Some(end) = tail.find(')') {
                    let inside = &tail[..end];
                    let hinted = extract_brace_param_names(inside);
                    if !hinted.is_empty() {
                        *params = hinted;
                    }
                }
            }
        }
    }

    ports
        .into_iter()
        .map(|((resource, operation), params)| DiscoveredPromptPort {
            resource,
            operation,
            params,
        })
        .collect()
}

fn split_port_and_params(token: &str) -> (&str, Vec<String>) {
    if let Some((head, tail)) = token.split_once('(') {
        let inside = tail.trim_end_matches(')');
        (head.trim(), extract_brace_param_names(inside))
    } else {
        (token.trim(), Vec::new())
    }
}

fn extract_params_from_rest(line: &str) -> Vec<String> {
    if let Some(open) = line.find('{') {
        if let Some(close) = line[open + 1..].find('}') {
            return extract_brace_param_names(&line[open..=open + 1 + close]);
        }
    }
    Vec::new()
}

fn extract_brace_param_names(raw: &str) -> Vec<String> {
    let trimmed = raw.trim().trim_start_matches('{').trim_end_matches('}');
    let mut out = Vec::new();
    for part in trimmed.split(',') {
        let piece = part.trim();
        if piece.is_empty() {
            continue;
        }
        let key = piece
            .split(':')
            .next()
            .unwrap_or(piece)
            .trim()
            .trim_end_matches('?')
            .trim();
        if !key.is_empty()
            && key
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && key
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
            && !out.iter().any(|k| k == key)
        {
            out.push(key.to_string());
        }
    }
    out
}

pub(super) fn parse_qualified_port_id(raw: &str) -> Option<(String, String)> {
    let trimmed = raw
        .trim()
        .trim_matches('`')
        .trim_end_matches([',', ';', ':']);
    let (res, op) = trimmed.split_once('.')?;
    if res.is_empty() || op.is_empty() || op.contains('.') {
        return None;
    }
    let valid_part = |s: &str| {
        s.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
            && s.chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    };
    if valid_part(res) && valid_part(op) {
        Some((res.to_string(), op.to_string()))
    } else {
        None
    }
}

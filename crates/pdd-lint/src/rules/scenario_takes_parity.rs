// Prompt: prompts/cli/scenario-hygiene.prompt.md

//! Deterministic offline `Takes` argument-key parity guard (`mocked-port-owner-mismatch`).
//!
//! Validates non-empty `fixture.lookup` `cases[].args` objects (in top-level `simulation`
//! and step-level `simulation_overrides`) against the unique checkable owning prompt's
//! declared structured `Takes` top-level keys.

use crate::rules::RawFinding;
use pdd_core::discovery::markdown_refs::parse_prompt_frontmatter;
use pdd_core::discovery::preflight::extract_prose_operations;
use pdd_core::prompt_meta::scan_markdown_lines_and_fences;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};

pub const CODE_MOCKED_PORT_OWNER_MISMATCH: &str = "mocked-port-owner-mismatch";

pub(crate) fn normalize_prompt_path(raw: &str) -> String {
    let trimmed = raw.trim();
    trimmed.strip_prefix("./").unwrap_or(trimmed).to_string()
}

pub(crate) fn prompt_part_dir(prompt_path: &str) -> Option<&str> {
    let rest = prompt_path.strip_prefix("prompts/").unwrap_or(prompt_path);
    rest.split_once('/').map(|(part, _)| part)
}

pub(crate) fn prompt_matches_part_prefix(prompt_path: &str, prefix: &str) -> bool {
    let lower_prefix = prefix.to_ascii_lowercase();
    let lower_path = prompt_path.to_ascii_lowercase();
    if lower_path.contains(&format!("/{lower_prefix}/"))
        || lower_path.starts_with(&format!("{lower_prefix}/"))
    {
        return true;
    }
    let stem = lower_path
        .rsplit('/')
        .next()
        .unwrap_or("")
        .strip_suffix(".prompt.md")
        .unwrap_or("");
    stem == lower_prefix || stem.ends_with(&format!("-{lower_prefix}"))
}

pub(crate) struct FixtureArgCheck {
    pub(crate) scope_label: String,
    pub(crate) port_name: String,
    pub(crate) arg_objects: Vec<serde_json::Map<String, Value>>,
}

fn split_markdown_table_cells(line: &str) -> Vec<String> {
    let mut s = line.trim();
    if let Some(rest) = s.strip_prefix('|') {
        s = rest;
    }
    if s.ends_with('|') && !s.ends_with("\\|") {
        s = &s[..s.len() - 1];
    }
    let mut cells = Vec::new();
    let mut cur = String::new();
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' && chars.peek() == Some(&'|') {
            chars.next();
            cur.push('|');
        } else if ch == '|' {
            cells.push(cur.trim().to_string());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    cells.push(cur.trim().to_string());
    cells
}

/// Extract all declared top-level `Takes` keys (required and optional `?`) from a prompt's
/// `## Interface`, `## Commands`, or `## Routes` table for `target_op`.
/// Returns `None` for prose, contract links, empty `{}`, or open `...` objects so callers never
/// produce false positives on untyped cells.
fn extract_interface_takes_keys(prompt_text: &str, target_op: &str) -> Option<Vec<String>> {
    let scan = scan_markdown_lines_and_fences(prompt_text);
    let mut in_table_section = false;
    let mut header_cols: Option<(usize, usize)> = None; // (op_col, takes_col)

    for item in scan.prose_lines() {
        let trimmed = item.text().trim();
        if trimmed.starts_with("## ") {
            let h = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
            in_table_section =
                h.starts_with("interface") || h.starts_with("commands") || h.starts_with("routes");
            header_cols = None;
            continue;
        }
        if !in_table_section || !trimmed.contains('|') {
            continue;
        }
        let cells = split_markdown_table_cells(trimmed);
        if cells
            .iter()
            .all(|c| c.chars().all(|ch| matches!(ch, '-' | ':' | ' ')))
        {
            continue;
        }
        if header_cols.is_none() {
            let op_idx = cells.iter().position(|c| {
                c.eq_ignore_ascii_case("operation")
                    || c.eq_ignore_ascii_case("op")
                    || c.eq_ignore_ascii_case("command")
                    || c.eq_ignore_ascii_case("route")
            });
            let takes_idx = cells.iter().position(|c| {
                c.eq_ignore_ascii_case("takes")
                    || c.eq_ignore_ascii_case("input")
                    || c.eq_ignore_ascii_case("inputs")
            });
            if let (Some(o), Some(t)) = (op_idx, takes_idx) {
                header_cols = Some((o, t));
            }
            continue;
        }
        let (oi, ti) = header_cols.unwrap();
        let op_cell = cells
            .get(oi)
            .map(|s| s.trim_matches('`').trim())
            .unwrap_or("");
        if op_cell != target_op {
            continue;
        }
        let takes_cell = cells.get(ti).map(String::as_str).unwrap_or("").trim();
        let inner = takes_cell.trim_matches('`').trim();
        let (braced, min_keys) =
            if let Some(b) = inner.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
                (b, 1usize)
            } else if inner.contains(':') && inner.contains(',') {
                (inner, 2usize)
            } else {
                return None;
            };
        let mut depth = 0i32;
        let mut start = 0usize;
        let mut parts = Vec::new();
        for (i, ch) in braced.char_indices() {
            match ch {
                '{' | '[' | '(' => depth += 1,
                '}' | ']' | ')' => depth -= 1,
                ',' if depth == 0 => {
                    parts.push(&braced[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
        if depth != 0 {
            return None;
        }
        parts.push(&braced[start..]);
        let mut keys = Vec::new();
        for part in parts {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            if p == "..." || p == "…" || p.starts_with("...") {
                return None;
            }
            let raw_key = p.split(':').next().unwrap_or("").trim().trim_matches('`');
            let key = raw_key.strip_suffix('?').unwrap_or(raw_key);
            let mut chars = key.chars();
            let valid_start = chars
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
            let valid_rest = chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'));
            if valid_start && valid_rest {
                keys.push(key.to_string());
            } else {
                return None;
            }
        }
        if keys.len() >= min_keys {
            return Some(keys);
        }
        return None;
    }
    None
}

fn is_excluded_owner_path(path: &str) -> bool {
    let norm = normalize_prompt_path(path);
    norm.starts_with(".pdd/")
        || norm.starts_with("fixtures/")
        || norm.starts_with("testdata/")
        || norm.contains("/.pdd/")
        || norm.contains("/fixtures/")
        || norm.contains("/testdata/")
}

fn is_native_only_prompt(text: &str) -> bool {
    let fm = parse_prompt_frontmatter(text);
    fm.error.is_none() && fm.kind.as_deref() == Some("native-only")
}

fn is_builtin_port_prefix(prefix: &str) -> bool {
    matches!(
        prefix.to_ascii_lowercase().as_str(),
        "compute"
            | "clock"
            | "time"
            | "state"
            | "world"
            | "kv"
            | "key-value"
            | "collection"
            | "blob"
            | "sql"
    )
}

fn normalize_ident_token(raw: &str) -> String {
    raw.chars()
        .filter(|c| !matches!(c, '-' | '_'))
        .flat_map(char::to_lowercase)
        .collect()
}

fn prompt_matches_takes_prefix(prompt_path: &str, prefix: &str) -> bool {
    if prompt_matches_part_prefix(prompt_path, prefix) {
        return true;
    }
    let norm_prefix = normalize_ident_token(prefix);
    if norm_prefix.is_empty() {
        return false;
    }
    let stem = prompt_path
        .rsplit('/')
        .next()
        .unwrap_or("")
        .strip_suffix(".prompt.md")
        .unwrap_or("");
    if normalize_ident_token(stem) == norm_prefix {
        return true;
    }
    if let Some(part) = prompt_part_dir(prompt_path) {
        if normalize_ident_token(part) == norm_prefix
            || normalize_ident_token(&format!("{part}_{stem}")) == norm_prefix
        {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_mocked_port_takes_findings<F>(
    rel_path: &str,
    fixture_arg_checks: Vec<FixtureArgCheck>,
    visible_set: &HashSet<String>,
    linked_prompts: &[String],
    entry_prompts: &HashSet<String>,
    reported_shadow_ports: &HashSet<String>,
    read_file: &mut F,
    findings: &mut Vec<RawFinding>,
) where
    F: FnMut(&str) -> Option<String>,
{
    if fixture_arg_checks.is_empty() {
        return;
    }

    let mut all_prompt_paths: BTreeSet<String> = BTreeSet::new();
    for p in visible_set {
        if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
            all_prompt_paths.insert(normalize_prompt_path(p));
        }
    }
    for p in linked_prompts {
        if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
            all_prompt_paths.insert(normalize_prompt_path(p));
        }
    }
    for p in entry_prompts {
        if p.ends_with(".prompt.md") && !is_excluded_owner_path(p) {
            all_prompt_paths.insert(normalize_prompt_path(p));
        }
    }

    let mut prompt_text_cache: HashMap<String, Option<String>> = HashMap::new();
    let mut reported_takes_ports: HashSet<String> = HashSet::new();

    for FixtureArgCheck {
        scope_label,
        port_name,
        arg_objects,
    } in fixture_arg_checks
    {
        if reported_shadow_ports.contains(&port_name) || reported_takes_ports.contains(&port_name) {
            continue;
        }
        let Some((prefix, op)) = port_name.split_once('.') else {
            continue;
        };
        if is_builtin_port_prefix(prefix) {
            continue;
        }

        let mut matching_owners: Vec<(String, String)> = Vec::new();
        for cand in &all_prompt_paths {
            if !prompt_matches_takes_prefix(cand, prefix) {
                continue;
            }
            let text_opt = prompt_text_cache
                .entry(cand.clone())
                .or_insert_with(|| read_file(cand));
            let Some(text) = text_opt.as_deref() else {
                continue;
            };
            if is_native_only_prompt(text) {
                continue;
            }
            let ops = extract_prose_operations(text);
            if ops.contains(op) || extract_interface_takes_keys(text, op).is_some() {
                matching_owners.push((cand.clone(), text.to_string()));
                if matching_owners.len() > 1 {
                    break;
                }
            }
        }

        if matching_owners.len() != 1 {
            continue;
        }
        let (owner_path, owner_text) = &matching_owners[0];
        let Some(takes_keys) = extract_interface_takes_keys(owner_text, op) else {
            continue;
        };
        let allowed: HashSet<&str> = takes_keys.iter().map(String::as_str).collect();

        for arg_obj in &arg_objects {
            let mut unknown: Vec<&str> = arg_obj
                .keys()
                .map(String::as_str)
                .filter(|k| !allowed.contains(*k))
                .collect();
            if !unknown.is_empty() {
                unknown.sort_unstable();
                if reported_takes_ports.insert(port_name.clone()) {
                    findings.push(
                        RawFinding::new(
                            rel_path,
                            1,
                            14,
                            CODE_MOCKED_PORT_OWNER_MISMATCH,
                            "scenario",
                            "error",
                            format!(
                                "({scope_label}) Mock `fixture.lookup` `cases[].args` uses undeclared top-level key(s) [{}] not in `{owner_path}#{op}` `Takes` schema.",
                                unknown.join(", ")
                            ),
                            Some(format!(
                                "Align `cases[].args` keys for `{port_name}` with `{owner_path}#{op}` `Takes` keys ({}).",
                                takes_keys.join(", ")
                            )),
                        )
                        .with_rerun("pdd lint"),
                    );
                }
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn as_map(v: Value) -> serde_json::Map<String, Value> {
        v.as_object().cloned().expect("object")
    }

    #[test]
    fn catches_unknown_takes_arg_keys_and_deduplicates_per_port() {
        let invoices = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, mode?: \"soft\" \\| \"hard\", reason?: text }` | `{ closed: bool }` |\n";
        let draw = "# Draw\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `draw_paths_in` | `{ cwd, paths: text[], check: bool, theme, out_dir? }` | `{ ok: bool }` |\n";
        let checks = vec![
            FixtureArgCheck {
                scope_label: "simulation.billing.closeInvoice".to_string(),
                port_name: "billing.closeInvoice".to_string(),
                arg_objects: vec![
                    as_map(json!({ "invoiceId": "inv-1" })),
                    as_map(json!({ "wrong_field": "inv-2" })),
                ],
            },
            FixtureArgCheck {
                scope_label: "simulation.prompt-draw.draw_paths_in".to_string(),
                port_name: "prompt-draw.draw_paths_in".to_string(),
                arg_objects: vec![as_map(
                    json!({ "cwd": "/repo", "paths": ["a.prompt.md"], "colour": "auto" }),
                )],
            },
        ];
        let vis: HashSet<String> = [
            "prompts/billing/invoices.prompt.md".to_string(),
            "prompts/cli/prompt-draw.prompt.md".to_string(),
            "prompts/web/checkout.prompt.md".to_string(),
        ]
        .into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            checks,
            &vis,
            &[],
            &HashSet::new(),
            &HashSet::new(),
            &mut |p| match p {
                "prompts/billing/invoices.prompt.md" => Some(invoices.to_string()),
                "prompts/cli/prompt-draw.prompt.md" => Some(draw.to_string()),
                _ => None,
            },
            &mut findings,
        );
        assert_eq!(findings.len(), 2, "{findings:?}");
        assert_eq!(findings[0].code(), CODE_MOCKED_PORT_OWNER_MISMATCH);
        assert_eq!(findings[0].default_severity(), "error");
        assert!(
            findings[0].detail().contains("invoiceId"),
            "{:?}",
            findings[0]
        );
        assert!(
            findings[0]
                .detail()
                .contains("prompts/billing/invoices.prompt.md#closeInvoice"),
            "{:?}",
            findings[0]
        );
        assert_eq!(findings[1].code(), CODE_MOCKED_PORT_OWNER_MISMATCH);
        assert!(findings[1].detail().contains("colour"), "{:?}", findings[1]);
        assert!(
            findings[1]
                .detail()
                .contains("prompts/cli/prompt-draw.prompt.md#draw_paths_in"),
            "{:?}",
            findings[1]
        );
    }

    #[test]
    fn allows_valid_subset_optional_and_nested_takes_args() {
        let invoices = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `closeInvoice` | `{ invoice_id: text, mode?: \"soft\" \\| \"hard\", meta?: object }` | `{ closed: bool }` |\n";
        let checks = vec![FixtureArgCheck {
            scope_label: "simulation.billing.closeInvoice".to_string(),
            port_name: "billing.closeInvoice".to_string(),
            arg_objects: vec![
                as_map(json!({ "invoice_id": "inv-1" })),
                as_map(
                    json!({ "invoice_id": "inv-2", "mode": "hard", "meta": { "nested_extra": 42 } }),
                ),
            ],
        }];
        let vis: HashSet<String> = ["prompts/billing/invoices.prompt.md".to_string()].into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            checks,
            &vis,
            &[],
            &HashSet::new(),
            &HashSet::new(),
            &mut |p| (p == "prompts/billing/invoices.prompt.md").then(|| invoices.to_string()),
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn skips_ambiguous_native_builtin_untyped_and_shadowed_takes_owners() {
        let email = "# Email\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ account_id: text }` | `{ ok: bool }` |\n";
        let lead = "# Lead\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{ project_id: text }` | `{ ok: bool }` |\n";
        let native = "---\nkind: native-only\nreason: host\n---\n# Gateway\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `charge` | `{ amount_cents: int }` | `{ ok: bool }` |\n";
        let untyped = "# Invoices\n\n## Interface\n| Operation | Takes | Returns |\n|---|---|---|\n| `sync` | Prose description | `{ ok: bool }` |\n| `open_call` | `{ invoice_id: text, ... }` | `{ ok: bool }` |\n| `closeInvoice` | `{ invoice_id: text }` | `{ closed: bool }` |\n";
        let checks = vec![
            FixtureArgCheck {
                scope_label: "simulation.agents.run".to_string(),
                port_name: "agents.run".to_string(),
                arg_objects: vec![as_map(json!({ "anything": 1 }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.billing.charge".to_string(),
                port_name: "billing.charge".to_string(),
                arg_objects: vec![as_map(json!({ "wrong_key": 100 }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.billing.sync".to_string(),
                port_name: "billing.sync".to_string(),
                arg_objects: vec![as_map(json!({ "any_key": true }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.billing.open_call".to_string(),
                port_name: "billing.open_call".to_string(),
                arg_objects: vec![as_map(json!({ "extra_key": true }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.clock.now".to_string(),
                port_name: "clock.now".to_string(),
                arg_objects: vec![as_map(json!({ "tz": "UTC" }))],
            },
            FixtureArgCheck {
                scope_label: "simulation.billing.closeInvoice".to_string(),
                port_name: "billing.closeInvoice".to_string(),
                arg_objects: vec![as_map(json!({ "invoiceId": "inv-1" }))],
            },
        ];
        let vis: HashSet<String> = [
            "prompts/agents/email.prompt.md".to_string(),
            "prompts/agents/lead.prompt.md".to_string(),
            "prompts/billing/native-gateway.prompt.md".to_string(),
            "prompts/billing/invoices.prompt.md".to_string(),
        ]
        .into();
        let shadowed: HashSet<String> = ["billing.closeInvoice".to_string()].into();
        let mut findings = Vec::new();
        collect_mocked_port_takes_findings(
            "tests/checkout.json",
            checks,
            &vis,
            &[],
            &HashSet::new(),
            &shadowed,
            &mut |p| match p {
                "prompts/agents/email.prompt.md" => Some(email.to_string()),
                "prompts/agents/lead.prompt.md" => Some(lead.to_string()),
                "prompts/billing/native-gateway.prompt.md" => Some(native.to_string()),
                "prompts/billing/invoices.prompt.md" => Some(untyped.to_string()),
                _ => None,
            },
            &mut findings,
        );
        assert!(findings.is_empty(), "{findings:?}");
    }
}

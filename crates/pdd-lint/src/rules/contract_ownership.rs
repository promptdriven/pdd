// Prompt: prompts/cli/slice-plan.prompt.md

//! Offline contract-name ownership and parallel slice plan validation.
//!
//! Runs in `<1s` during `pdd lint --contracts` (before Wave 1 spawns) and
//! during standard `pdd lint`, catching:
//! - Slice DAG cycles, unknown Needs, duplicate Runs, empty/invalid Owns,
//!   frozen Stage 0 claims, and concurrent file/contract Owns overlaps.
//! - Cross-contract shared port, record, and state-key owner collisions
//!   (`contract-owner-collision`).
//! - Port-prefix resource kind collisions (`port-kind-collision`), such as
//!   mixing `port` and `fixture` or `kv` under one `<prefix>`.

use crate::rules::RawFinding;
use crate::story::is_lintable_story_path;
use pdd_core::discovery::slice_plan::plan_slices_with_options;
use pdd_core::graph::product::PLAN_PATH;
use std::collections::{BTreeMap, HashSet};

fn is_suppressed_in_markdown(text: &str, code: &str) -> bool {
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("<!--") {
            if let Some(inner) = rest.strip_suffix("-->") {
                let inner = inner.trim();
                if let Some(codes) = inner.strip_prefix("pdd-lint-disable") {
                    for tok in codes.split(|c: char| c.is_whitespace() || c == ',' || c == ':') {
                        if tok.eq_ignore_ascii_case(code) || tok.eq_ignore_ascii_case("all") {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn split_pipe_row(line: &str) -> Vec<String> {
    let trimmed = line.trim();
    let mut cells = Vec::new();
    let mut cur = String::new();
    let chars: Vec<char> = trimmed.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '\\' && i + 1 < chars.len() && chars[i + 1] == '|' {
            cur.push('|');
            i += 2;
        } else if chars[i] == '|' {
            cells.push(cur.trim().to_string());
            cur.clear();
            i += 1;
        } else {
            cur.push(chars[i]);
            i += 1;
        }
    }
    cells.push(cur.trim().to_string());
    if trimmed.starts_with('|') && !cells.is_empty() {
        cells.remove(0);
    }
    if trimmed.ends_with('|') && !trimmed.ends_with("\\|") && !cells.is_empty() {
        cells.pop();
    }
    cells
}

fn is_separator_row(cells: &[String]) -> bool {
    !cells.is_empty()
        && cells.iter().all(|c| {
            let t = c.trim();
            !t.is_empty() && t.chars().all(|ch| matches!(ch, '-' | ':' | ' ')) && t.contains('-')
        })
}

fn clean_cell(raw: &str) -> String {
    let mut s = raw.trim();
    if s.len() >= 2 && s.starts_with('`') && s.ends_with('`') {
        s = &s[1..s.len() - 1];
    }
    // Strip markdown link `[Label](target)` -> `Label` (or target if path-like)
    if let Some(lb) = s.strip_prefix('[') {
        if let Some((label, rest)) = lb.split_once("](") {
            if rest.ends_with(')') {
                return label.trim().trim_matches('`').to_string();
            }
        }
    }
    s.trim().to_string()
}

fn normalize_port_kind(raw: &str) -> Option<&'static str> {
    let lower = raw.trim().to_ascii_lowercase();
    if lower.is_empty() || matches!(lower.as_str(), "-" | "—" | "none" | "n/a") {
        return None;
    }
    if lower.contains("fixture") {
        Some("fixture")
    } else if lower.contains("key-value") || lower == "kv" || lower.starts_with("kv.") {
        Some("kv")
    } else if lower.contains("world") {
        Some("world")
    } else if lower.contains("collection") {
        Some("collection")
    } else if lower.contains("blob") {
        Some("blob")
    } else if lower.contains("sql") {
        Some("sql")
    } else if lower.contains("http") {
        Some("http")
    } else if lower.contains("command") || lower.contains("exec") {
        Some("command")
    } else if lower.contains("model") {
        Some("model")
    } else if lower.contains("port") {
        Some("port")
    } else {
        None
    }
}

fn is_port_name(name: &str) -> bool {
    if let Some((prefix, op)) = name.split_once('.') {
        !prefix.is_empty()
            && !op.is_empty()
            && !op.contains('.')
            && prefix
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
            && op
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    } else {
        false
    }
}

fn is_none_owner(owner: &str) -> bool {
    let lower = owner.trim().to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "" | "-" | "—" | "–" | "none" | "n/a" | "tbd" | "shared"
    )
}

#[derive(Debug, Clone)]
struct OwnershipClaim {
    file: String,
    line: usize,
    namespace: &'static str, // "port" | "record" | "state" | "name"
    name: String,
    owner: String,
    port_kind: Option<&'static str>,
}

fn extract_contract_claims(rel_path: &str, text: &str) -> Vec<OwnershipClaim> {
    let mut claims = Vec::new();
    let mut in_fence = false;
    let mut fence_char = '\0';
    let mut heading_ns: Option<&'static str> = None;
    let lines: Vec<&str> = text.lines().collect();
    let mut idx = 0usize;

    while idx < lines.len() {
        let trimmed = lines[idx].trim();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            let fc = trimmed.chars().next().unwrap_or('`');
            if !in_fence {
                in_fence = true;
                fence_char = fc;
            } else if fc == fence_char {
                in_fence = false;
            }
            idx += 1;
            continue;
        }
        if in_fence {
            idx += 1;
            continue;
        }
        if trimmed.starts_with('#') {
            let h = trimmed.trim_start_matches('#').trim().to_ascii_lowercase();
            heading_ns = if h.contains("port") {
                Some("port")
            } else if h.contains("record") || h.contains("type") || h.contains("schema") {
                Some("record")
            } else if h.contains("state") || h.contains("world") || h.contains("storage") {
                Some("state")
            } else if h.contains("owner") || h.contains("registry") || h.contains("contract") {
                Some("name")
            } else {
                None
            };
            idx += 1;
            continue;
        }

        if trimmed.contains('|') && idx + 1 < lines.len() {
            let header = split_pipe_row(trimmed);
            let next_cells = split_pipe_row(lines[idx + 1].trim());
            if is_separator_row(&next_cells) {
                let mut col_name = None;
                let mut col_name_ns = heading_ns.unwrap_or("name");
                let mut col_owner = None;
                let mut col_kind = None;

                for (ci, cell) in header.iter().enumerate() {
                    let lc = cell.trim().to_ascii_lowercase();
                    if col_name.is_none() {
                        match lc.as_str() {
                            "port" | "port.op" | "port / op" => {
                                col_name = Some(ci);
                                col_name_ns = "port";
                            }
                            "record" | "type" | "record name" => {
                                col_name = Some(ci);
                                col_name_ns = "record";
                            }
                            "state" | "state key" | "world path" | "world pointer" | "key" => {
                                col_name = Some(ci);
                                col_name_ns = "state";
                            }
                            "name" | "symbol" | "contract name" | "resource" | "surface" => {
                                col_name = Some(ci);
                            }
                            _ => {}
                        }
                    }
                    if col_owner.is_none()
                        && matches!(
                            lc.as_str(),
                            "owner"
                                | "owning prompt"
                                | "owner prompt"
                                | "owning slice"
                                | "slice owner"
                                | "owned by"
                        )
                    {
                        col_owner = Some(ci);
                    }
                    if col_kind.is_none()
                        && matches!(
                            lc.as_str(),
                            "kind" | "port kind" | "resource kind" | "binding" | "binding kind"
                        )
                    {
                        col_kind = Some(ci);
                    }
                }

                idx += 2;
                while idx < lines.len() && lines[idx].trim().contains('|') {
                    let row_line = idx + 1;
                    let cells = split_pipe_row(lines[idx].trim());
                    if !is_separator_row(&cells) {
                        if let Some(ni) = col_name {
                            let raw_name =
                                clean_cell(cells.get(ni).map(String::as_str).unwrap_or(""));
                            let raw_owner = col_owner
                                .and_then(|oi| cells.get(oi))
                                .map(|s| clean_cell(s))
                                .unwrap_or_default();
                            let raw_kind = col_kind
                                .and_then(|ki| cells.get(ki))
                                .map(|s| clean_cell(s))
                                .unwrap_or_default();

                            if !raw_name.is_empty() && !matches!(raw_name.as_str(), "-" | "—") {
                                let (ns, norm_name) =
                                    if let Some(rest) = raw_name.strip_prefix("port:") {
                                        ("port", rest.trim().to_string())
                                    } else if let Some(rest) = raw_name.strip_prefix("record:") {
                                        ("record", rest.trim().to_string())
                                    } else if let Some(rest) = raw_name.strip_prefix("state:") {
                                        ("state", rest.trim().to_string())
                                    } else if col_name_ns == "name" && is_port_name(&raw_name) {
                                        ("port", raw_name.clone())
                                    } else if col_name_ns == "name" && raw_name.starts_with('/') {
                                        ("state", raw_name.clone())
                                    } else {
                                        (col_name_ns, raw_name.clone())
                                    };
                                let port_kind = if ns == "port" || is_port_name(&norm_name) {
                                    normalize_port_kind(&raw_kind)
                                } else {
                                    None
                                };
                                if !is_none_owner(&raw_owner) || port_kind.is_some() {
                                    claims.push(OwnershipClaim {
                                        file: rel_path.to_string(),
                                        line: row_line,
                                        namespace: ns,
                                        name: norm_name,
                                        owner: raw_owner,
                                        port_kind,
                                    });
                                }
                            }
                        }
                    }
                    idx += 1;
                }
                continue;
            }
        }
        idx += 1;
    }

    claims
}

/// Collect offline findings for `product/plan.md ## Runs` slice planning AND
/// cross-contract shared name / port-kind ownership (`contracts/*.md`).
pub fn collect_contract_and_slice_findings<F>(
    allowed_files: &[String],
    read_file: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    let existing_stories: Vec<String> = allowed_files
        .iter()
        .filter(|p| is_lintable_story_path(p))
        .cloned()
        .collect();
    collect_contract_and_slice_findings_with_stories(allowed_files, &existing_stories, read_file)
}

pub fn collect_contract_and_slice_findings_with_stories<F>(
    allowed_files: &[String],
    existing_stories: &[String],
    mut read_file: F,
) -> Vec<RawFinding>
where
    F: FnMut(&str) -> Option<String>,
{
    let mut findings = Vec::new();
    let allowed_set: HashSet<&str> = allowed_files.iter().map(String::as_str).collect();

    // 1. Validate `product/plan.md ## Runs` via pure `plan_slices_with_options`
    if allowed_set.contains(PLAN_PATH) {
        if let Some(plan_text) = read_file(PLAN_PATH) {
            let plan = plan_slices_with_options(
                Some(&plan_text),
                Some(PLAN_PATH),
                None,
                Some(existing_stories),
            );
            for f in plan.findings {
                if is_suppressed_in_markdown(&plan_text, &f.code) {
                    continue;
                }
                let fix_hint = match f.code.as_str() {
                    "slice-duplicate-run" => {
                        "Rename or remove the duplicate `Run` row in `product/plan.md ## Runs`."
                    }
                    "slice-unknown-need" => {
                        "Replace the unknown `Needs` entry with a declared `Run` ID or a Stage 0 placeholder (`plan PR`, `—`)."
                    }
                    "slice-dependency-cycle" => {
                        "Break the `Needs` dependency cycle in `product/plan.md ## Runs` so runs form an acyclic DAG."
                    }
                    "slice-empty-owns" => {
                        "Populate the `Owns` cell with exclusive repo-relative path patterns for this slice."
                    }
                    "slice-invalid-owns-path" => {
                        "Rewrite the `Owns` pattern as a safe repo-relative POSIX glob without `..`, leading `/`, `?`, `[]`, `{}`, `!`, whitespace, or bare `*`/`**`."
                    }
                    "slice-claims-frozen-stage0" => {
                        "Remove the frozen Stage 0 path (`product/`, `contracts/`, `pdd.json`, `AGENTS.md`, `CLAUDE.md`, `.gitattributes`, `.pdd/`) from `Owns`; only the coordinator edits Stage 0 files."
                    }
                    "slice-owns-overlap" => {
                        "Give concurrent slices disjoint `Owns` patterns or order one slice after the other via `Needs`."
                    }
                    "contract-owner-collision" => {
                        "Assign each `port:`, `record:`, or `state:` contract name to a single slice in `Owns`."
                    }
                    "slice-overloaded" => {
                        "Split overloaded slices in `product/plan.md ## Runs` into balanced disjoint slices (<= 4 pending Stories each) with explicit `Owns` paths."
                    }
                    "slice-stories-unparseable" => {
                        "Use explicit Story IDs or inclusive ranges (such as `S01-S04`) in `product/plan.md ## Runs`."
                    }
                    _ => "Update `product/plan.md ## Runs` to satisfy the slice plan contract.",
                };
                findings.push(
                    RawFinding::new(
                        f.path,
                        f.line,
                        15,
                        f.code,
                        "slices",
                        f.severity,
                        f.message,
                        Some(fix_hint.to_string()),
                    )
                    .with_rerun("pdd lint --contracts"),
                );
            }
        }
    }

    // 2. Validate contract-name ownership & port-prefix kind uniformity across `contracts/*.md`
    let mut contract_files: Vec<&str> = allowed_files
        .iter()
        .map(String::as_str)
        .filter(|p| p.starts_with("contracts/") && p.ends_with(".md"))
        .collect();
    contract_files.sort();

    let mut owner_by_key: BTreeMap<(String, String), (String, usize, String)> = BTreeMap::new();
    let mut kind_by_prefix: BTreeMap<String, (String, String, usize, String)> = BTreeMap::new();
    let mut file_suppressed_owner: HashSet<String> = HashSet::new();
    let mut file_suppressed_kind: HashSet<String> = HashSet::new();

    for rel in contract_files {
        let Some(text) = read_file(rel) else {
            continue;
        };
        if is_suppressed_in_markdown(&text, "contract-owner-collision") {
            file_suppressed_owner.insert(rel.to_string());
        }
        if is_suppressed_in_markdown(&text, "port-kind-collision") {
            file_suppressed_kind.insert(rel.to_string());
        }
        let claims = extract_contract_claims(rel, &text);
        for claim in claims {
            if !is_none_owner(&claim.owner) {
                let key = (claim.namespace.to_string(), claim.name.clone());
                let norm_owner = claim.owner.to_ascii_lowercase();
                if let Some((first_file, first_line, first_owner)) = owner_by_key.get(&key) {
                    if *first_owner != norm_owner && !file_suppressed_owner.contains(&claim.file) {
                        findings.push(
                            RawFinding::new(
                                claim.file.clone(),
                                claim.line,
                                16,
                                "contract-owner-collision",
                                "contracts",
                                "error",
                                format!(
                                    "Shared {} `{}` is claimed by owner `{}` here, conflicting with `{}` at {}:{first_line}.",
                                    claim.namespace, claim.name, claim.owner, first_owner, first_file
                                ),
                                Some(
                                    "Assign exactly one canonical owner for each shared port, record, and state key before spawning parallel workers."
                                        .to_string(),
                                ),
                            )
                            .with_rerun("pdd lint --contracts"),
                        );
                    }
                } else {
                    owner_by_key.insert(key, (claim.file.clone(), claim.line, norm_owner));
                }
            }

            if let Some(kind) = claim.port_kind {
                if let Some((prefix, _op)) = claim.name.split_once('.') {
                    if let Some((first_kind, first_file, first_line, first_port)) =
                        kind_by_prefix.get(prefix)
                    {
                        // Mixing compatible read/write storage kinds on same prefix (e.g. kv/world) is same kind;
                        // mixing different kinds (e.g. `port` vs `fixture`) collides!
                        if first_kind != kind && !file_suppressed_kind.contains(&claim.file) {
                            findings.push(
                                RawFinding::new(
                                    claim.file.clone(),
                                    claim.line,
                                    17,
                                    "port-kind-collision",
                                    "contracts",
                                    "error",
                                    format!(
                                        "Port `{}` declares kind `{kind}`, conflicting with `{first_port}` (kind `{first_kind}` at {}:{first_line}) on shared prefix `{prefix}`.",
                                        claim.name, first_file
                                    ),
                                    Some(format!(
                                        "Use distinct prefixes or a single consistent resource kind for `{prefix}.*` ports."
                                    )),
                                )
                                .with_rerun("pdd lint --contracts"),
                            );
                        }
                    } else {
                        kind_by_prefix.insert(
                            prefix.to_string(),
                            (
                                kind.to_string(),
                                claim.file.clone(),
                                claim.line,
                                claim.name.clone(),
                            ),
                        );
                    }
                }
            }
        }
    }

    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catches_cross_contract_owner_and_port_kind_collisions() {
        let c1 = r#"# Ports

| Port | Kind | Owner |
|---|---|---|
| `journal.claim` | `port` | `prompts/server/journal.prompt.md` |
| `orders.create` | `port` | `prompts/api/orders.prompt.md` |
"#;
        let c2 = r#"# Worker Ports

| Port | Kind | Owner |
|---|---|---|
| `journal.lookup` | `fixture` | `prompts/worker/journal.prompt.md` |
| `orders.create` | `port` | `prompts/worker/orders.prompt.md` |
"#;
        let files = vec!["contracts/a.md".to_string(), "contracts/b.md".to_string()];
        let findings = collect_contract_and_slice_findings(&files, |p| match p {
            "contracts/a.md" => Some(c1.to_string()),
            "contracts/b.md" => Some(c2.to_string()),
            _ => None,
        });
        let codes: Vec<&str> = findings.iter().map(|f| f.code()).collect();
        assert!(codes.contains(&"port-kind-collision"), "{codes:?}");
        assert!(codes.contains(&"contract-owner-collision"), "{codes:?}");
    }

    #[test]
    fn clean_contracts_with_consistent_owners_pass() {
        let c1 = r#"# Ownership

| Name | Kind | Owner |
|---|---|---|
| `port:orders.create` | `port` | `prompts/api/orders.prompt.md` |
| `port:orders.cancel` | `port` | `prompts/api/orders.prompt.md` |
| `record:Order` | `record` | `contracts/orders.md` |
| `state:/orders` | `state` | `prompts/api/orders.prompt.md` |
"#;
        let files = vec!["contracts/orders.md".to_string()];
        let findings = collect_contract_and_slice_findings(&files, |_| Some(c1.to_string()));
        assert!(findings.is_empty(), "{findings:?}");
    }
}

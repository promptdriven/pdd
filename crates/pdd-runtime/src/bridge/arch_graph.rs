// Prompt: prompts/cli/runtime-seam.prompt.md

//! Derive and safely write a strict `pdd.arch-graph.v1` snapshot (`.pdd/arch-graph.json`) for
//! hosted `pdd test` (`check`) and `pdd <PROMPT.md|STORY|.>` (`try`) sessions so `@promptdriven/runtime-client`
//! can attach `arch_graph` for the Debugger Architecture View.

use super::{CheckOptions, TryOptions};
use pdd_core::graph::{derive_arch_graph, ArchGraph, ARCH_GRAPH_SCHEMA};
use pdd_core::ownership::HEAD_LIMIT;
use pdd_core::runtime_scope::RuntimeUploadPolicy;
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::fs_safe::{
    read_safe_head_utf8, read_safe_utf8, write_atomic_private, DEFAULT_MAX_FILE_BYTES,
};
use pdd_infra::git::{git_files, git_root};
use pdd_infra::project_ignore::ensure_project_ignore;
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::{json, Map, Value};
use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::sync::OnceLock;
use url::Url;

pub const ARCH_GRAPH_REL_PATH: &str = ".pdd/arch-graph.json";
const MAX_ARCH_GRAPH_BYTES: usize = 2 * 1024 * 1024;
const MAX_LIST_ITEMS: usize = 50_000;
const MAX_SUBLIST_ITEMS: usize = 1_000;

const SECRET_DIRS: &[&str] = &["secrets", ".ssh", ".codex", ".terraform", ".aws"];
const SECRET_EXACT_NAMES: &[&str] = &[
    "auth.json",
    "credentials.json",
    "id_rsa",
    "id_ed25519",
    "id_ecdsa",
    "id_dsa",
    ".npmrc",
    ".netrc",
    ".git-credentials",
    ".pypirc",
];
const SECRET_EXTS: &[&str] = &[
    ".pem",
    ".key",
    ".p12",
    ".pfx",
    ".keystore",
    ".tfstate",
    ".tfvars",
];

/// Decide whether a hosted command should derive and attach `.pdd/arch-graph.json`.
pub fn plan_arch_graph_attachment(
    command: &str,
    flags: &[&str],
    has_git_root: bool,
) -> Option<&'static str> {
    if !has_git_root {
        return None;
    }
    let skip = match command {
        "check" => flags.iter().any(|flag| {
            matches!(
                *flag,
                "--read"
                    | "--retry"
                    | "--reconcile"
                    | "--reconcile-stale"
                    | "--files"
                    | "--explain-bindings"
                    | "--local"
                    | "--lint"
            )
        }),
        "try" => flags
            .iter()
            .any(|flag| matches!(*flag, "--stop" | "--save-last")),
        _ => return None,
    };
    if skip {
        None
    } else {
        Some(ARCH_GRAPH_REL_PATH)
    }
}

pub(super) fn should_attach_check_arch_graph(opts: &CheckOptions) -> bool {
    let candidates = [
        (opts.read.is_some(), "--read"),
        (opts.retry.is_some(), "--retry"),
        (opts.reconcile.is_some(), "--reconcile"),
        (opts.reconcile_stale, "--reconcile-stale"),
        (opts.files, "--files"),
        (opts.explain_bindings, "--explain-bindings"),
        (opts.local_only, "--local"),
        (opts.lint_only, "--lint"),
    ];
    let flags: Vec<&str> = candidates
        .into_iter()
        .filter_map(|(active, flag)| active.then_some(flag))
        .collect();
    plan_arch_graph_attachment("check", &flags, true).is_some()
}

pub(super) fn should_attach_try_arch_graph(opts: &TryOptions) -> bool {
    let candidates = [(opts.stop, "--stop"), (opts.save_last, "--save-last")];
    let flags: Vec<&str> = candidates
        .into_iter()
        .filter_map(|(active, flag)| active.then_some(flag))
        .collect();
    plan_arch_graph_attachment("try", &flags, true).is_some()
}

fn is_repo_path(value: &str) -> bool {
    if value.trim().is_empty() || value.len() > 1_000 {
        return false;
    }
    let bytes = value.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    if value
        .chars()
        .any(|c| c == '\\' || c == '#' || (c as u32) <= 0x1f || (c as u32) == 0x7f)
    {
        return false;
    }
    value.split('/').all(|part| {
        !part.is_empty() && part != "." && part != ".." && !part.eq_ignore_ascii_case(".git")
    })
}

fn is_secret_path(raw: &str) -> bool {
    let lower = raw.to_ascii_lowercase();
    let trimmed = lower.trim_end_matches('/');
    let base = trimmed.rsplit('/').next().unwrap_or(trimmed);
    if base.starts_with(".env")
        || SECRET_EXACT_NAMES.contains(&base)
        || SECRET_EXTS
            .iter()
            .any(|ext| base.ends_with(ext) && base.len() > ext.len())
    {
        return true;
    }
    if lower.split('/').any(|part| SECRET_DIRS.contains(&part)) {
        return true;
    }
    lower == ".docker/config.json"
        || lower.ends_with("/.docker/config.json")
        || lower == ".pdd/agents.json"
        || lower.ends_with("/.pdd/agents.json")
        || lower == ".config/pdd/agents.json"
        || lower.ends_with("/.config/pdd/agents.json")
}

fn is_safe_repo_path(value: &str) -> bool {
    is_repo_path(value) && !is_secret_path(value)
}

fn is_node_id(value: &str) -> bool {
    if !is_safe_repo_path(value) {
        return false;
    }
    if value.contains('/') {
        return true;
    }
    let chars: Vec<char> = value.chars().collect();
    chars
        .windows(3)
        .any(|w| w[0] != '.' && w[1] == '.' && w[2] != '.')
}

fn is_folder(value: &str) -> bool {
    value == "." || is_safe_repo_path(value)
}

fn is_reference(value: &str) -> bool {
    let normalized = value.trim().replace('\\', "/");
    let before_hash = normalized.split('#').next().unwrap_or("");
    !is_secret_path(before_hash)
}

fn is_allowed_node_kind(kind: &str) -> bool {
    matches!(
        kind,
        "prompt" | "contract" | "drawing" | "story" | "scenario" | "app_map" | "code"
    )
}

fn is_allowed_edge_kind(kind: &str) -> bool {
    matches!(
        kind,
        "depends_prompt"
            | "uses_contract"
            | "uses_drawing"
            | "owns_code"
            | "tests_scenario"
            | "verifies_story"
            | "maps"
            | "world_writer"
    )
}

fn extra_credential_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:AKIA|ASIA)[A-Z0-9]{16}|sk-(?:proj|svcacct|or)-[A-Za-z0-9_-]+")
            .expect("valid regex")
    })
}

fn url_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r#"(?i)https?://[^\s"'<>]+"#).expect("valid regex"))
}

fn secret_param_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)token|password|secret|api[_-]?key|authorization|cookie|credential|^(?:key|auth|signature)$",
        )
        .expect("valid regex")
    })
}

fn has_credential_shape(text: &str) -> bool {
    if redact_secrets(text, &[]) != text || extra_credential_re().is_match(text) {
        return true;
    }
    for m in url_re().find_iter(text) {
        if let Ok(parsed) = Url::parse(m.as_str()) {
            if !parsed.username().is_empty()
                || parsed.password().is_some()
                || parsed
                    .query_pairs()
                    .any(|(k, _)| secret_param_re().is_match(&k))
            {
                return true;
            }
            let path = parsed.path();
            if path.starts_with("/s/") || path.starts_with("/r/") {
                return true;
            }
        }
    }
    false
}

fn value_has_credential(value: &Value) -> bool {
    match value {
        Value::String(s) => has_credential_shape(s),
        Value::Array(items) => items.iter().any(value_has_credential),
        Value::Object(map) => map.values().any(value_has_credential),
        _ => false,
    }
}

fn ws_allows(workspace: Option<&WorkspacePolicy>, path: &str) -> bool {
    workspace.is_none_or(|ws| ws.allows(path))
}

fn normalize_parts(graph: &ArchGraph, workspace: Option<&WorkspacePolicy>) -> Vec<Value> {
    if !ws_allows(workspace, "product/map.md") {
        return Vec::new();
    }
    graph
        .parts
        .iter()
        .filter_map(|p| {
            let folder = p.folder.as_deref()?;
            let what = p.what.as_deref()?;
            if !is_folder(folder) || what.trim().is_empty() || p.line == 0 {
                return None;
            }
            Some(json!({ "id": p.id, "folder": folder, "what": what, "line": p.line }))
        })
        .take(MAX_LIST_ITEMS)
        .collect()
}

fn normalize_nodes(
    graph: &ArchGraph,
    workspace: Option<&WorkspacePolicy>,
) -> (Vec<Value>, HashSet<String>) {
    let mut seen = HashSet::new();
    let mut nodes = Vec::new();
    for n in &graph.nodes {
        if nodes.len() >= MAX_LIST_ITEMS {
            break;
        }
        if !is_node_id(&n.id)
            || !is_allowed_node_kind(n.kind)
            || !ws_allows(workspace, &n.id)
            || !seen.insert(n.id.clone())
        {
            continue;
        }
        let mut obj = Map::new();
        obj.insert("id".to_string(), Value::String(n.id.clone()));
        obj.insert("kind".to_string(), Value::String(n.kind.to_string()));
        if let Some(ref title) = n.title {
            obj.insert("title".to_string(), Value::String(title.clone()));
        }
        if let Some(native_only) = n.native_only {
            obj.insert("native_only".to_string(), Value::Bool(native_only));
        }
        if let Some(ref part) = n.part {
            obj.insert("part".to_string(), Value::String(part.clone()));
        }
        if let Some(ref bm) = n.build_module {
            if is_folder(bm) {
                obj.insert("build_module".to_string(), Value::String(bm.clone()));
            }
        }
        nodes.push(Value::Object(obj));
    }
    (nodes, seen)
}

fn normalize_edges(graph: &ArchGraph, valid_nodes: &HashSet<String>) -> Vec<Value> {
    let mut seen = HashSet::new();
    let mut edges = Vec::new();
    for e in &graph.edges {
        if edges.len() >= MAX_LIST_ITEMS {
            break;
        }
        if !valid_nodes.contains(&e.from)
            || !valid_nodes.contains(&e.to)
            || !is_allowed_edge_kind(e.kind)
        {
            continue;
        }
        let key = (
            e.from.clone(),
            e.to.clone(),
            e.kind.to_string(),
            e.anchor.clone(),
        );
        if !seen.insert(key) {
            continue;
        }
        let mut obj = Map::new();
        obj.insert("from".to_string(), Value::String(e.from.clone()));
        obj.insert("to".to_string(), Value::String(e.to.clone()));
        obj.insert("kind".to_string(), Value::String(e.kind.to_string()));
        if let Some(line) = e.line.filter(|&l| l > 0) {
            obj.insert("source_line".to_string(), Value::Number(line.into()));
        }
        if let Some(ref anchor) = e.anchor {
            obj.insert("anchor".to_string(), Value::String(anchor.clone()));
        }
        if let Some(ref via) = e.via {
            let mut clean_via: Vec<String> =
                via.iter().filter(|v| is_reference(v)).cloned().collect();
            clean_via.sort();
            clean_via.truncate(MAX_SUBLIST_ITEMS);
            obj.insert(
                "via".to_string(),
                Value::Array(clean_via.into_iter().map(Value::String).collect()),
            );
        }
        edges.push(Value::Object(obj));
    }
    edges
}

fn normalize_boundaries(graph: &ArchGraph, workspace: Option<&WorkspacePolicy>) -> Vec<Value> {
    graph
        .boundaries
        .iter()
        .filter_map(|b| {
            let contract = b
                .contract
                .as_deref()?
                .split('#')
                .next()
                .unwrap_or("")
                .trim();
            if contract.is_empty()
                || !is_safe_repo_path(contract)
                || !is_safe_repo_path(&b.source)
                || b.line == 0
                || !ws_allows(workspace, contract)
                || !ws_allows(workspace, &b.source)
            {
                return None;
            }
            let from: Vec<String> = b.from.iter().take(MAX_SUBLIST_ITEMS).cloned().collect();
            let to: Vec<String> = b.to.iter().take(MAX_SUBLIST_ITEMS).cloned().collect();
            Some(json!({
                "from": from,
                "to": to,
                "what_crosses": b.what_crosses,
                "contract": contract,
                "source": b.source,
                "line": b.line,
            }))
        })
        .take(MAX_LIST_ITEMS)
        .collect()
}

fn normalize_world_writers(graph: &ArchGraph, workspace: Option<&WorkspacePolicy>) -> Vec<Value> {
    graph
        .world_writers
        .iter()
        .filter_map(|w| {
            if !is_reference(&w.writer)
                || !is_safe_repo_path(w.source)
                || w.line == 0
                || !ws_allows(workspace, w.source)
            {
                return None;
            }
            Some(json!({
                "key": w.key,
                "writer": w.writer,
                "source": w.source,
                "line": w.line,
            }))
        })
        .take(MAX_LIST_ITEMS)
        .collect()
}

/// Project `pdd-core`'s `ArchGraph` into the strict wire schema enforced by
/// `@promptdriven/runtime-client`'s `validateArchGraph`.
pub(crate) fn normalize_arch_graph_for_wire(
    graph: &ArchGraph,
    workspace: Option<&WorkspacePolicy>,
) -> Option<Value> {
    if graph.schema_version != ARCH_GRAPH_SCHEMA {
        return None;
    }
    let parts = normalize_parts(graph, workspace);
    let mut architecture_docs: Vec<String> = graph
        .architecture_docs
        .iter()
        .filter(|p| is_safe_repo_path(p) && ws_allows(workspace, p))
        .cloned()
        .collect();
    architecture_docs.sort();
    architecture_docs.truncate(MAX_LIST_ITEMS);
    let (nodes, valid_nodes) = normalize_nodes(graph, workspace);
    let edges = normalize_edges(graph, &valid_nodes);
    let boundaries = normalize_boundaries(graph, workspace);
    let world_writers = normalize_world_writers(graph, workspace);

    let wire = json!({
        "schema_version": ARCH_GRAPH_SCHEMA,
        "parts": parts,
        "architecture_docs": architecture_docs,
        "nodes": nodes,
        "edges": edges,
        "boundaries": boundaries,
        "world_writers": world_writers,
    });
    (!value_has_credential(&wire)).then_some(wire)
}

/// Best-effort derive, validate, and write `.pdd/arch-graph.json`.
/// Returns the path to forward to `runtime-runner.mjs` (`.pdd/arch-graph.json` when running at
/// the repository root, or the canonical path inside the root when running from a subdirectory).
/// Returns `None` without failing if the workspace is not a Git repository, derivation or
/// safety validation fails, or the path cannot be written safely.
pub(super) fn prepare_arch_graph(
    cwd: &Path,
    runtime_policy: &RuntimeUploadPolicy,
) -> Option<String> {
    let root = git_root(cwd)?;
    let root = fs::canonicalize(&root).ok()?;
    let workspace = match load_workspace_policy(&root) {
        Ok(ws) if ws.is_configured() => Some(ws),
        Ok(_) => None,
        Err(_) => return None,
    };
    let mut files = git_files(&root).ok()?;
    if runtime_policy.is_configured() || workspace.is_some() {
        files.retain(|rel| {
            let ok_runtime = !runtime_policy.is_configured() || runtime_policy.allows(rel);
            let ok_workspace = workspace.as_ref().is_none_or(|ws| ws.allows(rel));
            ok_runtime && ok_workspace
        });
    }
    let read = |rel: &str| read_safe_utf8(&root, rel, DEFAULT_MAX_FILE_BYTES);
    let read_head = |rel: &str| read_safe_head_utf8(&root, rel, HEAD_LIMIT + 1);
    let graph = derive_arch_graph(&files, &read, &read_head);
    let wire = normalize_arch_graph_for_wire(&graph, workspace.as_ref())?;
    let bytes = serde_json::to_vec(&wire).ok()?;
    if bytes.len() > MAX_ARCH_GRAPH_BYTES {
        return None;
    }
    // Ensure `.pdd/.gitignore` exists locally (ignoring itself and `arch-graph.json`) without
    // modifying any existing file or dirtying `git status`.
    ensure_project_ignore(&root, true).ok()?;
    let target = root.join(ARCH_GRAPH_REL_PATH);
    if let Ok(meta) = fs::symlink_metadata(&target) {
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return None;
        }
    }
    write_atomic_private(&target, &bytes, 0o755, 0o600).ok()?;
    let canonical_cwd = fs::canonicalize(cwd).ok()?;
    if canonical_cwd == root {
        Some(ARCH_GRAPH_REL_PATH.to_string())
    } else if canonical_cwd.starts_with(&root) {
        Some(target.to_string_lossy().into_owned())
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pdd_core::graph::product::{ArchBoundary, ArchPart, ArchWorldWriter};
    use pdd_core::graph::{ArchEdge, ArchNode};
    use std::process::Command;

    #[test]
    fn plan_attachment_allows_hosted_check_and_try_and_skips_dry_runs() {
        assert_eq!(
            plan_arch_graph_attachment("check", &[], true),
            Some(ARCH_GRAPH_REL_PATH)
        );
        assert_eq!(
            plan_arch_graph_attachment("try", &["--no-open"], true),
            Some(ARCH_GRAPH_REL_PATH)
        );
        for flag in [
            "--read",
            "--retry",
            "--reconcile",
            "--reconcile-stale",
            "--files",
            "--explain-bindings",
            "--local",
            "--lint",
        ] {
            assert_eq!(
                plan_arch_graph_attachment("check", &[flag], true),
                None,
                "{flag}"
            );
        }
        assert_eq!(plan_arch_graph_attachment("try", &["--stop"], true), None);
        assert_eq!(
            plan_arch_graph_attachment("try", &["--save-last"], true),
            None
        );
        assert_eq!(plan_arch_graph_attachment("check", &[], false), None);
        assert_eq!(plan_arch_graph_attachment("jobs", &[], true), None);

        // Production option predicates delegate to plan_arch_graph_attachment for every skip flag.
        assert!(should_attach_check_arch_graph(&CheckOptions::default()));
        for (label, opts) in [
            (
                "--read",
                CheckOptions {
                    read: Some(None),
                    ..CheckOptions::default()
                },
            ),
            (
                "--retry",
                CheckOptions {
                    retry: Some("batch-1".to_string()),
                    ..CheckOptions::default()
                },
            ),
            (
                "--reconcile",
                CheckOptions {
                    reconcile: Some("batch-1".to_string()),
                    ..CheckOptions::default()
                },
            ),
            (
                "--reconcile-stale",
                CheckOptions {
                    reconcile_stale: true,
                    ..CheckOptions::default()
                },
            ),
            (
                "--files",
                CheckOptions {
                    files: true,
                    ..CheckOptions::default()
                },
            ),
            (
                "--explain-bindings",
                CheckOptions {
                    explain_bindings: true,
                    ..CheckOptions::default()
                },
            ),
            (
                "--local",
                CheckOptions {
                    local_only: true,
                    ..CheckOptions::default()
                },
            ),
            (
                "--lint",
                CheckOptions {
                    lint_only: true,
                    ..CheckOptions::default()
                },
            ),
        ] {
            assert!(
                !should_attach_check_arch_graph(&opts),
                "expected check {label} to skip arch graph"
            );
        }
        assert!(should_attach_try_arch_graph(&TryOptions::default()));
        for (label, opts) in [
            (
                "--stop",
                TryOptions {
                    stop: true,
                    ..TryOptions::default()
                },
            ),
            (
                "--save-last",
                TryOptions {
                    save_last: true,
                    ..TryOptions::default()
                },
            ),
        ] {
            assert!(
                !should_attach_try_arch_graph(&opts),
                "expected try {label} to skip arch graph"
            );
        }
    }

    #[test]
    fn normalize_strips_boundary_contracts_and_anchors_and_rejects_credentials() {
        let graph = ArchGraph {
            schema_version: ARCH_GRAPH_SCHEMA,
            parts: vec![
                ArchPart {
                    id: "cli".to_string(),
                    folder: Some("prompts/cli".to_string()),
                    what: Some("CLI part".to_string()),
                    line: 5,
                },
                ArchPart {
                    id: "incomplete".to_string(),
                    folder: None,
                    what: Some("Missing folder".to_string()),
                    line: 6,
                },
            ],
            architecture_docs: vec!["product/architecture.md".to_string()],
            nodes: vec![
                ArchNode {
                    id: "prompts/cli/app.prompt.md".to_string(),
                    kind: "prompt",
                    title: Some("App".to_string()),
                    native_only: Some(false),
                    part: Some("cli".to_string()),
                    build_module: None,
                },
                ArchNode {
                    id: "no-dot-or-slash".to_string(),
                    kind: "code",
                    title: None,
                    native_only: None,
                    part: None,
                    build_module: None,
                },
            ],
            edges: vec![ArchEdge {
                from: "prompts/cli/app.prompt.md".to_string(),
                to: "no-dot-or-slash".to_string(),
                kind: "owns_code",
                line: None,
                anchor: None,
                via: Some(vec!["header".to_string()]),
            }],
            boundaries: vec![
                ArchBoundary {
                    from: vec!["caller".to_string()],
                    to: vec!["cli".to_string()],
                    what_crosses: "args".to_string(),
                    contract: Some("contracts/cli.md#cliinvocation".to_string()),
                    contracts: vec![
                        "contracts/cli.md#cliinvocation".to_string(),
                        "contracts/cli.md#clioutput".to_string(),
                    ],
                    source: "product/plan.md".to_string(),
                    line: 9,
                },
                ArchBoundary {
                    from: vec!["a".to_string()],
                    to: vec!["b".to_string()],
                    what_crosses: "none".to_string(),
                    contract: None,
                    contracts: Vec::new(),
                    source: "product/plan.md".to_string(),
                    line: 10,
                },
            ],
            world_writers: vec![ArchWorldWriter {
                key: "orders".to_string(),
                writer: "prompts/cli/app.prompt.md".to_string(),
                source: "contracts/world.md",
                line: 4,
            }],
        };

        let wire = normalize_arch_graph_for_wire(&graph, None).expect("valid wire graph");
        assert_eq!(wire["parts"].as_array().unwrap().len(), 1);
        assert_eq!(wire["nodes"].as_array().unwrap().len(), 1);
        assert_eq!(wire["edges"].as_array().unwrap().len(), 0);
        let boundaries = wire["boundaries"].as_array().unwrap();
        assert_eq!(boundaries.len(), 1);
        assert_eq!(boundaries[0]["contract"], "contracts/cli.md");
        assert!(boundaries[0].get("contracts").is_none());

        let mut bad = graph;
        bad.nodes[0].title = Some("Leak ghp_1234567890abcdef".to_string());
        assert!(normalize_arch_graph_for_wire(&bad, None).is_none());
    }

    #[test]
    fn prepare_writes_gitignored_snapshot_for_minimal_repo_and_handles_subdir() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());
        fs::create_dir_all(root.join("prompts/sub")).unwrap();
        fs::write(root.join("prompts/app.prompt.md"), "# App\n\nRuns.\n").unwrap();
        let policy = RuntimeUploadPolicy::unconfigured();

        let rel = prepare_arch_graph(root, &policy).expect("expected arch graph path");
        assert_eq!(rel, ARCH_GRAPH_REL_PATH);
        let content = fs::read_to_string(root.join(ARCH_GRAPH_REL_PATH)).unwrap();
        let doc: Value = serde_json::from_str(&content).unwrap();
        assert_eq!(doc["schema_version"], ARCH_GRAPH_SCHEMA);
        assert_eq!(doc["nodes"].as_array().unwrap().len(), 1);

        // .pdd/arch-graph.json and local .pdd/.gitignore must not appear in git status.
        let status = Command::new("git")
            .args(["status", "--porcelain"])
            .current_dir(root)
            .output()
            .unwrap();
        let status_text = String::from_utf8_lossy(&status.stdout);
        assert!(
            !status_text.contains(".pdd/"),
            "unexpected .pdd entry in git status: {status_text}"
        );

        // Running from a subdirectory returns an absolute path inside the canonical root.
        let sub_path = prepare_arch_graph(&root.join("prompts/sub"), &policy).unwrap();
        assert!(Path::new(&sub_path).is_absolute());
        assert!(sub_path.ends_with(".pdd/arch-graph.json"));
    }

    #[test]
    fn prepare_returns_none_outside_git_repo() {
        let tmp = tempfile::tempdir().unwrap();
        assert!(prepare_arch_graph(tmp.path(), &RuntimeUploadPolicy::unconfigured()).is_none());
    }
}

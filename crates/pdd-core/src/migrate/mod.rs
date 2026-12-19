// Prompt: prompts/cli/migration-plan.prompt.md

//! `plan_prompt_batches`: plan which code modules move into prompt space, in which batches, and
//! which dependencies keep running as code (#4136). It reads files only through the function it
//! is given, makes no AI or network calls, and writes nothing.

pub mod js;

use crate::ownership::{header_entries, is_test_owned_path, HEAD_LIMIT};
use js::{is_source_path, join_relative, resolution_candidates, scan_module, ExportEntry};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const MIGRATION_PLAN_SCHEMA: &str = "pdd.migration-plan.v1";

/// Folders that never hold source to migrate.
const SKIPPED_DIRS: &[&str] = &[
    "node_modules",
    "dist",
    "build",
    "coverage",
    "vendor",
    ".pdd",
    ".git",
    "fixtures",
];

/// Batch size limits. PDD sets them; a component over a limit is reported, never split.
#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
pub struct PlanLimits {
    pub max_batch_files: usize,
    pub max_batch_bytes: usize,
    /// The most modules the planner reads while following imports from the selection.
    pub max_modules_read: usize,
}

impl Default for PlanLimits {
    fn default() -> Self {
        Self {
            max_batch_files: 8,
            max_batch_bytes: 256 * 1024,
            max_modules_read: 2000,
        }
    }
}

/// What to plan. `read` returns a file's current working-tree text, so unsaved edits count.
pub struct PlanRequest<'a> {
    pub files: &'a [String],
    pub read: &'a dyn Fn(&str) -> Option<String>,
    /// Module IDs, file paths or `module#operation` names to migrate.
    pub selections: &'a [String],
    /// Explicit modules: ID → files. Files not listed are one module each, named by their path.
    pub modules: &'a BTreeMap<String, Vec<String>>,
    /// Explicit targets for specifiers the scanner cannot resolve, such as `#db` → `src/db.js`.
    pub import_map: &'a BTreeMap<String, String>,
    /// Modules already active as prompts (from earlier migrations), besides header-owned files.
    pub active: &'a BTreeSet<String>,
    pub limits: PlanLimits,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct PinnedFile {
    pub path: String,
    pub sha256: String,
    pub bytes: usize,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ContractExport {
    pub name: String,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub returns: Option<String>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct PlannedModule {
    pub id: String,
    /// `selected` (migrate now), `code` (keep running as code) or `prompt` (already a prompt).
    pub role: &'static str,
    pub files: Vec<PinnedFile>,
    pub operations: Vec<String>,
    pub exports: Vec<ContractExport>,
    /// Changes only when the exported names or signatures change.
    pub contract_digest: String,
    /// Changes when any byte of the module's files changes.
    pub implementation_digest: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub owner_prompt: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scc: Option<String>,
    /// Error strings the module throws, for example `OUT_OF_STOCK`.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub domain_errors: Vec<String>,
    /// Outside resources the module reaches directly: `filesystem`, `network`, `process` or
    /// `database`. Effects of the modules it imports are listed on those modules.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub effects: Vec<&'static str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub externals: Vec<String>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct PlannedEdge {
    pub from: String,
    pub to: String,
    pub kind: &'static str,
    pub required: bool,
    pub path: String,
    pub line: usize,
    pub specifier: String,
    pub names: Vec<String>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct ContractRef {
    pub module: String,
    /// `code` or `prompt`: how the dependency runs while the consumer is migrated.
    pub route: &'static str,
    pub names: Vec<String>,
    pub contract_digest: String,
    pub implementation_digest: String,
    /// For a `code` route: every file that runs when it is called, following required imports
    /// until a prompt. A host checks these before it runs the code.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub pins: Vec<PinnedFile>,
    /// For a `code` route: outside resources reached anywhere in `pins`.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub effects: Vec<&'static str>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct PlannedBatch {
    pub id: String,
    pub modules: Vec<String>,
    pub cycle: bool,
    /// Batches whose modules this batch imports. They must be active first.
    pub prerequisites: Vec<String>,
    /// Dependencies this batch calls but does not migrate.
    pub contract_refs: Vec<ContractRef>,
    pub files: usize,
    pub bytes: usize,
    /// Changes only when this batch's own files or the contracts it calls change.
    pub key: String,
    pub blocked: bool,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct PlanDiagnostic {
    pub code: &'static str,
    /// `error` blocks the module and every selected module that imports it; `warning` does not.
    pub severity: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub module: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub specifier: Option<String>,
    pub message: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub options: Vec<String>,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct BuildInput {
    pub path: String,
    pub sha256: String,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct MigrationPlan {
    pub schema_version: &'static str,
    pub plan_id: String,
    pub language: &'static str,
    pub limits: PlanLimits,
    pub selections: Vec<String>,
    pub modules: Vec<PlannedModule>,
    pub edges: Vec<PlannedEdge>,
    pub batches: Vec<PlannedBatch>,
    pub blocked: Vec<String>,
    pub build_inputs: Vec<BuildInput>,
    pub diagnostics: Vec<PlanDiagnostic>,
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn skipped(path: &str) -> bool {
    path.split('/').any(|seg| SKIPPED_DIRS.contains(&seg)) || is_test_owned_path(path)
}

struct ModuleData {
    files: Vec<PinnedFile>,
    exports: Vec<ExportEntry>,
    domain_errors: BTreeSet<String>,
    externals: BTreeSet<String>,
    owner_prompt: Option<String>,
    edges: Vec<PlannedEdge>,
    /// Errors found while scanning or resolving this module's own imports.
    errors: Vec<PlanDiagnostic>,
}

fn diag(
    code: &'static str,
    severity: &'static str,
    module: &str,
    message: String,
) -> PlanDiagnostic {
    PlanDiagnostic {
        code,
        severity,
        module: Some(module.to_string()),
        path: None,
        line: None,
        specifier: None,
        message,
        options: Vec::new(),
    }
}

/// Plans migration batches for the selected modules.
pub fn plan_prompt_batches(req: &PlanRequest<'_>) -> MigrationPlan {
    let file_set: BTreeSet<&str> = req.files.iter().map(String::as_str).collect();
    // Module of each source file: explicit mapping first, else the file itself.
    let mut module_of: BTreeMap<String, String> = BTreeMap::new();
    let mut module_files: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut diagnostics: Vec<PlanDiagnostic> = Vec::new();
    for (id, paths) in req.modules {
        for path in paths {
            if !file_set.contains(path.as_str()) {
                let mut d = diag(
                    "unknown-module-file",
                    "error",
                    id,
                    format!("Module {id} lists {path}, which is not in the repository."),
                );
                d.path = Some(path.clone());
                diagnostics.push(d);
                continue;
            }
            module_of.insert(path.clone(), id.clone());
            module_files
                .entry(id.clone())
                .or_default()
                .push(path.clone());
        }
    }
    for path in req.files {
        if is_source_path(path) && !skipped(path) && !module_of.contains_key(path) {
            module_of.insert(path.clone(), path.clone());
            module_files
                .entry(path.clone())
                .or_default()
                .push(path.clone());
        }
    }
    for files in module_files.values_mut() {
        files.sort();
    }

    // Resolve selections to modules.
    let mut selected_roots: BTreeSet<String> = BTreeSet::new();
    let mut selections: Vec<String> = req
        .selections
        .iter()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();
    selections.sort();
    selections.dedup();
    for sel in &selections {
        let target = sel.split('#').next().unwrap_or(sel);
        let module = if module_files.contains_key(target) {
            Some(target.to_string())
        } else {
            module_of.get(target).cloned()
        };
        match module {
            Some(m) => {
                selected_roots.insert(m);
            }
            None => diagnostics.push(PlanDiagnostic {
                code: "unknown-selection",
                severity: "error",
                module: None,
                path: None,
                line: None,
                specifier: None,
                message: format!(
                    "{sel} is not a JavaScript or TypeScript module in this repository."
                ),
                options: Vec::new(),
            }),
        }
    }

    // Read modules breadth-first from the selection, following imports.
    let mut data: BTreeMap<String, ModuleData> = BTreeMap::new();
    let mut queue: VecDeque<String> = selected_roots.iter().cloned().collect();
    let mut seen: BTreeSet<String> = selected_roots.clone();
    let mut truncated = false;
    while let Some(id) = queue.pop_front() {
        if data.len() >= req.limits.max_modules_read {
            truncated = true;
            break;
        }
        let md = read_module(&id, &module_files[&id], req, &file_set, &module_of);
        for edge in &md.edges {
            if !seen.contains(&edge.to) && module_files.contains_key(&edge.to) {
                seen.insert(edge.to.clone());
                queue.push_back(edge.to.clone());
            }
        }
        data.insert(id, md);
    }
    if truncated {
        diagnostics.push(PlanDiagnostic {
            code: "read-limit",
            severity: "error",
            module: None,
            path: None,
            line: None,
            specifier: None,
            message: format!(
                "The selection imports more than {} modules. Select fewer modules or raise max_modules_read.",
                req.limits.max_modules_read
            ),
            options: Vec::new(),
        });
    }

    let is_prompt =
        |id: &str, md: &ModuleData| md.owner_prompt.is_some() || req.active.contains(id);

    // Strongly connected components over required edges between read modules.
    let ids: Vec<String> = data.keys().cloned().collect();
    let index_of: BTreeMap<&str, usize> = ids
        .iter()
        .enumerate()
        .map(|(i, id)| (id.as_str(), i))
        .collect();
    let adj: Vec<Vec<usize>> = ids
        .iter()
        .map(|id| {
            let mut out: Vec<usize> = data[id]
                .edges
                .iter()
                .filter(|e| e.required)
                .filter_map(|e| index_of.get(e.to.as_str()).copied())
                .collect();
            out.sort_unstable();
            out.dedup();
            out
        })
        .collect();
    let comp = tarjan(&adj);
    let mut comp_members: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (i, c) in comp.iter().enumerate() {
        comp_members.entry(*c).or_default().push(ids[i].clone());
    }
    let comp_name = |c: usize| -> String { comp_members[&c][0].clone() };

    // A selection expands to its whole cycle, except members already in prompt space.
    let mut selected: BTreeSet<String> = BTreeSet::new();
    for root in &selected_roots {
        let Some(&i) = index_of.get(root.as_str()) else {
            continue;
        };
        for member in &comp_members[&comp[i]] {
            if is_prompt(member, &data[member]) {
                if member == root {
                    diagnostics.push(diag(
                        "already-prompt",
                        "warning",
                        member,
                        format!(
                            "{member} is already owned by a prompt, so it is not planned again."
                        ),
                    ));
                }
                continue;
            }
            selected.insert(member.clone());
        }
    }

    // Errors in selected modules block them. A plan cut short by the read limit blocks all.
    let mut blocked: BTreeSet<String> = if truncated {
        selected.clone()
    } else {
        BTreeSet::new()
    };
    for id in &selected {
        for e in &data[id].errors {
            diagnostics.push(e.clone());
            if e.severity == "error" {
                blocked.insert(id.clone());
            }
        }
    }
    // Warnings from modules that stay code are still worth showing.
    for (id, md) in &data {
        if !selected.contains(id) {
            diagnostics.extend(
                md.errors
                    .iter()
                    .filter(|e| e.severity == "warning")
                    .cloned(),
            );
        }
    }

    // Missing contracts: a selected module imports a name its code dependency does not export.
    for id in &selected {
        for edge in data[id].edges.iter().filter(|e| e.required) {
            let Some(dep) = data.get(&edge.to) else {
                continue;
            };
            if selected.contains(&edge.to) {
                continue;
            }
            let has_star = dep.exports.iter().any(|x| x.name.starts_with('*'));
            for name in &edge.names {
                if name == "*" || has_star || dep.exports.iter().any(|x| &x.name == name) {
                    continue;
                }
                let mut d = diag(
                    "missing-contract",
                    "error",
                    id,
                    format!(
                        "{id} imports {name} from {}, but {} has no export named {name}.",
                        edge.to, edge.to
                    ),
                );
                d.path = Some(edge.path.clone());
                d.line = Some(edge.line);
                d.specifier = Some(edge.specifier.clone());
                d.options = vec![format!(
                    "Add an explicit module mapping or export {name} from {}.",
                    edge.to
                )];
                diagnostics.push(d);
                blocked.insert(id.clone());
            }
            if dep.exports.is_empty() && edge.names.iter().any(|n| n == "*") {
                let mut d = diag(
                    "missing-contract",
                    "error",
                    id,
                    format!(
                        "{} exports nothing the planner can read, so {id} has no contract to call.",
                        edge.to
                    ),
                );
                d.path = Some(edge.path.clone());
                d.line = Some(edge.line);
                d.specifier = Some(edge.specifier.clone());
                diagnostics.push(d);
                blocked.insert(id.clone());
            }
        }
    }

    // Components of selected modules, in dependency order (Tarjan numbers sinks first).
    let mut sel_comps: BTreeSet<usize> = BTreeSet::new();
    for id in &selected {
        sel_comps.insert(comp[index_of[id.as_str()]]);
    }
    let mut ordered: Vec<usize> = sel_comps.iter().copied().collect();
    ordered.sort_by_key(|c| (*c, comp_name(*c)));

    let batch_id = |c: usize| format!("batch:{}", comp_name(c));
    let module_digests = |id: &str| -> (String, String) {
        let md = &data[id];
        (
            contract_digest(&md.exports),
            implementation_digest(&md.files),
        )
    };
    // The files and effects of a code dependency, following required imports until a prompt.
    let code_closure = |start: &str| -> (Vec<PinnedFile>, Vec<&'static str>) {
        let mut files: BTreeMap<String, PinnedFile> = BTreeMap::new();
        let mut effects: BTreeSet<&'static str> = BTreeSet::new();
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let md = &data[id];
            if id != start && is_prompt(id, md) {
                continue;
            }
            for f in &md.files {
                files.insert(f.path.clone(), f.clone());
            }
            effects.extend(md.externals.iter().filter_map(|p| js::effect_of(p)));
            for e in md.edges.iter().filter(|e| e.required) {
                if data.contains_key(&e.to) {
                    stack.push(e.to.as_str());
                }
            }
        }
        (files.into_values().collect(), effects.into_iter().collect())
    };

    // Size limits and blocking spread to consumers.
    for &c in &ordered {
        let members: Vec<&String> = comp_members[&c]
            .iter()
            .filter(|m| selected.contains(*m))
            .collect();
        let files: usize = members.iter().map(|m| data[*m].files.len()).sum();
        let bytes: usize = members
            .iter()
            .map(|m| data[*m].files.iter().map(|f| f.bytes).sum::<usize>())
            .sum();
        if files > req.limits.max_batch_files || bytes > req.limits.max_batch_bytes {
            let inner: BTreeSet<String> = members.iter().map(|m| m.to_string()).collect();
            let mut options: Vec<String> = members
                .iter()
                .flat_map(|m| data[*m].edges.iter())
                .filter(|e| e.required && inner.contains(&e.to))
                .map(|e| format!("{} -> {} ({}:{})", e.from, e.to, e.path, e.line))
                .collect();
            options.sort();
            options.dedup();
            let mut d = diag(
                "component-over-budget",
                "error",
                &comp_name(c),
                format!(
                    "{} has {files} files and {bytes} bytes; the batch limit is {} files and {} bytes. Add a contract boundary at one of the listed imports, or raise the limit.",
                    if members.len() > 1 { format!("The cycle of {} modules starting at {}", members.len(), comp_name(c)) } else { comp_name(c) },
                    req.limits.max_batch_files,
                    req.limits.max_batch_bytes
                ),
            );
            d.options = options;
            diagnostics.push(d);
            for m in members {
                blocked.insert(m.clone());
            }
        }
    }
    // Consumers of a blocked selected module wait for it.
    loop {
        let mut changed = false;
        for id in &selected {
            if blocked.contains(id) {
                continue;
            }
            let waits = data[id]
                .edges
                .iter()
                .filter(|e| e.required && selected.contains(&e.to) && blocked.contains(&e.to))
                .map(|e| e.to.clone())
                .next();
            if let Some(dep) = waits {
                diagnostics.push(diag(
                    "blocked-prerequisite",
                    "error",
                    id,
                    format!("{id} waits for {dep}, which is blocked."),
                ));
                blocked.insert(id.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut batches = Vec::new();
    for &c in &ordered {
        let members: Vec<String> = comp_members[&c]
            .iter()
            .filter(|m| selected.contains(*m))
            .cloned()
            .collect();
        let member_set: BTreeSet<&str> = members.iter().map(String::as_str).collect();
        let mut prerequisites: BTreeSet<String> = BTreeSet::new();
        let mut refs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for m in &members {
            for e in data[m].edges.iter().filter(|e| e.required) {
                if member_set.contains(e.to.as_str()) {
                    continue;
                }
                if selected.contains(&e.to) {
                    prerequisites.insert(batch_id(comp[index_of[e.to.as_str()]]));
                } else if data.contains_key(&e.to) {
                    refs.entry(e.to.clone())
                        .or_default()
                        .extend(e.names.iter().cloned());
                }
            }
        }
        let contract_refs: Vec<ContractRef> = refs
            .into_iter()
            .map(|(module, names)| {
                let (cd, id) = module_digests(&module);
                let prompt = is_prompt(&module, &data[&module]);
                let (pins, effects) = if prompt {
                    (Vec::new(), Vec::new())
                } else {
                    code_closure(&module)
                };
                ContractRef {
                    route: if prompt { "prompt" } else { "code" },
                    module,
                    names: names.into_iter().collect(),
                    contract_digest: cd,
                    implementation_digest: id,
                    pins,
                    effects,
                }
            })
            .collect();
        let files: usize = members.iter().map(|m| data[m].files.len()).sum();
        let bytes: usize = members
            .iter()
            .map(|m| data[m].files.iter().map(|f| f.bytes).sum::<usize>())
            .sum();
        let mut key_src = String::new();
        for m in &members {
            for f in &data[m].files {
                key_src.push_str(&format!("file {} {}\n", f.path, f.sha256));
            }
        }
        for r in &contract_refs {
            key_src.push_str(&format!(
                "calls {} {} {}\n",
                r.module, r.route, r.contract_digest
            ));
        }
        for p in &prerequisites {
            key_src.push_str(&format!("after {p}\n"));
        }
        batches.push(PlannedBatch {
            id: batch_id(c),
            cycle: members.len() > 1,
            blocked: members.iter().any(|m| blocked.contains(m)),
            modules: members,
            prerequisites: prerequisites.into_iter().collect(),
            contract_refs,
            files,
            bytes,
            key: sha256_hex(key_src.as_bytes()),
        });
    }

    // Records: the selected modules and the modules they call directly.
    let mut listed: BTreeSet<String> = selected.clone();
    for id in &selected {
        for e in &data[id].edges {
            if data.contains_key(&e.to) {
                listed.insert(e.to.clone());
            }
        }
    }
    let modules: Vec<PlannedModule> = listed
        .iter()
        .map(|id| {
            let md = &data[id];
            let c = comp[index_of[id.as_str()]];
            let role = if selected.contains(id) {
                "selected"
            } else if is_prompt(id, md) {
                "prompt"
            } else {
                "code"
            };
            PlannedModule {
                id: id.clone(),
                role,
                files: md.files.clone(),
                operations: md
                    .exports
                    .iter()
                    .filter(|x| matches!(x.kind, "function" | "class") || x.name == "default")
                    .map(|x| format!("{id}#{}", x.name))
                    .collect(),
                exports: md
                    .exports
                    .iter()
                    .map(|x| ContractExport {
                        name: x.name.clone(),
                        kind: x.kind,
                        signature: x.signature.clone(),
                        returns: x.returns.clone(),
                    })
                    .collect(),
                contract_digest: contract_digest(&md.exports),
                implementation_digest: implementation_digest(&md.files),
                owner_prompt: md.owner_prompt.clone(),
                scc: (comp_members[&c].len() > 1).then(|| format!("scc:{}", comp_name(c))),
                domain_errors: md.domain_errors.iter().cloned().collect(),
                effects: {
                    let mut e: Vec<&'static str> = md
                        .externals
                        .iter()
                        .filter_map(|p| js::effect_of(p))
                        .collect();
                    e.sort_unstable();
                    e.dedup();
                    e
                },
                externals: md.externals.iter().cloned().collect(),
            }
        })
        .collect();
    let mut edges: Vec<PlannedEdge> = selected
        .iter()
        .flat_map(|id| data[id].edges.iter().cloned())
        .collect();
    edges.sort_by(|a, b| (&a.from, &a.to, a.kind, a.line).cmp(&(&b.from, &b.to, b.kind, b.line)));

    // Build inputs: the nearest package.json and tsconfig.json of each selected file.
    let mut build_inputs: BTreeMap<String, String> = BTreeMap::new();
    for id in &selected {
        for f in &data[id].files {
            for name in ["package.json", "tsconfig.json"] {
                let mut dir: Vec<&str> = f.path.split('/').collect();
                dir.pop();
                loop {
                    let candidate = if dir.is_empty() {
                        name.to_string()
                    } else {
                        format!("{}/{name}", dir.join("/"))
                    };
                    if file_set.contains(candidate.as_str()) {
                        if let Some(text) = (req.read)(&candidate) {
                            build_inputs.insert(candidate, sha256_hex(text.as_bytes()));
                        }
                        break;
                    }
                    if dir.pop().is_none() {
                        break;
                    }
                }
            }
        }
    }

    diagnostics.sort_by(|a, b| {
        (&a.module, a.code, &a.path, a.line, &a.specifier, &a.message).cmp(&(
            &b.module,
            b.code,
            &b.path,
            b.line,
            &b.specifier,
            &b.message,
        ))
    });
    diagnostics.dedup();

    let mut plan = MigrationPlan {
        schema_version: MIGRATION_PLAN_SCHEMA,
        plan_id: String::new(),
        language: "javascript",
        limits: req.limits,
        selections,
        modules,
        edges,
        batches,
        blocked: blocked.into_iter().collect(),
        build_inputs: build_inputs
            .into_iter()
            .map(|(path, sha256)| BuildInput { path, sha256 })
            .collect(),
        diagnostics,
    };
    plan.plan_id = format!(
        "plan:{}",
        sha256_hex(serde_json::to_string(&plan).unwrap_or_default().as_bytes())
    );
    plan
}

fn contract_digest(exports: &[ExportEntry]) -> String {
    let mut src = String::new();
    for x in exports {
        src.push_str(&format!(
            "{}\t{}\t{}\t{}\n",
            x.name,
            x.kind,
            x.signature.as_deref().unwrap_or(""),
            x.returns.as_deref().unwrap_or("")
        ));
    }
    sha256_hex(src.as_bytes())
}

fn implementation_digest(files: &[PinnedFile]) -> String {
    let mut src = String::new();
    for f in files {
        src.push_str(&format!("{}\t{}\n", f.path, f.sha256));
    }
    sha256_hex(src.as_bytes())
}

fn read_module(
    id: &str,
    paths: &[String],
    req: &PlanRequest<'_>,
    file_set: &BTreeSet<&str>,
    module_of: &BTreeMap<String, String>,
) -> ModuleData {
    let mut md = ModuleData {
        files: Vec::new(),
        exports: Vec::new(),
        domain_errors: BTreeSet::new(),
        externals: BTreeSet::new(),
        owner_prompt: None,
        edges: Vec::new(),
        errors: Vec::new(),
    };
    for path in paths {
        let Some(text) = (req.read)(path) else {
            let mut d = diag(
                "unreadable-file",
                "error",
                id,
                format!("{path} could not be read as UTF-8 text."),
            );
            d.path = Some(path.clone());
            md.errors.push(d);
            continue;
        };
        md.files.push(PinnedFile {
            path: path.clone(),
            sha256: sha256_hex(text.as_bytes()),
            bytes: text.len(),
        });
        let head_end = text
            .char_indices()
            .nth(HEAD_LIMIT)
            .map(|(i, _)| i)
            .unwrap_or(text.len());
        if md.owner_prompt.is_none() {
            md.owner_prompt = header_entries(&text[..head_end])
                .into_iter()
                .next()
                .map(|h| h.prompt().to_string());
        }
        let facts = scan_module(&text);
        md.domain_errors.extend(facts.domain_errors);
        for x in facts.exports {
            if !md.exports.iter().any(|e| e.name == x.name) {
                md.exports.push(x);
            }
        }
        for issue in facts.issues {
            let mut d = diag(
                issue.code,
                "error",
                id,
                format!("{path}:{} loads a module whose name is not a string literal: {}. Add an explicit mapping or a static import.", issue.line, issue.text),
            );
            d.path = Some(path.clone());
            d.line = Some(issue.line);
            md.errors.push(d);
        }
        for import in facts.imports {
            let spec = import.specifier.clone();
            let mapped = req.import_map.get(&spec).cloned();
            let target_file = if let Some(m) = mapped {
                if file_set.contains(m.as_str()) {
                    Ok(Some(m))
                } else {
                    Err(vec![m])
                }
            } else if spec.starts_with('.') || spec.starts_with('/') {
                match join_relative(path, &spec) {
                    None => Err(Vec::new()),
                    Some(base) => {
                        let hits: Vec<String> = resolution_candidates(&base)
                            .into_iter()
                            .filter(|c| file_set.contains(c.as_str()))
                            .collect();
                        if hits.is_empty() {
                            Err(Vec::new())
                        } else if hits[0] == base || hits.len() == 1 {
                            Ok(Some(hits[0].clone()))
                        } else {
                            let mut hits = hits;
                            hits.sort();
                            Err(hits)
                        }
                    }
                }
            } else if spec.starts_with('#') {
                Err(Vec::new())
            } else {
                md.externals.insert(package_name(&spec));
                Ok(None)
            };
            match target_file {
                Ok(None) => {}
                Ok(Some(file)) => {
                    let Some(to) = module_of.get(&file).cloned() else {
                        // A test, fixture or non-source file: keep it visible.
                        let mut d = diag("unsupported-target", if import.kind.required() { "error" } else { "warning" }, id, format!("{path}:{} imports {file}, which is not a source module the planner can migrate or call.", import.line));
                        d.path = Some(path.clone());
                        d.line = Some(import.line);
                        d.specifier = Some(spec.clone());
                        md.errors.push(d);
                        continue;
                    };
                    if to == id {
                        continue;
                    }
                    md.edges.push(PlannedEdge {
                        from: id.to_string(),
                        to,
                        kind: import.kind.as_str(),
                        required: import.kind.required(),
                        path: path.clone(),
                        line: import.line,
                        specifier: spec.clone(),
                        names: import.names.clone(),
                    });
                }
                Err(candidates) => {
                    let (code, message) = if candidates.len() > 1 {
                        ("ambiguous-import", format!("{path}:{} imports {spec}, which matches {}. Add an explicit mapping.", import.line, candidates.join(" and ")))
                    } else if candidates.len() == 1 {
                        (
                            "unresolved-import",
                            format!(
                                "{path}:{} maps {spec} to {}, which is not in the repository.",
                                import.line, candidates[0]
                            ),
                        )
                    } else {
                        ("unresolved-import", format!("{path}:{} imports {spec}, which matches no file. Add an explicit mapping.", import.line))
                    };
                    let mut d = diag(
                        code,
                        if import.kind.required() {
                            "error"
                        } else {
                            "warning"
                        },
                        id,
                        message,
                    );
                    d.path = Some(path.clone());
                    d.line = Some(import.line);
                    d.specifier = Some(spec.clone());
                    d.options = candidates;
                    md.errors.push(d);
                }
            }
        }
    }
    md.exports.sort();
    md.edges
        .sort_by(|a, b| (&a.to, a.kind, a.line).cmp(&(&b.to, b.kind, b.line)));
    md
}

fn package_name(spec: &str) -> String {
    let mut parts = spec.split('/');
    let first = parts.next().unwrap_or(spec);
    if first.starts_with('@') {
        match parts.next() {
            Some(second) => format!("{first}/{second}"),
            None => first.to_string(),
        }
    } else {
        first.trim_start_matches("node:").to_string()
    }
}

/// Tarjan's algorithm, iterative. Returns the component number of each node; components are
/// numbered in reverse topological order, so a dependency's number is never larger than its
/// consumer's.
fn tarjan(adj: &[Vec<usize>]) -> Vec<usize> {
    let n = adj.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0; n];
    let mut on_stack = vec![false; n];
    let mut comp = vec![usize::MAX; n];
    let mut stack = Vec::new();
    let mut next_index = 0;
    let mut next_comp = 0;
    for start in 0..n {
        if index[start] != usize::MAX {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(start, 0)];
        index[start] = next_index;
        low[start] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start] = true;
        while let Some(top) = work.last_mut() {
            let v = top.0;
            if top.1 < adj[v].len() {
                let w = adj[v][top.1];
                top.1 += 1;
                if index[w] == usize::MAX {
                    index[w] = next_index;
                    low[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    work.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(parent, _)) = work.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp[w] = next_comp;
                        if w == v {
                            break;
                        }
                    }
                    next_comp += 1;
                }
            }
        }
    }
    comp
}

/// Serializes a plan as 2-space JSON with a trailing newline.
pub fn format_migration_plan(plan: &MigrationPlan) -> String {
    let mut out = serde_json::to_string_pretty(plan).unwrap_or_default();
    out.push('\n');
    out
}

#[cfg(test)]
mod tests {
    use super::tarjan;

    #[test]
    fn tarjan_orders_dependencies_first() {
        // 0 -> 1 <-> 2 -> 3
        let comp = tarjan(&[vec![1], vec![2], vec![1, 3], vec![]]);
        assert_eq!(comp[1], comp[2]);
        assert!(comp[3] < comp[1]);
        assert!(comp[1] < comp[0]);
    }
}

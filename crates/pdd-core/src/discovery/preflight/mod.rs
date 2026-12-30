// Prompt: prompts/cli/test-selection.prompt.md

pub mod calls;
pub mod ports;
pub mod schema;
pub mod test_check;
pub(crate) use test_check::exact_check;

pub use crate::discovery::operations::extract_prose_operations;
pub use calls::{parse_plain_markdown_calls, parse_plain_markdown_operations, PlainMarkdownCall};
pub use schema::{
    interface_kind_problems, interface_schema_problems, limit_problems, schema_rules,
    valid_local_implementation, SchemaProblem,
};
pub use test_check::{
    criterion_plan_valid, detect_story_criterion_mismatch, document_refusal, first_difference,
    has_authored_coverage, preflight_test_doc, StoryCoverage, TestPreflightOutcome,
};

use crate::discovery::contract_cap::ContractCapCache;
use crate::discovery::markdown_refs::{
    is_navigation_screen, parse_prompt_frontmatter, PromptFrontmatter,
};
use crate::discovery::{prompt_markdown_targets, read_prompt, PreflightProblem, PromptRead};
use crate::scenario::extract_story_criteria;
use crate::workspace::WorkspacePolicy;
use calls::{parse_plain_markdown_ports, BUILTIN_STDLIB_PORTS, DEFAULT_STATE_PORTS};
use pdd_infra::path::{posix_basename, posix_dirname};
use schema::{show_str, show_value};
use serde_json::{Map, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;

#[derive(Default)]
pub struct PreflightCache {
    prompts: HashMap<String, Result<Arc<PromptRead>, PreflightProblem>>,
    contract_cap: ContractCapCache,
    prompt_targets: HashMap<String, Vec<String>>,
    prompt_schema_issues: HashMap<String, Vec<PreflightProblem>>,
    prompt_schema_dfs_no_sim:
        HashMap<(String, bool, bool), Result<Vec<PreflightProblem>, PreflightProblem>>,
    prompt_plain_calls: HashMap<String, Vec<PlainMarkdownCall>>,
    prompt_plain_ports: HashMap<String, HashSet<String>>,
    prompt_frontmatter: HashMap<String, PromptFrontmatter>,
    prompt_ops: HashMap<String, BTreeSet<String>>,
    story_criteria: HashMap<String, Vec<String>>,
    sorted_prompts: Option<Vec<String>>,
    stem_to_prompt: Option<HashMap<String, String>>,
    norm_stem_to_prompt: Option<HashMap<String, String>>,
    norm_path_to_prompt: Option<HashMap<String, String>>,
}

impl PreflightCache {
    fn referenced_contract_problem(
        &mut self,
        root: &Path,
        visible_set: &HashSet<String>,
        workspace: &WorkspacePolicy,
        prompt: &PromptRead,
    ) -> Option<PreflightProblem> {
        self.contract_cap
            .problem(root, visible_set, workspace, prompt.path(), prompt.text())
    }

    pub fn contains_prompt(&self, path: &str) -> bool {
        self.prompts.contains_key(path)
    }

    pub fn get_prompt_ok(&self, path: &str) -> Option<Arc<PromptRead>> {
        self.prompts
            .get(path)
            .and_then(|r| r.as_ref().ok())
            .cloned()
    }

    pub fn insert_prompt(&mut self, path: String, prompt: PromptRead) {
        self.prompts.insert(path, Ok(Arc::new(prompt)));
    }

    pub fn insert_failure(&mut self, path: String, problem: PreflightProblem) {
        self.prompts.insert(path, Err(problem));
    }

    fn ensure_prompt_index(&mut self, visible_set: &HashSet<String>) {
        if self.sorted_prompts.is_some() {
            return;
        }
        let mut prompts: Vec<String> = visible_set
            .iter()
            .filter(|p| p.ends_with(".prompt.md"))
            .cloned()
            .collect();
        prompts.sort();
        let mut by_stem: HashMap<String, String> = HashMap::with_capacity(prompts.len());
        let mut by_norm_stem: HashMap<String, String> = HashMap::with_capacity(prompts.len());
        let mut by_norm_path: HashMap<String, String> = HashMap::with_capacity(prompts.len() * 2);
        for p in &prompts {
            let base = posix_basename(p);
            let stem = base.strip_suffix(".prompt.md").unwrap_or(base).to_string();
            let norm_stem = normalize_module_key(&stem);
            by_stem.entry(stem).or_insert_with(|| p.clone());
            by_norm_stem.entry(norm_stem).or_insert_with(|| p.clone());
            let no_ext = p.strip_suffix(".prompt.md").unwrap_or(p);
            by_norm_path
                .entry(normalize_module_key(no_ext))
                .or_insert_with(|| p.clone());
            if let Some(after_prompts) = no_ext.strip_prefix("prompts/") {
                by_norm_path
                    .entry(normalize_module_key(after_prompts))
                    .or_insert_with(|| p.clone());
            }
        }
        self.sorted_prompts = Some(prompts);
        self.stem_to_prompt = Some(by_stem);
        self.norm_stem_to_prompt = Some(by_norm_stem);
        self.norm_path_to_prompt = Some(by_norm_path);
    }

    fn stem_prompt(&mut self, visible_set: &HashSet<String>, stem: &str) -> Option<String> {
        self.ensure_prompt_index(visible_set);
        if let Some(found) = self
            .stem_to_prompt
            .as_ref()
            .and_then(|map| map.get(stem))
            .cloned()
        {
            return Some(found);
        }
        let norm = normalize_module_key(stem);
        self.norm_stem_to_prompt
            .as_ref()
            .and_then(|map| map.get(&norm))
            .cloned()
    }

    fn normalized_path_prompt(
        &mut self,
        visible_set: &HashSet<String>,
        module_path: &str,
    ) -> Option<String> {
        self.ensure_prompt_index(visible_set);
        let no_ext = module_path
            .strip_suffix(".prompt.md")
            .unwrap_or(module_path);
        let norm = normalize_module_key(no_ext);
        self.norm_path_to_prompt
            .as_ref()
            .and_then(|map| map.get(&norm))
            .cloned()
    }

    pub fn load_prompt(
        &mut self,
        root: &Path,
        visible_set: &HashSet<String>,
        path: &str,
        workspace: &WorkspacePolicy,
    ) -> Result<Arc<PromptRead>, PreflightProblem> {
        if !self.prompts.contains_key(path) {
            let entry = if !path.ends_with(".prompt.md") || !visible_set.contains(path) {
                if let Err(ws_err) = workspace.require_path(path, "Prompt", &[], "prompt") {
                    Err(PreflightProblem::new(
                        path,
                        ws_err.code(),
                        "source",
                        ws_err.message(),
                    ))
                } else {
                    Ok(Arc::new(PromptRead::entry_missing(path)))
                }
            } else {
                read_prompt(root, visible_set, path, workspace).map(Arc::new)
            };
            self.prompts.insert(path.to_string(), entry);
        }
        self.prompts.get(path).expect("inserted").clone()
    }

    pub(crate) fn targets_for_prompt(
        &mut self,
        path: &str,
        text: &str,
        visible_set: &HashSet<String>,
    ) -> Vec<String> {
        if let Some(cached) = self.prompt_targets.get(path) {
            return cached.clone();
        }
        let targets = prompt_markdown_targets(text, path, visible_set);
        self.prompt_targets
            .insert(path.to_string(), targets.clone());
        targets
    }

    fn frontmatter(&mut self, prompt: &PromptRead) -> &PromptFrontmatter {
        self.prompt_frontmatter
            .entry(prompt.path().to_owned())
            .or_insert_with(|| parse_prompt_frontmatter(prompt.text()))
    }

    fn plain_calls_for_prompt(&mut self, path: &str, text: &str) -> Vec<PlainMarkdownCall> {
        if let Some(cached) = self.prompt_plain_calls.get(path) {
            return cached.clone();
        }
        let parsed = parse_plain_markdown_calls(text);
        self.prompt_plain_calls
            .insert(path.to_string(), parsed.clone());
        parsed
    }

    fn plain_ports_for_prompt(&mut self, path: &str, text: &str) -> HashSet<String> {
        if let Some(cached) = self.prompt_plain_ports.get(path) {
            return cached.clone();
        }
        let parsed = parse_plain_markdown_ports(text);
        self.prompt_plain_ports
            .insert(path.to_string(), parsed.clone());
        parsed
    }

    fn ops_for_prompt(
        &mut self,
        root: &Path,
        visible_set: &HashSet<String>,
        workspace: &WorkspacePolicy,
        target_path: &str,
    ) -> Option<BTreeSet<String>> {
        if let Some(cached) = self.prompt_ops.get(target_path) {
            return Some(cached.clone());
        }
        let Ok(target_prompt) = self.load_prompt(root, visible_set, target_path, workspace) else {
            return None;
        };
        if target_prompt.error() == Some("entry-missing") {
            return None;
        }
        let ops = parse_plain_markdown_operations(&target_prompt);
        self.prompt_ops.insert(target_path.to_string(), ops.clone());
        Some(ops)
    }

    fn schema_issues_for_prompt(
        &mut self,
        path: &str,
        iface: &Map<String, Value>,
        raw_interface_json: Option<&str>,
    ) -> Vec<PreflightProblem> {
        if let Some(cached) = self.prompt_schema_issues.get(path) {
            return cached.clone();
        }
        let computed: Vec<PreflightProblem> = interface_schema_problems(iface, raw_interface_json)
            .into_iter()
            .map(|p| {
                let mut prob = PreflightProblem::new(
                    path,
                    p.code,
                    p.pointer.clone(),
                    format!("{path} {} {}", p.pointer, p.rule),
                );
                if let Some(h) = p.hint {
                    prob = prob.with_hint(h);
                }
                prob
            })
            .collect();
        self.prompt_schema_issues
            .insert(path.to_string(), computed.clone());
        computed
    }

    fn get_schema_dfs_no_sim(
        &self,
        key: &(String, bool, bool),
    ) -> Option<Result<Vec<PreflightProblem>, PreflightProblem>> {
        self.prompt_schema_dfs_no_sim.get(key).cloned()
    }

    fn insert_schema_dfs_no_sim(
        &mut self,
        key: (String, bool, bool),
        val: Result<Vec<PreflightProblem>, PreflightProblem>,
    ) {
        self.prompt_schema_dfs_no_sim.insert(key, val);
    }

    pub(crate) fn story_criteria_for(
        &mut self,
        story_path: &str,
        story_source: &str,
    ) -> Vec<String> {
        if let Some(cached) = self.story_criteria.get(story_path) {
            return cached.clone();
        }
        let extracted = extract_story_criteria(Some(story_source));
        self.story_criteria
            .insert(story_path.to_string(), extracted.clone());
        extracted
    }
}

pub fn prompt_refusal(prompt: &PromptRead, section: &str) -> Option<PreflightProblem> {
    if let Some(err) = prompt.error() {
        let path = prompt.path();
        match err {
            "entry-missing" | "source-missing" => {
                return Some(
                    PreflightProblem::new(
                        path,
                        "entry-missing",
                        section,
                        format!("{path} is not a Git-visible *.prompt.md file."),
                    )
                    .with_hint(format!(
                        "Create \"{path}\" or update `entry_path` to an existing Git-visible *.prompt.md file."
                    )),
                );
            }
            "interface-missing" => {
                return Some(PreflightProblem::new(
                    path,
                    "interface-missing",
                    section,
                    format!("{path} has no Runtime interface block, and the PDD interpreter does not advertise lazy-interfaces."),
                ));
            }
            "pdd-two-interfaces" | "interface-duplicate" => {
                return Some(PreflightProblem::new(
                    path,
                    "pdd-two-interfaces",
                    section,
                    format!("{path} has more than one Runtime interface declaration. Keep one."),
                ));
            }
            "invalid-json" | "interface-invalid-json" | "interface-invalid" => {
                return Some(PreflightProblem::new(
                    path,
                    "invalid-json",
                    section,
                    format!("The Runtime interface of {path} is not valid JSON."),
                ));
            }
            _ => {}
        }
    }
    let path = prompt.path();
    if prompt.is_frontmatter() {
        if let Some(fm_err) = prompt.frontmatter_error() {
            let msg = if fm_err == "native-reason-missing" {
                format!("{path} /reason must state in plain words why the effect cannot be faked.")
            } else {
                format!("{path} frontmatter must declare only kind: native-only, reason, optional owns, or kind: screen with optional terminal: true|false. Card preferences use prompt_svg: true|false.")
            };
            return Some(PreflightProblem::new(path, fm_err, section, msg));
        }
        if let Some(iface) = prompt.interface_obj() {
            let kp = interface_kind_problems(iface);
            if let Some(first) = kp.first() {
                return Some(PreflightProblem::new(
                    path,
                    &first.code,
                    section,
                    format!("{path} {}", first.rule),
                ));
            }
        }
        return None;
    }
    let iface = prompt.interface_obj()?;
    let kp = interface_kind_problems(iface);
    if let Some(first) = kp.first() {
        return Some(PreflightProblem::new(
            path,
            &first.code,
            section,
            format!("{path} {}", first.rule),
        ));
    }
    let status_val = iface.get("status");
    let status_str = status_val.and_then(Value::as_str);
    if !matches!(status_str, Some("approved" | "draft")) {
        let shown = status_val
            .map(show_value)
            .unwrap_or_else(|| "undefined".to_string());
        return Some(PreflightProblem::new(
            path,
            "interface-unapproved",
            section,
            format!("{path} has status {shown}. Use \"draft\" or \"approved\"."),
        ));
    }
    let expected_sha = iface.get("prose_sha256").and_then(Value::as_str);
    let actual_sha = prompt.prose_sha256();
    if expected_sha != actual_sha {
        if status_str == Some("draft") {
            return Some(
                PreflightProblem::new(
                    path,
                    "interface-stale",
                    section,
                    format!("{path} has a prose_sha256 that is not current."),
                )
                .with_hint(format!(
                    "pdd: {path} is a draft whose prose_sha256 is not current."
                )),
            );
        }
        return Some(
            PreflightProblem::new(
                path,
                "interface-stale",
                section,
                format!("{path} changed after its interface was approved."),
            )
            .with_hint("pdd: the text changed after approval: update the prompt and ask the person to approve it again."),
        );
    }
    None
}

fn frontmatter_problem(
    prompt: &PromptRead,
    frontmatter: &PromptFrontmatter,
) -> Option<PreflightProblem> {
    let code = frontmatter.error?;
    let path = prompt.path();
    let message = if code == "native-reason-missing" {
        format!("{path} must state in `reason` why the native effect cannot be faked.")
    } else {
        format!("{path} frontmatter must use `kind: native-only` and `reason` (with optional `owns`), `kind: screen` with optional `terminal: true|false`, or `prompt_svg: true|false`.")
    };
    Some(PreflightProblem::new(path, code, "frontmatter", message))
}

pub fn standalone_prompt_problems(
    root: &Path,
    visible_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    path: &str,
    cache: &mut PreflightCache,
) -> Vec<PreflightProblem> {
    let prompt = match cache.load_prompt(root, visible_set, path, workspace) {
        Ok(prompt) => prompt,
        Err(problem) => return vec![problem],
    };
    let frontmatter = cache.frontmatter(&prompt);
    if let Some(problem) = frontmatter_problem(&prompt, frontmatter) {
        return vec![problem];
    }
    if prompt.native_only() {
        return Vec::new();
    }
    let mut findings = calls_problems(root, visible_set, &prompt, cache, workspace, None, true);
    findings.extend(cache.referenced_contract_problem(root, visible_set, workspace, &prompt));
    findings
}

fn invalid_call_syntax(path: &str, call: &PlainMarkdownCall) -> PreflightProblem {
    PreflightProblem::new(
        path,
        "invalid-calls-syntax",
        "## Interface (Calls)",
        format!("{path} ## Interface (Calls): {}", call.reason),
    )
    .with_hint(
        "Write each Calls entry strictly as <module>.<op> with no trailing parenthetical prose.",
    )
}

fn normalize_module_key(raw: &str) -> String {
    raw.replace('-', "_")
}

fn resolve_plain_markdown_call_target(
    module_name: &str,
    caller_path: &str,
    caller_text: &str,
    visible_set: &HashSet<String>,
    cache: &mut PreflightCache,
) -> Option<String> {
    let cleaned = module_name.trim().replace('\\', "/");
    if cleaned.is_empty() || cleaned.starts_with('/') || cleaned.split('/').any(|p| p == "..") {
        return None;
    }
    let caller_dir = posix_dirname(caller_path);
    let mut variants = vec![cleaned.clone()];
    let dashed = cleaned.replace('_', "-");
    if dashed != cleaned {
        variants.push(dashed);
    }
    let underscored = cleaned.replace('-', "_");
    if underscored != cleaned && !variants.contains(&underscored) {
        variants.push(underscored);
    }
    for variant in &variants {
        let mut candidates = vec![variant.clone()];
        if !variant.ends_with(".prompt.md") {
            candidates.push(format!("{variant}.prompt.md"));
        }
        if !caller_dir.is_empty() && caller_dir != "." {
            candidates.push(format!("{caller_dir}/{variant}"));
            if !variant.ends_with(".prompt.md") {
                candidates.push(format!("{caller_dir}/{variant}.prompt.md"));
            }
        }
        candidates.push(format!("prompts/{variant}"));
        if !variant.ends_with(".prompt.md") {
            candidates.push(format!("prompts/{variant}.prompt.md"));
        }
        for cand in candidates {
            if visible_set.contains(&cand) {
                return Some(cand);
            }
        }
    }
    let cleaned_no_ext = cleaned.strip_suffix(".prompt.md").unwrap_or(&cleaned);
    let cleaned_norm = normalize_module_key(cleaned_no_ext);
    let linked = cache.targets_for_prompt(caller_path, caller_text, visible_set);
    for target in &linked {
        let no_ext = target.strip_suffix(".prompt.md").unwrap_or(target);
        let no_prompts = no_ext.strip_prefix("prompts/").unwrap_or(no_ext);
        let base = posix_basename(target);
        let stem = base.strip_suffix(".prompt.md").unwrap_or(base);
        if target == &cleaned
            || stem == cleaned_no_ext
            || normalize_module_key(no_ext) == cleaned_norm
            || normalize_module_key(no_prompts) == cleaned_norm
            || (!cleaned_no_ext.contains('/') && normalize_module_key(stem) == cleaned_norm)
        {
            return Some(target.clone());
        }
    }
    if cleaned_no_ext.contains('/') {
        if let Some(found) = cache.normalized_path_prompt(visible_set, cleaned_no_ext) {
            return Some(found);
        }
    }
    let cleaned_base = posix_basename(&cleaned);
    let target_stem = cleaned_base
        .strip_suffix(".prompt.md")
        .unwrap_or(cleaned_base);
    cache.stem_prompt(visible_set, target_stem)
}

pub fn plain_markdown_calls_problems(
    root: &Path,
    visible_set: &HashSet<String>,
    prompt: &PromptRead,
    cache: &mut PreflightCache,
    workspace: &WorkspacePolicy,
    sim_ports: Option<&HashSet<String>>,
) -> Vec<PreflightProblem> {
    if prompt.native_only() || prompt.is_frontmatter() {
        return Vec::new();
    }
    calls_problems(
        root,
        visible_set,
        prompt,
        cache,
        workspace,
        sim_ports,
        false,
    )
}

fn calls_problems(
    root: &Path,
    visible_set: &HashSet<String>,
    prompt: &PromptRead,
    cache: &mut PreflightCache,
    workspace: &WorkspacePolicy,
    sim_ports: Option<&HashSet<String>>,
    standalone: bool,
) -> Vec<PreflightProblem> {
    let prompt_path = prompt.path();
    let prompt_text = prompt.text();
    let calls = cache.plain_calls_for_prompt(prompt_path, prompt_text);
    if calls.is_empty() {
        return Vec::new();
    }
    let mut declared_resources = HashSet::new();
    if let Some(resources) = prompt
        .interface_obj()
        .and_then(|o| o.get("resources"))
        .and_then(Value::as_array)
    {
        for res in resources {
            if let Some(name) = res
                .get("name")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                declared_resources.insert(name.to_string());
                if let Some(ops) = res.get("operations").and_then(Value::as_array) {
                    for op in ops {
                        if let Some(op_name) = op
                            .get("name")
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                        {
                            declared_resources.insert(format!("{name}.{op_name}"));
                        }
                    }
                }
            }
        }
    }
    let prose_ports = cache.plain_ports_for_prompt(prompt_path, prompt_text);
    let mut problems = Vec::new();

    for entry in calls {
        if !entry.valid {
            problems.push(invalid_call_syntax(prompt_path, &entry));
            continue;
        }
        if entry.module.is_empty() || (standalone && !entry.explicit_peer) {
            continue;
        }
        let full = entry.full.as_str();
        let mod_name = entry.module.as_str();
        let op = entry.operation.as_str();
        if BUILTIN_STDLIB_PORTS.contains(&full)
            || full.starts_with("compute.")
            || DEFAULT_STATE_PORTS.contains(&full)
            || (!entry.explicit_peer
                && (declared_resources.contains(full)
                    || declared_resources.contains(mod_name)
                    || prose_ports.contains(full)
                    || prose_ports.contains(mod_name)
                    || sim_ports.is_some_and(|sp| sp.contains(full) || sp.contains(mod_name))))
        {
            continue;
        }
        let Some(target_path) = resolve_plain_markdown_call_target(
            mod_name,
            prompt_path,
            prompt_text,
            visible_set,
            cache,
        ) else {
            problems.push(
                PreflightProblem::new(
                    prompt_path,
                    "unknown-target",
                    "## Interface (Calls)",
                    format!(
                        "{prompt_path} ## Interface (Calls): Unknown target {} — no prompt file matches module {}.",
                        show_str(full),
                        show_str(mod_name)
                    ),
                )
                .with_hint(format!(
                    "Link or add a matching <module>.prompt.md file, or fix the Calls target {}.",
                    show_str(full)
                )),
            );
            continue;
        };
        let Some(ops) = cache.ops_for_prompt(root, visible_set, workspace, &target_path) else {
            continue;
        };
        if ops.contains(op) {
            continue;
        }
        let (detail, hint) = if ops.is_empty() {
            (
                format!("could not read operations from {target_path}"),
                format!(
                    "Declare {} in {target_path}, or call a peer that declares it.",
                    show_str(op)
                ),
            )
        } else {
            let list: Vec<&str> = ops.iter().map(String::as_str).collect();
            let joined = list.join(", ");
            (
                format!("{target_path} declares {joined}"),
                format!(
                    "Call one of the operations declared in {target_path} ({joined}), or add {} to {target_path}.",
                    show_str(op)
                ),
            )
        };
        problems.push(
            PreflightProblem::new(
                prompt_path,
                "unknown-target-operation",
                "## Interface (Calls)",
                format!(
                    "{prompt_path} ## Interface (Calls): Unknown target operation {} — {detail}.",
                    show_str(full)
                ),
            )
            .with_hint(hint),
        );
    }
    problems
}

pub fn prompt_schema_refusals(
    root: &Path,
    visible_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    start_path: &str,
    cache: &mut PreflightCache,
    allow_missing_interfaces: bool,
    sim_ports: Option<&HashSet<String>>,
) -> Result<Vec<PreflightProblem>, PreflightProblem> {
    prompt_tree_problems(
        root,
        visible_set,
        workspace,
        start_path,
        cache,
        allow_missing_interfaces,
        sim_ports,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn prompt_tree_problems(
    root: &Path,
    visible_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    start_path: &str,
    cache: &mut PreflightCache,
    allow_missing_interfaces: bool,
    sim_ports: Option<&HashSet<String>>,
    local_lint: bool,
) -> Result<Vec<PreflightProblem>, PreflightProblem> {
    if sim_ports.is_none() {
        let key = (start_path.to_string(), allow_missing_interfaces, local_lint);
        if let Some(cached) = cache.get_schema_dfs_no_sim(&key) {
            return cached;
        }
        let mut seen: HashSet<String> = HashSet::new();
        let res = prompt_schema_refusals_visit(
            root,
            visible_set,
            workspace,
            start_path,
            false,
            cache,
            &mut seen,
            allow_missing_interfaces,
            None,
            local_lint,
        );
        cache.insert_schema_dfs_no_sim(key, res.clone());
        return res;
    }
    let mut seen: HashSet<String> = HashSet::new();
    prompt_schema_refusals_visit(
        root,
        visible_set,
        workspace,
        start_path,
        false,
        cache,
        &mut seen,
        allow_missing_interfaces,
        sim_ports,
        local_lint,
    )
}

#[allow(clippy::too_many_arguments)]
fn prompt_schema_refusals_visit(
    root: &Path,
    visible_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    path: &str,
    context_only: bool,
    cache: &mut PreflightCache,
    seen: &mut HashSet<String>,
    allow_missing_interfaces: bool,
    sim_ports: Option<&HashSet<String>>,
    local_lint: bool,
) -> Result<Vec<PreflightProblem>, PreflightProblem> {
    let identity = if context_only {
        format!("context:{path}")
    } else {
        path.to_string()
    };
    if !seen.insert(identity) {
        return Ok(Vec::new());
    }
    let current = cache.load_prompt(root, visible_set, path, workspace)?;
    let native_only = if local_lint {
        let frontmatter = cache.frontmatter(&current);
        if let Some(problem) = frontmatter_problem(&current, frontmatter) {
            return Ok(vec![problem]);
        }
        current.native_only()
    } else {
        current.native_only() || current.is_frontmatter()
    };
    if let Some(err) = current
        .error()
        .filter(|err| !local_lint || *err == "entry-missing")
    {
        let ignore_missing =
            err == "interface-missing" && (context_only || allow_missing_interfaces);
        if !ignore_missing && err != "interface-stale" {
            if let Some(mut prob) = prompt_refusal(&current, "interface") {
                prob = prob.with_path(current.path());
                return Ok(vec![prob]);
            }
        }
    }
    let mut calls_issues = Vec::new();
    if !native_only {
        calls_issues.extend(plain_markdown_calls_problems(
            root,
            visible_set,
            &current,
            cache,
            workspace,
            sim_ports,
        ));
        calls_issues.extend(cache.referenced_contract_problem(
            root,
            visible_set,
            workspace,
            &current,
        ));
    }
    let md_targets = cache.targets_for_prompt(current.path(), current.text(), visible_set);
    let mut contexts = Vec::new();
    for target in md_targets {
        if target.ends_with(".prompt.md")
            && cache
                .load_prompt(root, visible_set, &target, workspace)
                .is_ok_and(|prompt| is_navigation_screen(prompt.text()))
        {
            continue;
        }
        contexts.extend(prompt_schema_refusals_visit(
            root,
            visible_set,
            workspace,
            &target,
            true,
            cache,
            seen,
            allow_missing_interfaces,
            sim_ports,
            local_lint,
        )?);
    }
    let Some(iface) = current.interface_obj().filter(|_| !local_lint) else {
        let mut out = calls_issues;
        out.extend(contexts);
        return Ok(out);
    };
    let schema_issues =
        cache.schema_issues_for_prompt(current.path(), iface, current.raw_interface_json());

    let status_ok = matches!(
        iface.get("status").and_then(Value::as_str),
        Some("draft" | "approved")
    );
    let mut status_problems = Vec::new();
    if current.is_frontmatter() || !status_ok {
        if let Some(prob) = prompt_refusal(&current, "interface") {
            status_problems.push(prob.with_path(current.path()));
        }
    }

    let mut called = Vec::new();
    if let Some(calls) = iface.get("calls").and_then(Value::as_array) {
        for call in calls {
            if let Some(target) = call.get("target").and_then(Value::as_str) {
                called.extend(prompt_schema_refusals_visit(
                    root,
                    visible_set,
                    workspace,
                    target,
                    context_only,
                    cache,
                    seen,
                    allow_missing_interfaces,
                    sim_ports,
                    local_lint,
                )?);
            }
        }
    }

    let mut out = Vec::with_capacity(
        status_problems.len()
            + schema_issues.len()
            + calls_issues.len()
            + called.len()
            + contexts.len(),
    );
    out.extend(status_problems);
    out.extend(schema_issues);
    out.extend(calls_issues);
    out.extend(called);
    out.extend(contexts);
    Ok(out)
}

/// Port of `@promptdriven/runtime-client` `interfaceFindings` for `pdd lint --local` partial mode.
pub fn interface_findings(
    root: &Path,
    visible_set: &HashSet<String>,
    workspace: &WorkspacePolicy,
    paths: &[String],
) -> Vec<PreflightProblem> {
    let mut cache = PreflightCache::default();
    let mut out = Vec::new();
    for path in paths {
        let prompt = match cache.load_prompt(root, visible_set, path, workspace) {
            Ok(pr) => pr,
            Err(prob) => {
                out.push(PreflightProblem::new(
                    path,
                    prob.code(),
                    "interface",
                    prob.message(),
                ));
                continue;
            }
        };
        let problem = prompt_refusal(&prompt, "interface");
        let mut calls_problems: Vec<PreflightProblem> =
            plain_markdown_calls_problems(root, visible_set, &prompt, &mut cache, workspace, None)
                .into_iter()
                .map(|item| {
                    let msg = match item.hint() {
                        Some(h) => format!("{} {h}", item.message()),
                        None => item.message().to_string(),
                    };
                    PreflightProblem::new(item.path(), item.code(), item.section(), msg)
                })
                .collect();
        calls_problems.extend(cache.referenced_contract_problem(
            root,
            visible_set,
            workspace,
            &prompt,
        ));
        let Some(iface) = prompt.interface_obj() else {
            if let Some(p) = problem {
                out.push(p.with_path(path));
            }
            out.extend(calls_problems);
            continue;
        };
        let schema: Vec<PreflightProblem> =
            interface_schema_problems(iface, prompt.raw_interface_json())
                .into_iter()
                .map(|item| {
                    PreflightProblem::new(
                        path,
                        item.code,
                        item.pointer.clone(),
                        format!("{path} {} {}", item.pointer, item.rule),
                    )
                })
                .collect();
        let mut all = Vec::with_capacity(schema.len() + calls_problems.len() + 1);
        all.extend(schema);
        all.extend(calls_problems);
        if let Some(p) = problem {
            if !all.iter().any(|item| item.code() == p.code()) {
                all.insert(0, p.with_path(path));
            }
        }
        out.extend(all);
    }
    out
}

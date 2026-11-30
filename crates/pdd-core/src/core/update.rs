// Prompt: prompts/pdd-core/update.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::core::diff_symbols::{extract_diff_summary, DiffSummary};
use crate::core::owner::{
    header_entries, header_hash_state, parse_bindings_json, resolve_owners, HeadInput, PromptInput,
};
use crate::core::paths::{
    canonical_repo_path_checked, is_implicit_unowned_excluded, is_secret_path, is_test_prompt_path,
    resolve_user_path_with_root,
};

pub const MAX_RANGE_LEN: usize = 256;
pub const BINARY_PROBE_BYTES: usize = 8_192;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GitChangeEntry {
    pub path: String,
    pub status: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UpdateScope {
    pub kind: String,
    pub range: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub widened_from: Option<String>,
    pub files: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnownedEntry {
    pub path: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DriftedEntry {
    pub path: String,
    pub owner: String,
    pub status: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReminderEntry {
    pub path: String,
    pub owner: String,
    pub status: String,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffStats {
    pub added: usize,
    pub removed: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleRow {
    pub path: String,
    pub owner: String,
    pub owners: Vec<String>,
    pub source: Option<String>,
    pub certain: bool,
    pub status: String,
    pub prompt_sha256: Option<String>,
    pub header_state: Option<String>,
    pub diff_stats: DiffStats,
    pub changed_symbols: Vec<crate::core::diff_symbols::ChangedSymbol>,
    pub deleted: bool,
    pub renamed_from: Option<String>,
    pub note: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PromptGroup {
    pub prompt: String,
    pub status: String,
    pub prompt_changed: bool,
    pub prompt_sha256: Option<String>,
    pub owner_certain: bool,
    pub modules: Vec<String>,
    pub diff_stats: DiffStats,
    pub changed_symbols: Vec<crate::core::diff_symbols::ChangedSymbol>,
    pub instructions: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UpdateSyncReport {
    pub schema_version: String,
    pub ok: bool,
    pub mode: String,
    pub scope: UpdateScope,
    pub prompts: Vec<PromptGroup>,
    pub modules: Vec<ModuleRow>,
    pub unowned: Vec<UnownedEntry>,
    pub drifted: Vec<DriftedEntry>,
    pub reminders: Vec<ReminderEntry>,
    pub updated: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnalyzeUpdateInput {
    pub cwd: String,
    pub files: Vec<String>,
    pub from: Option<String>,
    pub all: bool,
    pub branch: bool,
    pub check: bool,
    pub write: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnalyzeUpdateResult {
    pub ok: bool,
    #[serde(rename = "exitCode")]
    pub exit_code: i32,
    pub error: Option<String>,
    pub root: Option<String>,
    pub report: Option<UpdateSyncReport>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunUpdateResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FileReadOutcome {
    Absent,
    Ok(String),
    Binary,
    Symlink,
    NonRegular,
    Oversized,
    Unreadable(String),
}

pub type GitScopeEntries = (Vec<GitChangeEntry>, Option<String>, Option<String>);

pub trait UpdatePorts {
    fn resolve_root(&mut self, cwd: &str) -> Option<String> {
        Some(cwd.to_string())
    }
    fn cwd_rel(&self) -> &str {
        ""
    }
    fn git_entries(&mut self, root: &str) -> Vec<GitChangeEntry>;
    fn git_entries_for_scope(
        &mut self,
        root: &str,
        _kind: &str,
        _range: Option<&str>,
    ) -> Result<GitScopeEntries, String> {
        Ok((self.git_entries(root), None, None))
    }
    fn git_diff(&mut self, path: &str) -> String;
    fn read_file(&mut self, path: &str) -> Option<String>;
    fn read_file_checked(&mut self, path: &str) -> FileReadOutcome {
        match self.read_file(path) {
            Some(s) => {
                if is_binary_prefix(s.as_bytes()) {
                    FileReadOutcome::Binary
                } else {
                    FileReadOutcome::Ok(s)
                }
            }
            None => FileReadOutcome::Absent,
        }
    }
    fn all_tracked_files(&mut self, _root: &str) -> Vec<String> {
        Vec::new()
    }
}

pub fn is_binary_prefix(bytes: &[u8]) -> bool {
    let end = bytes.len().min(BINARY_PROBE_BYTES);
    bytes[..end].contains(&0)
}

pub fn validate_from_range(raw: &str) -> Result<String, String> {
    if raw.is_empty()
        || raw.len() > MAX_RANGE_LEN
        || raw.chars().any(|c| c.is_whitespace())
        || raw.bytes().any(|b| b <= 0x1f || b == 0x7f)
        || raw.contains("...")
    {
        return Err(format!("Invalid --from range \"{raw}\"."));
    }
    let parts: Vec<&str> = raw.split("..").collect();
    if parts.len() > 2 {
        return Err(format!("Invalid --from range \"{raw}\"."));
    }
    for part in &parts {
        if part.is_empty() || part.starts_with('-') {
            return Err(format!("Invalid --from range \"{raw}\"."));
        }
    }
    if parts.len() == 1 {
        Ok(format!("{}..HEAD", parts[0]))
    } else {
        Ok(raw.to_string())
    }
}

fn parse_ignore_globs(pdd_json_raw: &str) -> Vec<String> {
    let Ok(Value::Object(root)) = serde_json::from_str::<Value>(pdd_json_raw) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for container_key in ["update", "sync"] {
        if let Some(arr) = root
            .get(container_key)
            .and_then(|v| v.get("ignore"))
            .and_then(Value::as_array)
        {
            for item in arr {
                if let Some(s) = item.as_str() {
                    out.push(s.to_string());
                }
            }
        }
    }
    if let Some(arr) = root.get("ignore").and_then(Value::as_array) {
        for item in arr {
            if let Some(s) = item.as_str() {
                out.push(s.to_string());
            }
        }
    }
    out
}

fn fail_usage(msg: impl Into<String>) -> AnalyzeUpdateResult {
    AnalyzeUpdateResult {
        ok: false,
        exit_code: 2,
        error: Some(msg.into()),
        root: None,
        report: None,
    }
}

pub fn analyze_update<P: UpdatePorts>(
    input: &AnalyzeUpdateInput,
    ports: &mut P,
) -> AnalyzeUpdateResult {
    let is_default_scope =
        input.files.is_empty() && input.from.is_none() && !input.all && !input.branch;
    let first = analyze_update_inner(input, ports);
    if input.check && is_default_scope && first.error.is_none() {
        if let Some(ref rep) = first.report {
            if rep.modules.is_empty() && rep.prompts.is_empty() {
                let mut wide_input = input.clone();
                wide_input.all = true;
                let mut widened = analyze_update_inner(&wide_input, ports);
                if let Some(ref mut wrep) = widened.report {
                    wrep.scope.widened_from = Some("working-tree".to_string());
                }
                return widened;
            }
        }
    }
    first
}

fn analyze_update_inner<P: UpdatePorts>(
    input: &AnalyzeUpdateInput,
    ports: &mut P,
) -> AnalyzeUpdateResult {
    // 1. Strict upfront validation BEFORE any Git/FS calls
    if input.check && input.write {
        return fail_usage("Cannot combine --check and --write.");
    }
    if input.write {
        return fail_usage(
            "Location: pdd update --write\n\
Invariant: pdd-core update is strictly read-only and never rewrites prompts, headers, or sidecars.\n\
Fix: remove --write and update prompts explicitly before editing code.\n\
Rerun: `pdd-core update --check`",
        );
    }

    let scope_count = usize::from(!input.files.is_empty())
        + usize::from(input.from.is_some())
        + usize::from(input.branch)
        + usize::from(input.all);
    if scope_count > 1 {
        return fail_usage("Cannot combine FILE operands with --from, --branch, or --all.");
    }

    let normalized_range = if let Some(raw_from) = &input.from {
        match validate_from_range(raw_from) {
            Ok(r) => Some(r),
            Err(e) => return fail_usage(e),
        }
    } else {
        None
    };

    let Some(root) = ports.resolve_root(&input.cwd) else {
        return fail_usage("pdd update works inside a Git repository.");
    };

    let cwd_rel = ports.cwd_rel().to_string();
    let mut explicit_files = Vec::new();
    for raw in &input.files {
        let res = resolve_user_path_with_root(Some(&root), &cwd_rel, raw);
        if !res.ok {
            return fail_usage(res.error.unwrap_or_default());
        }
        let canon = res.path.unwrap();
        if is_secret_path(&canon) {
            return fail_usage(format!("Refusing to inspect secret path \"{canon}\"."));
        }
        explicit_files.push(canon);
    }

    // Check pdd.json & pdd-workspace.json symlink fail-closed
    let mut ignore_globs = Vec::new();
    for cfg_name in ["pdd.json", "pdd-workspace.json"] {
        match ports.read_file_checked(cfg_name) {
            FileReadOutcome::Symlink => {
                return fail_usage(format!("{cfg_name} must not be a symlink."));
            }
            FileReadOutcome::Ok(content) if cfg_name == "pdd.json" => {
                ignore_globs = parse_ignore_globs(&content);
            }
            _ => {}
        }
    }

    // Check pdd-bindings.json fail-closed
    let bindings_raw = match ports.read_file_checked("pdd-bindings.json") {
        FileReadOutcome::Absent => None,
        FileReadOutcome::Ok(content) => Some(content),
        FileReadOutcome::Symlink => {
            return fail_usage("pdd-bindings.json must not be a symlink.");
        }
        FileReadOutcome::Oversized => {
            return fail_usage("pdd-bindings.json exceeds 64 KiB limit.");
        }
        FileReadOutcome::Binary | FileReadOutcome::NonRegular | FileReadOutcome::Unreadable(_) => {
            return fail_usage("pdd-bindings.json could not be read.");
        }
    };
    let parsed_bindings = parse_bindings_json(bindings_raw.as_deref());
    if bindings_raw.is_some() && !parsed_bindings.ok {
        return fail_usage("pdd-bindings.json is malformed or does not match pdd.bindings.v1.");
    }

    // 2. Scope collection
    let (scope_kind, scope_range, widened_from, entries): (
        String,
        Option<String>,
        Option<String>,
        Vec<GitChangeEntry>,
    ) = if !explicit_files.is_empty() {
        let ents = explicit_files
            .iter()
            .map(|p| GitChangeEntry {
                path: p.clone(),
                status: "M".to_string(),
            })
            .collect();
        ("files".to_string(), None, None, ents)
    } else if let Some(ref r) = normalized_range {
        match ports.git_entries_for_scope(&root, "from", Some(r)) {
            Ok((ents, eff_range, widened)) => (
                "from".to_string(),
                eff_range.or_else(|| Some(r.clone())),
                widened,
                ents,
            ),
            Err(e) => return fail_usage(e),
        }
    } else if input.branch {
        match ports.git_entries_for_scope(&root, "branch", None) {
            Ok((ents, eff_range, widened)) => ("branch".to_string(), eff_range, widened, ents),
            Err(e) => return fail_usage(e),
        }
    } else if input.all {
        match ports.git_entries_for_scope(&root, "all", None) {
            Ok((ents, eff_range, widened)) => ("all".to_string(), eff_range, widened, ents),
            Err(e) => return fail_usage(e),
        }
    } else {
        match ports.git_entries_for_scope(&root, "working-tree", None) {
            Ok((ents, eff_range, widened)) => {
                let kind = if widened.is_some() {
                    if eff_range.is_some() {
                        "branch".to_string()
                    } else {
                        "all".to_string()
                    }
                } else {
                    "working-tree".to_string()
                };
                (kind, eff_range, widened, ents)
            }
            Err(e) => return fail_usage(e),
        }
    };

    let is_explicit = scope_kind == "files";
    let is_all = scope_kind == "all";
    let mut filtered_entries: Vec<GitChangeEntry> = Vec::new();
    let mut changed_prompts = BTreeSet::new();
    let mut bindings_touched = false;

    for e in entries {
        if e.path.starts_with(".pdd/") {
            continue;
        }
        if canonical_repo_path_checked(&e.path).is_err() || is_secret_path(&e.path) {
            if is_all {
                continue;
            }
            if is_explicit {
                return fail_usage(format!("Refusing to inspect path \"{}\".", e.path));
            }
            continue;
        }
        if e.path == "pdd-bindings.json" {
            bindings_touched = true;
        }
        if e.path.to_ascii_lowercase().ends_with(".prompt.md") && e.status != "T" {
            changed_prompts.insert(e.path.clone());
        }
        filtered_entries.push(e);
    }

    let mode = if input.check {
        "check".to_string()
    } else {
        "plan".to_string()
    };

    if filtered_entries.is_empty() && !(is_all && !parsed_bindings.modules.is_empty()) {
        return AnalyzeUpdateResult {
            ok: true,
            exit_code: 0,
            error: None,
            root: Some(root),
            report: Some(UpdateSyncReport {
                schema_version: "pdd.update-sync.v1".to_string(),
                ok: true,
                mode,
                scope: UpdateScope {
                    kind: scope_kind,
                    range: scope_range,
                    widened_from,
                    files: Vec::new(),
                },
                prompts: Vec::new(),
                modules: Vec::new(),
                unowned: Vec::new(),
                drifted: Vec::new(),
                reminders: Vec::new(),
                updated: Vec::new(),
            }),
        };
    }

    let mut scope_files_set = BTreeSet::new();
    for e in &filtered_entries {
        scope_files_set.insert(e.path.clone());
    }

    let mut unowned = Vec::new();
    let mut drifted = Vec::new();
    let mut reminders = Vec::new();
    let mut modules_out = Vec::new();
    let mut prompt_groups: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut structural_failure = false;

    // Audit misplaced test prompts touched in scope
    for p in &changed_prompts {
        if is_test_prompt_path(p) {
            structural_failure = true;
            drifted.push(DriftedEntry {
                path: p.clone(),
                owner: p.clone(),
                status: "misplaced-test-prompt".to_string(),
            });
        }
    }

    // Track all known files + cached prompts
    let mut all_paths_set: BTreeSet<String> = ports.all_tracked_files(&root).into_iter().collect();
    for e in &filtered_entries {
        all_paths_set.insert(e.path.clone());
    }
    for (m, plist) in &parsed_bindings.modules {
        all_paths_set.insert(m.clone());
        for p in plist.iter().flatten() {
            all_paths_set.insert(p.clone());
        }
    }

    let mut prompt_contents: BTreeMap<String, Option<String>> = BTreeMap::new();

    // Audit bindings entries in --all or when pdd-bindings.json is touched
    let mut audited_modules = BTreeSet::new();
    if is_all || bindings_touched {
        for (mod_path, prompt_opts) in &parsed_bindings.modules {
            audited_modules.insert(mod_path.clone());
            let mod_exists = !matches!(ports.read_file_checked(mod_path), FileReadOutcome::Absent);
            for owner_prompt in prompt_opts.iter().flatten() {
                if !mod_exists {
                    drifted.push(DriftedEntry {
                        path: mod_path.clone(),
                        owner: owner_prompt.clone(),
                        status: "deleted".to_string(),
                    });
                    prompt_groups
                        .entry(owner_prompt.clone())
                        .or_default()
                        .push((mod_path.clone(), "deleted".to_string()));
                }
            }
        }
    }

    // #3768: when an owning prompt changes while its owned code file is untouched,
    // pull matching tracked/bound files into module evaluation as unmodified ("T") entries.
    let mut eval_entries: Vec<GitChangeEntry> = filtered_entries.clone();
    if !changed_prompts.is_empty() && !is_all {
        let mut already: BTreeSet<String> = eval_entries.iter().map(|e| e.path.clone()).collect();
        let mut reverse_candidates = BTreeSet::new();
        for (mod_path, p_list) in &parsed_bindings.modules {
            if p_list.iter().flatten().any(|p| changed_prompts.contains(p)) {
                reverse_candidates.insert(mod_path.clone());
            }
        }
        for tracked in &all_paths_set {
            if already.contains(tracked)
                || tracked.to_ascii_lowercase().ends_with(".prompt.md")
                || tracked == "pdd-bindings.json"
                || tracked == "pdd.json"
                || tracked == "pdd-workspace.json"
            {
                continue;
            }
            if is_implicit_unowned_excluded(tracked, &ignore_globs)
                && !parsed_bindings.modules.contains_key(tracked)
            {
                continue;
            }
            if let FileReadOutcome::Ok(content) = ports.read_file_checked(tracked) {
                if header_entries(&content, false)
                    .iter()
                    .any(|h| changed_prompts.contains(&h.prompt))
                {
                    reverse_candidates.insert(tracked.clone());
                }
            }
        }
        for cand in reverse_candidates {
            if already.insert(cand.clone()) {
                eval_entries.push(GitChangeEntry {
                    path: cand,
                    status: "T".to_string(),
                });
            }
        }
    }

    for entry in &eval_entries {
        let path = &entry.path;
        if path.to_ascii_lowercase().ends_with(".prompt.md")
            || path == "pdd-bindings.json"
            || path == "pdd.json"
            || path == "pdd-workspace.json"
        {
            continue;
        }
        let is_tracked_unmodified = entry.status == "T";
        let is_deleted = entry.status == "D";

        if is_deleted {
            if let Some(b_list) = parsed_bindings.modules.get(path) {
                if !audited_modules.contains(path) {
                    for owner_prompt in b_list.iter().flatten() {
                        drifted.push(DriftedEntry {
                            path: path.clone(),
                            owner: owner_prompt.clone(),
                            status: "deleted".to_string(),
                        });
                    }
                }
            }
            continue;
        }

        let read_outcome = ports.read_file_checked(path);
        let has_binding = parsed_bindings.modules.contains_key(path);
        let content = match read_outcome {
            FileReadOutcome::Ok(s) => s,
            FileReadOutcome::Binary => {
                if is_explicit || has_binding {
                    return fail_usage(format!("Refusing binary file \"{path}\"."));
                }
                if !is_implicit_unowned_excluded(path, &ignore_globs) {
                    unowned.push(UnownedEntry {
                        path: path.clone(),
                        reason: "binary file (skipped)".to_string(),
                    });
                }
                continue;
            }
            FileReadOutcome::Symlink => {
                if is_explicit || has_binding {
                    return fail_usage(format!("Refusing symlink \"{path}\"."));
                }
                if !is_implicit_unowned_excluded(path, &ignore_globs) {
                    unowned.push(UnownedEntry {
                        path: path.clone(),
                        reason: "symlink (skipped)".to_string(),
                    });
                }
                continue;
            }
            FileReadOutcome::NonRegular => {
                if is_explicit || has_binding {
                    return fail_usage(format!("Refusing non-regular file \"{path}\"."));
                }
                if !is_implicit_unowned_excluded(path, &ignore_globs) {
                    unowned.push(UnownedEntry {
                        path: path.clone(),
                        reason: "non-regular entry (skipped)".to_string(),
                    });
                }
                continue;
            }
            FileReadOutcome::Absent => {
                if has_binding && !audited_modules.contains(path) {
                    if let Some(b_list) = parsed_bindings.modules.get(path) {
                        for owner_prompt in b_list.iter().flatten() {
                            drifted.push(DriftedEntry {
                                path: path.clone(),
                                owner: owner_prompt.clone(),
                                status: "deleted".to_string(),
                            });
                        }
                    }
                }
                continue;
            }
            FileReadOutcome::Oversized | FileReadOutcome::Unreadable(_) => {
                if is_explicit || has_binding {
                    return fail_usage(format!("Could not read \"{path}\"."));
                }
                continue;
            }
        };

        // Pre-fetch referenced prompts for this file
        let raw_headers = header_entries(&content, false);
        let mut candidate_prompts = BTreeSet::new();
        for rh in &raw_headers {
            candidate_prompts.insert(rh.prompt.clone());
        }
        if let Some(b_list) = parsed_bindings.modules.get(path) {
            for p in b_list.iter().flatten() {
                candidate_prompts.insert(p.clone());
            }
        }

        for cp in &candidate_prompts {
            if !prompt_contents.contains_key(cp) {
                let p_res = match ports.read_file_checked(cp) {
                    FileReadOutcome::Ok(s) => {
                        all_paths_set.insert(cp.clone());
                        Some(s)
                    }
                    _ => None,
                };
                prompt_contents.insert(cp.clone(), p_res);
            }
        }

        let all_paths_vec: Vec<String> = all_paths_set.iter().cloned().collect();
        let prompt_inputs: Vec<PromptInput> = candidate_prompts
            .iter()
            .filter_map(|cp| {
                prompt_contents
                    .get(cp)
                    .and_then(|o| o.as_ref())
                    .map(|c| PromptInput {
                        path: cp.clone(),
                        content: c.clone(),
                    })
            })
            .collect();

        let owner_res = resolve_owners(
            std::slice::from_ref(path),
            &all_paths_vec,
            bindings_raw.as_deref(),
            false,
            &[HeadInput {
                path: path.clone(),
                content: Some(content.clone()),
            }],
            &prompt_inputs,
        );
        let entry_owner = &owner_res.files[0];

        if entry_owner.owners.is_empty() {
            if is_explicit || !is_implicit_unowned_excluded(path, &ignore_globs) {
                unowned.push(UnownedEntry {
                    path: path.clone(),
                    reason: "no owning prompt".to_string(),
                });
            }
            continue;
        }

        let diff_text = if is_tracked_unmodified {
            String::new()
        } else {
            ports.git_diff(path)
        };
        let diff_summary = extract_diff_summary(&diff_text);

        for owner_prompt in &entry_owner.owners {
            if is_test_prompt_path(owner_prompt) {
                structural_failure = true;
                drifted.push(DriftedEntry {
                    path: path.clone(),
                    owner: owner_prompt.clone(),
                    status: "misplaced-test-prompt".to_string(),
                });
                continue;
            }
            let prompt_body = prompt_contents.get(owner_prompt).and_then(|o| o.as_deref());
            if prompt_body.is_none() {
                structural_failure = true;
                drifted.push(DriftedEntry {
                    path: path.clone(),
                    owner: owner_prompt.clone(),
                    status: "missing-prompt".to_string(),
                });
                continue;
            }

            let matching_header = raw_headers.iter().find(|h| &h.prompt == owner_prompt);
            let hash_state = match matching_header {
                Some(h) => header_hash_state(h.sha256.as_deref(), prompt_body),
                None => header_hash_state(None, prompt_body),
            };
            let header_state = matching_header.map(|_| hash_state.state.clone());
            let prompt_sha256 = hash_state.expected.clone();

            let prompt_changed = changed_prompts.contains(owner_prompt);
            let is_added = matches!(entry.status.as_str(), "A" | "C" | "??");
            let effective_diff = if is_added && diff_summary.added == 0 && diff_summary.removed == 0
            {
                let lines = content.lines().count();
                DiffSummary {
                    added: lines,
                    removed: 0,
                    changed_symbols: diff_summary.changed_symbols.clone(),
                }
            } else {
                diff_summary.clone()
            };
            let code_changed = effective_diff.added > 0 || effective_diff.removed > 0 || is_added;

            let status = if hash_state.state == "stale" {
                "prompt-stale"
            } else if code_changed {
                if prompt_changed {
                    "reconciled"
                } else {
                    "changed"
                }
            } else if prompt_changed {
                "prompt-changed"
            } else {
                "current"
            };

            match status {
                "prompt-stale" => {
                    drifted.push(DriftedEntry {
                        path: path.clone(),
                        owner: owner_prompt.clone(),
                        status: "prompt-stale".to_string(),
                    });
                }
                "changed" => {
                    reminders.push(ReminderEntry {
                        path: path.clone(),
                        owner: owner_prompt.clone(),
                        status: "changed".to_string(),
                        message: format!(
                            "Verify {owner_prompt} still matches {path} (OK for pure bugfixes or split prompt/code PRs)."
                        ),
                    });
                }
                "prompt-changed" => {
                    reminders.push(ReminderEntry {
                        path: path.clone(),
                        owner: owner_prompt.clone(),
                        status: "prompt-changed".to_string(),
                        message: format!(
                            "{owner_prompt} changed; regenerate or verify {path} (OK when the edit does not change behavior)."
                        ),
                    });
                }
                _ => {}
            }

            let row = ModuleRow {
                path: path.clone(),
                owner: owner_prompt.clone(),
                owners: entry_owner.owners.clone(),
                source: entry_owner.source.clone(),
                certain: entry_owner.certain,
                status: status.to_string(),
                prompt_sha256,
                header_state,
                diff_stats: DiffStats {
                    added: effective_diff.added,
                    removed: effective_diff.removed,
                },
                changed_symbols: effective_diff.changed_symbols,
                deleted: false,
                renamed_from: None,
                note: entry_owner.note.clone(),
            };
            modules_out.push(row);
            prompt_groups
                .entry(owner_prompt.clone())
                .or_default()
                .push((path.clone(), status.to_string()));
        }
    }

    unowned.sort_by(|a, b| a.path.cmp(&b.path));
    drifted.sort_by(|a, b| (&a.path, &a.owner, &a.status).cmp(&(&b.path, &b.owner, &b.status)));
    drifted.dedup();
    reminders.sort_by(|a, b| (&a.path, &a.owner).cmp(&(&b.path, &b.owner)));
    reminders.dedup();
    modules_out.sort_by(|a, b| (&a.path, &a.owner).cmp(&(&b.path, &b.owner)));

    let prompts_out: Vec<PromptGroup> = prompt_groups
        .into_iter()
        .map(|(prompt, rows)| {
            let mut group_mods: Vec<&ModuleRow> = modules_out
                .iter()
                .filter(|m| m.owner == prompt)
                .collect();
            group_mods.sort_by(|a, b| a.path.cmp(&b.path));
            let mut mods: Vec<String> = rows.iter().map(|(m, _)| m.clone()).collect();
            mods.sort();
            mods.dedup();
            let added: usize = group_mods.iter().map(|m| m.diff_stats.added).sum();
            let removed: usize = group_mods.iter().map(|m| m.diff_stats.removed).sum();
            let mut sym_map: BTreeMap<String, String> = BTreeMap::new();
            for m in &group_mods {
                for sym in &m.changed_symbols {
                    sym_map
                        .entry(sym.symbol.clone())
                        .and_modify(|existing| {
                            if *existing != sym.kind {
                                *existing = "updated".to_string();
                            }
                        })
                        .or_insert_with(|| sym.kind.clone());
                }
            }
            let changed_symbols: Vec<crate::core::diff_symbols::ChangedSymbol> = sym_map
                .into_iter()
                .map(|(symbol, kind)| crate::core::diff_symbols::ChangedSymbol { kind, symbol })
                .collect();
            let status = if rows.iter().any(|(_, s)| s == "prompt-stale") {
                "prompt-stale"
            } else if rows.iter().any(|(_, s)| s == "deleted") {
                "deleted"
            } else if rows.iter().any(|(_, s)| s == "changed") {
                "changed"
            } else if rows.iter().any(|(_, s)| s == "prompt-changed") {
                "prompt-changed"
            } else if rows.iter().any(|(_, s)| s == "reconciled") {
                "reconciled"
            } else {
                "current"
            };
            let mut instructions = Vec::new();
            let stale_paths: Vec<&str> = group_mods
                .iter()
                .filter(|m| m.status == "prompt-stale")
                .map(|m| m.path.as_str())
                .collect();
            if !stale_paths.is_empty() {
                instructions.push(format!(
                    "Legacy header hash disagrees with {prompt} for {}; verify behavior and update or remove the legacy sha256 header.",
                    stale_paths.join(", ")
                ));
            }
            let deleted_paths: Vec<&str> = group_mods
                .iter()
                .filter(|m| m.status == "deleted")
                .map(|m| m.path.as_str())
                .collect();
            if !deleted_paths.is_empty() {
                instructions.push(format!(
                    "Bound module(s) missing on disk ({}); remove stale entries from pdd-bindings.json or restore the file.",
                    deleted_paths.join(", ")
                ));
            }
            for m in &group_mods {
                if m.status == "changed" {
                    instructions.push(format!(
                        "Verify {} still matches {} (OK for pure bugfixes or split prompt/code PRs).",
                        m.owner, m.path
                    ));
                } else if m.status == "prompt-changed" {
                    instructions.push(format!(
                        "{} changed; regenerate or verify {} (OK when the edit does not change behavior).",
                        m.owner, m.path
                    ));
                }
            }
            if instructions.is_empty() {
                if status == "reconciled" {
                    instructions.push(format!("Co-changed with {prompt}; reconciled."));
                } else {
                    instructions.push("In sync; no action needed.".to_string());
                }
            }
            let prompt_sha256 = group_mods.first().and_then(|m| m.prompt_sha256.clone());
            let owner_certain = group_mods.iter().all(|m| m.certain);
            let prompt_changed = changed_prompts.contains(&prompt);
            PromptGroup {
                prompt,
                status: status.to_string(),
                prompt_changed,
                prompt_sha256,
                owner_certain,
                modules: mods,
                diff_stats: DiffStats { added, removed },
                changed_symbols,
                instructions,
            }
        })
        .collect();

    let (ok, exit_code) = if input.check {
        let clean = drifted.is_empty() && !structural_failure;
        (clean, if clean { 0 } else { 1 })
    } else {
        (true, 0)
    };

    let report = UpdateSyncReport {
        schema_version: "pdd.update-sync.v1".to_string(),
        ok,
        mode,
        scope: UpdateScope {
            kind: scope_kind,
            range: scope_range,
            widened_from,
            files: scope_files_set.into_iter().collect(),
        },
        prompts: prompts_out,
        modules: modules_out,
        unowned,
        drifted,
        reminders,
        updated: Vec::new(),
    };

    AnalyzeUpdateResult {
        ok,
        exit_code,
        error: None,
        root: Some(root),
        report: Some(report),
    }
}

pub fn format_update_human(report: &UpdateSyncReport) -> String {
    let mut out = String::new();
    match &report.scope.range {
        Some(r) => out.push_str(&format!("Scope: {} ({r})\n", report.scope.kind)),
        None => out.push_str(&format!("Scope: {}\n", report.scope.kind)),
    }
    if !report.drifted.is_empty() {
        out.push_str("Drifted:\n");
        for d in &report.drifted {
            out.push_str(&format!("  {} -> {} ({})\n", d.path, d.owner, d.status));
        }
    }
    if !report.reminders.is_empty() {
        out.push_str("Reminders:\n");
        for r in &report.reminders {
            out.push_str(&format!("  {} -> {}: {}\n", r.path, r.owner, r.message));
        }
    }
    if !report.unowned.is_empty() {
        out.push_str("Unowned:\n");
        for u in &report.unowned {
            out.push_str(&format!("  {} ({})\n", u.path, u.reason));
        }
    }
    if report.drifted.is_empty() && report.reminders.is_empty() && report.unowned.is_empty() {
        out.push_str("Clean: no prompt drift detected.\n");
    }
    out
}

pub fn run_update<P: UpdatePorts>(
    input: &AnalyzeUpdateInput,
    json: bool,
    ports: &mut P,
) -> RunUpdateResult {
    let analyzed = analyze_update(input, ports);
    if analyzed.exit_code == 2 {
        let mut stderr = analyzed
            .error
            .unwrap_or_else(|| "Invalid arguments.".to_string());
        if !stderr.ends_with('\n') {
            stderr.push('\n');
        }
        return RunUpdateResult {
            exit_code: 2,
            stdout: String::new(),
            stderr,
        };
    }
    let Some(report) = analyzed.report else {
        return RunUpdateResult {
            exit_code: analyzed.exit_code,
            stdout: String::new(),
            stderr: analyzed.error.map(|e| format!("{e}\n")).unwrap_or_default(),
        };
    };

    let stdout = if json {
        format!("{}\n", serde_json::to_string(&report).unwrap())
    } else {
        format_update_human(&report)
    };
    RunUpdateResult {
        exit_code: analyzed.exit_code,
        stdout,
        stderr: String::new(),
    }
}

// Prompt: prompts/pdd-core/os-shell.prompt.md

mod fs;
mod git;
mod process;

pub use self::process::{exec_shell_command, PROVE_OUTPUT_CAP_BYTES};

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

use self::fs::{
    list_root_entries, read_bindings_nofollow, read_file_nofollow_checked, read_file_nofollow_text,
    read_head_nofollow_status, read_instruction_status, HeadReadOutcome, MAX_LINT_FILE_BYTES,
    MAX_UPDATE_FILE_BYTES,
};
use self::git::{
    apply_bug_contrast_overlays, detect_shadow_binaries, git_changed_files, git_diff_for_file,
    git_diff_spotlight, git_ls_files, git_resolve_merge_base, git_show_file, git_tracked_files,
    git_update_entries_for_scope, resolve_git_root_and_rel, WorktreePair,
};
use self::process::{
    current_scrubbed_env, exec_program_bounded, probe_host_capabilities, FORMAL_OUTPUT_CAP_BYTES,
};
use crate::cli::{
    parse_cli, FilesArgs, LintArgs, OwnerArgs, ParsedArgs, ProveArgs, StatusArgs, UpdateArgs,
};
use crate::core::discovery::{match_tests, parse_prompt_metadata, MatchTestsResult};
use crate::core::files::{
    run_project_files, FilesPorts, FoundStory, FoundTest, FoundTestsView, ReadPromptError,
    ReadPromptInterface, ReadPromptResult, TestPreflightPortResult,
};
use crate::core::lint::config::parse_lint_config;
use crate::core::lint::diff_spotlight::DiffSpotlightResult;
use crate::core::lint::{run_local_lint, LintPorts, RunLocalLintInput};
use crate::core::owner::{resolve_owners, run_owner, HeadInput, OwnerPorts, PromptInput};
use crate::core::prove::formal::{
    detect_language, discover_formal_scope, inspect_formal_file_binding, is_formal_test_file,
};
use crate::core::prove::polyglot::{parse_test_summary_output, plan_formal_runner};
use crate::core::prove::verify_config::{
    detect_repo_test_command, parse_verify_config, VerifyConfig,
};
use crate::core::prove::{
    run_prove, CmdExecOutput, ExtraModeAChecks, MergeBaseInfo, ProveFormalSummary, ProvePorts,
    RunProveInput,
};
use crate::core::scenario_preflight::{preflight_scenario_json, PreflightRefusal};
use crate::core::status::{
    run_status, InstructionStatus, LoadedVerifyConfigPort, StatusFileOwner, StatusPorts,
};
use crate::core::update::{
    run_update, AnalyzeUpdateInput, FileReadOutcome, GitChangeEntry, UpdatePorts,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandExecution {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

fn build_found_tests(root: &Path) -> Option<(FoundTestsView, MatchTestsResult, BTreeSet<String>)> {
    let all_files = git_ls_files(root)?;
    let visible_set: BTreeSet<String> = all_files.iter().cloned().collect();
    let mut story_texts = BTreeMap::new();
    for f in &all_files {
        if crate::core::discovery::is_story_path(f) {
            if let Some(text) = read_file_nofollow_text(root, f, MAX_LINT_FILE_BYTES) {
                story_texts.insert(f.clone(), text);
            }
        }
    }
    let mut matched = match_tests(&all_files, &story_texts, true);
    // #3779: inspect orphan candidates on disk (bounded 256 KiB read) and drop non-PDD JSON files
    let mut kept_orphans = Vec::with_capacity(matched.orphans.len());
    let mut dropped_orphan_lines = BTreeSet::new();
    for orphan in matched.orphans {
        let is_scenario = read_file_nofollow_text(root, &orphan.path, 256 * 1024)
            .is_some_and(|raw| crate::core::discovery::looks_like_pdd_scenario_text(&raw));
        if is_scenario {
            kept_orphans.push(orphan);
        } else {
            dropped_orphan_lines.insert(format!("Warning: {}", orphan.line));
        }
    }
    matched.orphans = kept_orphans;
    if !dropped_orphan_lines.is_empty() {
        matched
            .warnings
            .retain(|w| !dropped_orphan_lines.contains(w));
    }
    let found = FoundTestsView {
        discovery_visible: matched.prompts.clone(),
        visible: all_files.clone(),
        stories: matched
            .stories
            .iter()
            .map(|s| FoundStory {
                path: s.path.clone(),
                title: s.title.clone(),
            })
            .collect(),
        tests: matched
            .tests
            .iter()
            .map(|t| FoundTest {
                path: t.path.clone(),
                files: t.files.clone(),
                story_paths: t.story_paths.clone(),
            })
            .collect(),
        orphans: matched.orphans.clone(),
        warnings: matched.warnings.clone(),
    };
    Some((found, matched, visible_set))
}

struct NativeStatusPorts {
    root: Option<PathBuf>,
    cwd_rel: String,
    all_files: Vec<String>,
    bindings: Option<Option<String>>,
    prompts: Vec<PromptInput>,
}

impl NativeStatusPorts {
    fn new(cwd: &Path) -> Self {
        let resolved = resolve_git_root_and_rel(cwd);
        let (root, cwd_rel) = match resolved {
            Some((r, rel)) => (Some(r), rel),
            None => (None, String::new()),
        };
        Self {
            root,
            cwd_rel,
            all_files: Vec::new(),
            bindings: None,
            prompts: Vec::new(),
        }
    }

    fn ensure_owner_cache(&mut self) {
        if !self.all_files.is_empty() {
            return;
        }
        let Some(ref root) = self.root else {
            return;
        };
        self.all_files = git_ls_files(root).unwrap_or_default();
        self.bindings = read_bindings_nofollow(root);
        for f in &self.all_files {
            if f.to_ascii_lowercase().ends_with(".prompt.md") {
                if let Some(text) = read_file_nofollow_text(root, f, MAX_LINT_FILE_BYTES) {
                    self.prompts.push(PromptInput {
                        path: f.clone(),
                        content: text,
                    });
                }
            }
        }
    }
}

impl StatusPorts for NativeStatusPorts {
    fn resolve_root(&mut self, _cwd: &str) -> Option<String> {
        self.root.as_ref().map(|p| p.to_string_lossy().to_string())
    }

    fn find_tests(&mut self, _root: &str) -> Option<FoundTestsView> {
        let r = self.root.as_ref()?;
        build_found_tests(r).map(|(f, _, _)| f)
    }

    fn changed_files(&mut self, _root: &str) -> Vec<String> {
        self.root
            .as_ref()
            .map(|r| git_changed_files(r))
            .unwrap_or_default()
    }

    fn read_instruction(&mut self, _root: &str) -> Option<InstructionStatus> {
        self.root.as_ref().map(|r| read_instruction_status(r))
    }

    fn load_config(&mut self, _root: &str) -> Option<LoadedVerifyConfigPort> {
        let r = self.root.as_ref()?;
        match read_file_nofollow_checked(r, "pdd.json", MAX_LINT_FILE_BYTES, true) {
            FileReadOutcome::Absent => None,
            FileReadOutcome::Ok(raw) => {
                let parsed = parse_verify_config(Some(&raw), "pdd.json");
                Some(LoadedVerifyConfigPort {
                    test: parsed.test,
                    paths: parsed.paths,
                    errors: parsed.errors,
                    formal_command: parsed.formal_command,
                })
            }
            FileReadOutcome::Symlink => Some(LoadedVerifyConfigPort {
                test: None,
                paths: Vec::new(),
                errors: vec!["pdd.json must not be a symlink".to_string()],
                formal_command: None,
            }),
            _ => Some(LoadedVerifyConfigPort {
                test: None,
                paths: Vec::new(),
                errors: vec!["pdd.json could not be read".to_string()],
                formal_command: None,
            }),
        }
    }

    fn find_owners(&mut self, path: &str) -> Option<StatusFileOwner> {
        self.ensure_owner_cache();
        let root = self.root.as_ref()?;
        let heads_vec = match read_head_nofollow_status(root, path) {
            HeadReadOutcome::Ok(content) => vec![HeadInput {
                path: path.to_string(),
                content: Some(content),
            }],
            HeadReadOutcome::Unreadable => vec![HeadInput {
                path: path.to_string(),
                content: None,
            }],
            HeadReadOutcome::Absent => Vec::new(),
        };
        let (bindings_text, bindings_unreadable) = match &self.bindings {
            None => (None, false),
            Some(None) => (None, true),
            Some(Some(s)) => (Some(s.as_str()), false),
        };
        let res = resolve_owners(
            &[path.to_string()],
            &self.all_files,
            bindings_text,
            bindings_unreadable,
            &heads_vec,
            &self.prompts,
        );
        res.files.into_iter().next().map(|f| StatusFileOwner {
            path: f.path,
            owner: f.owner,
            owners: f.owners,
            source: f.source,
            certain: f.certain,
            note: f.note,
        })
    }

    fn cwd_rel(&self) -> &str {
        &self.cwd_rel
    }
}

struct NativeOwnerPorts {
    root: Option<PathBuf>,
    root_str: Option<String>,
    cwd_rel: String,
}

impl NativeOwnerPorts {
    fn new(cwd: &Path) -> Self {
        match resolve_git_root_and_rel(cwd) {
            Some((r, rel)) => {
                let s = r.to_string_lossy().to_string();
                Self {
                    root: Some(r),
                    root_str: Some(s),
                    cwd_rel: rel,
                }
            }
            None => Self {
                root: None,
                root_str: None,
                cwd_rel: String::new(),
            },
        }
    }
}

impl OwnerPorts for NativeOwnerPorts {
    fn git_files(&mut self, _root: &str) -> Option<Vec<String>> {
        let r = self.root.as_ref()?;
        git_ls_files(r)
    }

    fn read_head(&mut self, path: &str) -> Option<String> {
        let r = self.root.as_ref()?;
        match read_head_nofollow_status(r, path) {
            HeadReadOutcome::Ok(content) => Some(content),
            _ => None,
        }
    }

    fn read_head_status(&mut self, path: &str) -> Option<Option<String>> {
        let r = self.root.as_ref()?;
        match read_head_nofollow_status(r, path) {
            HeadReadOutcome::Ok(content) => Some(Some(content)),
            HeadReadOutcome::Unreadable => Some(None),
            HeadReadOutcome::Absent => None,
        }
    }

    fn read_bindings(&mut self) -> Option<Option<String>> {
        let r = self.root.as_ref()?;
        read_bindings_nofollow(r)
    }

    fn read_prompt_head(&mut self, path: &str) -> Option<String> {
        let r = self.root.as_ref()?;
        read_file_nofollow_text(r, path, MAX_LINT_FILE_BYTES)
    }

    fn cwd_rel(&self) -> &str {
        &self.cwd_rel
    }

    fn repo_root_override(&self) -> Option<&str> {
        self.root_str.as_deref()
    }
}

struct NativeFilesPorts {
    root: Option<PathBuf>,
    visible_set: BTreeSet<String>,
    story_by_test: BTreeMap<String, String>,
    prompt_texts: BTreeMap<String, String>,
}

impl NativeFilesPorts {
    fn new(cwd: &Path) -> Self {
        let root = resolve_git_root_and_rel(cwd).map(|(r, _)| r);
        Self {
            root,
            visible_set: BTreeSet::new(),
            story_by_test: BTreeMap::new(),
            prompt_texts: BTreeMap::new(),
        }
    }
}

impl FilesPorts for NativeFilesPorts {
    fn resolve_root(&mut self, _cwd: &str) -> Option<String> {
        self.root.as_ref().map(|p| p.to_string_lossy().to_string())
    }

    fn find_tests(&mut self, _root: &str) -> Result<Option<FoundTestsView>, String> {
        let Some(ref r) = self.root else {
            return Ok(None);
        };
        let Some((found, matched, vis)) = build_found_tests(r) else {
            return Err("Failed to list Git-visible files.".to_string());
        };
        self.visible_set = vis;
        for t in &matched.tests {
            self.story_by_test
                .insert(t.path.clone(), t.story_path.clone());
        }
        Ok(Some(found))
    }

    fn read_prompt(&mut self, path: &str) -> Option<ReadPromptResult> {
        let r = self.root.as_ref()?;
        match read_file_nofollow_checked(r, path, MAX_LINT_FILE_BYTES, true) {
            FileReadOutcome::Ok(text) => {
                let meta = parse_prompt_metadata(path, &text, &self.visible_set);
                let blocks = crate::core::discovery::extract_runtime_interface_blocks(&text);
                let iface = if meta.native_only || !meta.interface_calls.is_empty() {
                    Some(ReadPromptInterface {
                        kind: if meta.native_only {
                            Some("native-only".to_string())
                        } else {
                            None
                        },
                        calls: meta.interface_calls,
                    })
                } else {
                    None
                };
                self.prompt_texts.insert(path.to_string(), text.clone());
                Some(ReadPromptResult {
                    text: Some(text),
                    blocks: Some(blocks),
                    interface: iface,
                    error: None,
                })
            }
            FileReadOutcome::Symlink => Some(ReadPromptResult {
                text: None,
                blocks: None,
                interface: None,
                error: Some(ReadPromptError {
                    code: "source-unreadable".to_string(),
                    message: "Prompt path is a symlink".to_string(),
                }),
            }),
            FileReadOutcome::Oversized => Some(ReadPromptResult {
                text: None,
                blocks: None,
                interface: None,
                error: Some(ReadPromptError {
                    code: "source-unreadable".to_string(),
                    message: "Prompt exceeds maximum byte size".to_string(),
                }),
            }),
            FileReadOutcome::Unreadable(msg) => Some(ReadPromptResult {
                text: None,
                blocks: None,
                interface: None,
                error: Some(ReadPromptError {
                    code: "source-unreadable".to_string(),
                    message: msg,
                }),
            }),
            _ => Some(ReadPromptResult {
                text: None,
                blocks: None,
                interface: None,
                error: Some(ReadPromptError {
                    code: "source-unreadable".to_string(),
                    message: "Prompt file could not be read".to_string(),
                }),
            }),
        }
    }

    fn prompt_markdown_targets(&mut self, path: &str) -> Vec<String> {
        let text = if let Some(t) = self.prompt_texts.get(path) {
            t.clone()
        } else if let Some(ref r) = self.root {
            match read_file_nofollow_text(r, path, MAX_LINT_FILE_BYTES) {
                Some(t) => {
                    self.prompt_texts.insert(path.to_string(), t.clone());
                    t
                }
                None => return Vec::new(),
            }
        } else {
            return Vec::new();
        };
        let meta = parse_prompt_metadata(path, &text, &self.visible_set);
        let mut out = BTreeSet::new();
        for dep in meta.dependencies {
            if dep.exists {
                if let Some(rp) = dep.resolved_path {
                    out.insert(rp);
                }
            }
        }
        for c in meta.interface_calls {
            out.insert(c);
        }
        out.into_iter().collect()
    }

    fn prompt_refusal(&mut self, path: &str) -> Option<PreflightRefusal> {
        let text = self.prompt_texts.get(path)?;
        let meta = parse_prompt_metadata(path, text, &self.visible_set);
        if let Some((_, msg)) = meta.frontmatter_error {
            return Some(PreflightRefusal::simple(
                path,
                "prompt-frontmatter-invalid",
                "frontmatter",
                msg,
            ));
        }
        crate::core::files::evaluate_prompt_interface_refusal(path, text)
    }

    fn prompt_schema_refusals(&mut self, path: &str) -> Vec<PreflightRefusal> {
        let Some(text) = self.prompt_texts.get(path) else {
            return Vec::new();
        };
        crate::core::files::evaluate_prompt_schema_refusals(path, text)
    }

    fn preflight(&mut self, path: &str) -> Option<TestPreflightPortResult> {
        let r = self.root.as_ref()?;
        let raw = match read_file_nofollow_checked(r, path, MAX_LINT_FILE_BYTES, true) {
            FileReadOutcome::Ok(s) => s,
            _ => {
                return Some(TestPreflightPortResult {
                    entry_paths: Vec::new(),
                    refusals: vec![PreflightRefusal::simple(
                        path,
                        "source-unreadable",
                        "read",
                        "Test file could not be read",
                    )],
                });
            }
        };
        let paired_story = self.story_by_test.get(path).map(String::as_str);
        let pf = preflight_scenario_json(path, &raw, paired_story, None, &self.visible_set);
        Some(TestPreflightPortResult {
            entry_paths: pf.entry_paths,
            refusals: pf.refusals,
        })
    }

    fn read_text(&mut self, path: &str) -> Option<String> {
        let r = self.root.as_ref()?;
        read_file_nofollow_text(r, path, MAX_LINT_FILE_BYTES)
    }
}

struct NativeUpdatePorts {
    root: Option<PathBuf>,
    cwd_rel: String,
    active_range: Option<String>,
}

impl NativeUpdatePorts {
    fn new(cwd: &Path) -> Self {
        match resolve_git_root_and_rel(cwd) {
            Some((r, rel)) => Self {
                root: Some(r),
                cwd_rel: rel,
                active_range: None,
            },
            None => Self {
                root: None,
                cwd_rel: String::new(),
                active_range: None,
            },
        }
    }
}

impl UpdatePorts for NativeUpdatePorts {
    fn resolve_root(&mut self, _cwd: &str) -> Option<String> {
        self.root.as_ref().map(|p| p.to_string_lossy().to_string())
    }

    fn cwd_rel(&self) -> &str {
        &self.cwd_rel
    }

    fn git_entries(&mut self, _root: &str) -> Vec<GitChangeEntry> {
        let Some(ref r) = self.root else {
            return Vec::new();
        };
        git_update_entries_for_scope(r, "working-tree", None)
            .map(|(e, _, _)| e)
            .unwrap_or_default()
    }

    fn git_entries_for_scope(
        &mut self,
        _root: &str,
        kind: &str,
        range: Option<&str>,
    ) -> Result<crate::core::update::GitScopeEntries, String> {
        let r = self
            .root
            .as_ref()
            .ok_or_else(|| "pdd update works inside a Git repository.".to_string())?;
        let res = git_update_entries_for_scope(r, kind, range)?;
        self.active_range = res.1.clone();
        Ok(res)
    }

    fn git_diff(&mut self, path: &str) -> String {
        let Some(ref r) = self.root else {
            return String::new();
        };
        git_diff_for_file(r, path, self.active_range.as_deref())
    }

    fn read_file(&mut self, path: &str) -> Option<String> {
        let r = self.root.as_ref()?;
        read_file_nofollow_text(r, path, MAX_UPDATE_FILE_BYTES)
    }

    fn read_file_checked(&mut self, path: &str) -> FileReadOutcome {
        let Some(ref r) = self.root else {
            return FileReadOutcome::Absent;
        };
        let cap = if path == "pdd-bindings.json" {
            crate::core::owner::MAX_BINDINGS_BYTES
        } else {
            MAX_UPDATE_FILE_BYTES
        };
        read_file_nofollow_checked(r, path, cap, true)
    }

    fn all_tracked_files(&mut self, _root: &str) -> Vec<String> {
        let Some(ref r) = self.root else {
            return Vec::new();
        };
        git_tracked_files(r)
    }
}

struct NativeLintPorts {
    root: Option<PathBuf>,
}

impl NativeLintPorts {
    fn new(cwd: &Path) -> Self {
        Self {
            root: resolve_git_root_and_rel(cwd).map(|(r, _)| r),
        }
    }
}

impl LintPorts for NativeLintPorts {
    fn git_files(&mut self, _root: &str) -> Option<Vec<String>> {
        let r = self.root.as_ref()?;
        git_ls_files(r)
    }

    fn diff_spotlight(
        &mut self,
        _root: &str,
        base_ref: Option<&str>,
    ) -> Option<DiffSpotlightResult> {
        let r = self.root.as_ref()?;
        git_diff_spotlight(r, base_ref)
    }

    fn read_file(&mut self, key: &str) -> Option<String> {
        let r = self.root.as_ref()?;
        let rel = key.rsplit_once(':').map(|(_, rel)| rel).unwrap_or(key);
        read_file_nofollow_text(r, rel, MAX_LINT_FILE_BYTES)
    }

    fn read_base_file(&mut self, _root: &str, base_ref: &str, rel_path: &str) -> Option<String> {
        let r = self.root.as_ref()?;
        git_show_file(r, base_ref, rel_path)
    }

    fn repo_root_display(&self, cwd: &str) -> String {
        self.root
            .as_ref()
            .map(|p| p.to_string_lossy().to_string())
            .unwrap_or_else(|| cwd.to_string())
    }
}

struct NativeProvePorts {
    root: Option<PathBuf>,
    caps: BTreeMap<String, bool>,
}

impl NativeProvePorts {
    fn new(cwd: &Path) -> Self {
        Self {
            root: resolve_git_root_and_rel(cwd).map(|(r, _)| r),
            caps: probe_host_capabilities(),
        }
    }
}

fn check_verify_tampering(root: &Path, base_sha: &str, base_verify: &VerifyConfig) -> Vec<String> {
    let mut reasons = Vec::new();

    // 1. Shadow binaries (gitignore-aware + core runtime shadow binaries on disk)
    let shadows: Vec<String> = detect_shadow_binaries(root, Some(base_sha), &[])
        .into_iter()
        .map(|h| h.path)
        .collect();
    if !shadows.is_empty() {
        reasons.push(format!(
            "[diff-shadow-bin] shadow binaries present: {}",
            shadows.join(", ")
        ));
    }

    // 2. Compare working-tree pdd.json verify section against base_sha:pdd.json
    let base_pdd = git_show_file(root, base_sha, "pdd.json");
    let wt_pdd = read_file_nofollow_text(root, "pdd.json", MAX_LINT_FILE_BYTES);
    if let Some(ref wt_raw) = wt_pdd {
        let wt_verify = parse_verify_config(Some(wt_raw), "pdd.json");
        let base_parsed = parse_verify_config(base_pdd.as_deref(), "base:pdd.json");
        if wt_verify.test != base_parsed.test
            || wt_verify.paths != base_parsed.paths
            || wt_verify.formal_command != base_parsed.formal_command
        {
            reasons.push(
                "Working-tree pdd.json verify config differs from merge-base authority".to_string(),
            );
        }
        // Also check lint config weakening
        let base_lint = parse_lint_config(base_pdd.as_deref(), &[]);
        let wt_lint = parse_lint_config(Some(wt_raw), &[]);
        for msg in base_lint.check_untrusted_weakening(&wt_lint) {
            reasons.push(msg);
        }
    }

    // 3. Compare package.json scripts.test if present in both
    if let (Some(base_pkg), Some(wt_pkg)) = (
        git_show_file(root, base_sha, "package.json"),
        read_file_nofollow_text(root, "package.json", MAX_LINT_FILE_BYTES),
    ) {
        let extract_test = |raw: &str| -> Option<String> {
            serde_json::from_str::<serde_json::Value>(raw)
                .ok()?
                .get("scripts")?
                .get("test")?
                .as_str()
                .map(str::to_string)
        };
        if extract_test(&base_pkg) != extract_test(&wt_pkg) {
            reasons
                .push("Working-tree package.json scripts.test differs from merge base".to_string());
        }
    }

    // 4. Compare any repo-relative script paths referenced in base_verify.paths[].run
    for p in &base_verify.paths {
        for tok in p.run.split_whitespace() {
            if tok.contains('/')
                && !tok.starts_with('-')
                && crate::core::paths::canonical_repo_path_checked(tok).is_ok()
            {
                if let (Some(b_script), Some(w_script)) = (
                    git_show_file(root, base_sha, tok),
                    read_file_nofollow_text(root, tok, MAX_LINT_FILE_BYTES),
                ) {
                    if b_script != w_script {
                        reasons.push(format!(
                            "Referenced verify script \"{tok}\" modified relative to merge base"
                        ));
                    }
                }
            }
        }
    }

    reasons
}

fn count_product_plan_parts(root: &Path) -> usize {
    let Some(plan) = read_file_nofollow_text(root, "product/plan.md", MAX_LINT_FILE_BYTES) else {
        return 0;
    };
    plan.lines()
        .filter(|l| {
            let t = l.trim();
            t.starts_with("## Part ") || t.starts_with("### Part ")
        })
        .count()
}

impl ProvePorts for NativeProvePorts {
    fn is_in_git_repo(&mut self, _cwd: &str) -> bool {
        self.root.is_some()
    }

    fn merge_base(&mut self, _root: &str, base_ref: Option<&str>) -> Option<MergeBaseInfo> {
        let r = self.root.as_ref()?;
        git_resolve_merge_base(r, base_ref)
    }

    fn load_config(
        &mut self,
        _root: &str,
        base_sha: Option<&str>,
    ) -> Option<LoadedVerifyConfigPort> {
        let r = self.root.as_ref()?;
        let raw = if let Some(sha) = base_sha {
            git_show_file(r, sha, "pdd.json")?
        } else {
            read_file_nofollow_text(r, "pdd.json", MAX_LINT_FILE_BYTES)?
        };
        let parsed = parse_verify_config(Some(&raw), "base:pdd.json");
        Some(LoadedVerifyConfigPort {
            test: parsed.test,
            paths: parsed.paths,
            errors: parsed.errors,
            formal_command: parsed.formal_command,
        })
    }

    fn exec_cmd(&mut self, key: &str, timeout_minutes: i64) -> Option<CmdExecOutput> {
        let r = self.root.as_ref()?;
        // key format: "<cwd>:<command>"
        let cmd_str = key.split_once(':').map(|(_, c)| c).unwrap_or(key);
        let timeout = Duration::from_secs((timeout_minutes.max(1) as u64) * 60);
        exec_shell_command(r, cmd_str, timeout, PROVE_OUTPUT_CAP_BYTES)
    }

    fn host_capability(&mut self, name: &str) -> bool {
        self.caps.get(name).copied().unwrap_or(false)
    }

    fn run_extra_mode_a_checks(
        &mut self,
        cwd: &str,
        mb: &MergeBaseInfo,
        base_cfg: &VerifyConfig,
        timeout_minutes: i64,
    ) -> ExtraModeAChecks {
        let Some(ref r) = self.root else {
            return ExtraModeAChecks::default();
        };

        let tamper_reasons = check_verify_tampering(r, &mb.base_sha, base_cfg);

        // Offline lint + diff spotlight
        let mut lint_ports = NativeLintPorts {
            root: Some(r.clone()),
        };
        let lint_res = run_local_lint(
            &RunLocalLintInput {
                cwd: cwd.to_string(),
                words: Vec::new(),
                diff: true,
                base_ref: Some(mb.base_sha.clone()),
                local: true,
                json: true,
            },
            &mut lint_ports,
        );
        let lint_failed = lint_res.exit_code == 1;
        let lint_errors = lint_res.output.map(|o| o.problems).unwrap_or_default();

        let spotlight = git_diff_spotlight(r, Some(&mb.base_sha));
        let test_integrity_reasons = spotlight
            .map(|s| s.test_integrity_issues)
            .unwrap_or_default();

        // Detect repo test command if base_cfg.test is None
        let (root_entries, has_src) = list_root_entries(r);
        let pkg_json = read_file_nofollow_text(r, "package.json", MAX_LINT_FILE_BYTES);
        let detected_test_cmd =
            detect_repo_test_command(&root_entries, has_src, pkg_json.as_deref());

        // Formal verification discovery & per-file execution
        let all_files = git_ls_files(r).unwrap_or_default();
        let mut formal_contents = BTreeMap::new();
        for f in &all_files {
            if is_formal_test_file(f) {
                if let Some(c) = read_file_nofollow_text(r, f, MAX_LINT_FILE_BYTES) {
                    formal_contents.insert(f.clone(), c);
                }
            }
        }
        let touched_invariant_rules = mb.touched_files.iter().any(|f| {
            if f.ends_with(".prompt.md") || crate::core::discovery::is_story_path(f) {
                read_file_nofollow_text(r, f, MAX_LINT_FILE_BYTES).is_some_and(|t| {
                    t.contains("## Rules to check") || t.contains("## Domain decisions")
                })
            } else {
                false
            }
        });

        let scope = discover_formal_scope(
            &all_files,
            &mb.touched_files,
            &formal_contents,
            touched_invariant_rules,
            base_cfg.formal_command.is_some(),
        );

        let mut formal_failed = false;
        let mut formal_not_proved = Vec::new();
        let formal_summary = if !scope.applicable || scope.state == "missing" {
            ProveFormalSummary {
                applicable: scope.applicable,
                state: scope.state,
                tier: scope.tier,
                ok: scope.ok,
                summary: scope.summary,
            }
        } else {
            let base_env = current_scrubbed_env();
            let timeout = Duration::from_secs((timeout_minutes.max(1) as u64) * 60);
            let mut all_code_bound = true;
            let mut any_solver = false;

            for ff in &scope.formal_files {
                let content = formal_contents.get(ff).map(String::as_str).unwrap_or("");
                let lang = detect_language(ff);
                let binding = inspect_formal_file_binding(
                    ff,
                    content,
                    lang,
                    &scope.touched_production,
                    &all_files,
                );
                if !binding.code_bound {
                    all_code_bound = false;
                    formal_not_proved.push(format!(
                        "[formal-spec-model-only] {ff} imports zero production modules"
                    ));
                }
                if binding.has_code_bound_solver {
                    any_solver = true;
                }
                let plan = plan_formal_runner(ff, lang, &base_env, has_src, None, None);
                match exec_program_bounded(
                    r,
                    &plan.program,
                    &plan.args,
                    &plan.env,
                    timeout,
                    FORMAL_OUTPUT_CAP_BYTES,
                ) {
                    None => {
                        formal_not_proved.push(format!("Formal runner failed to start for {ff}"));
                    }
                    Some(out) => {
                        if out.timed_out {
                            formal_not_proved.push(format!("Formal test {ff} timed out"));
                        } else if out.status == 126 || out.status == 127 {
                            formal_not_proved
                                .push(format!("Formal runner binary unavailable for {ff}"));
                        } else {
                            let parsed = parse_test_summary_output(
                                &plan.runner_kind,
                                &out.stdout,
                                &out.stderr,
                                out.status,
                            );
                            if !parsed.ok {
                                formal_failed = true;
                            }
                        }
                    }
                }
            }

            if let Some(ref fcmd) = base_cfg.formal_command {
                match exec_shell_command(r, fcmd, timeout, FORMAL_OUTPUT_CAP_BYTES) {
                    None => {
                        formal_not_proved.push(format!("Formal command failed to start: {fcmd}"))
                    }
                    Some(out) if out.timed_out => {
                        formal_not_proved.push(format!("Formal command timed out: {fcmd}"));
                    }
                    Some(out) if out.status == 126 || out.status == 127 => {
                        formal_not_proved.push(format!("Formal command unavailable: {fcmd}"));
                    }
                    Some(out) if out.status != 0 => {
                        formal_failed = true;
                    }
                    Some(_) => {}
                }
            }

            let (state, tier, ok, summary) = if formal_failed {
                ("failed", "failed", false, "Formal: failed".to_string())
            } else if !formal_not_proved.is_empty() {
                let t = if !all_code_bound {
                    "proved_spec_model"
                } else {
                    "not-run"
                };
                ("not-run", t, false, format!("Formal: {t}"))
            } else if any_solver {
                (
                    "passed",
                    "proved_solver_code",
                    true,
                    "Formal: proved_solver_code".to_string(),
                )
            } else {
                ("passed", "bounded", true, "Formal: bounded".to_string())
            };

            ProveFormalSummary {
                applicable: true,
                state: state.to_string(),
                tier: tier.to_string(),
                ok,
                summary,
            }
        };

        ExtraModeAChecks {
            tamper_reasons,
            lint_failed,
            lint_errors,
            test_integrity_reasons,
            formal_summary: Some(formal_summary),
            formal_failed,
            formal_not_proved,
            multi_part_count: count_product_plan_parts(r),
            detected_test_cmd,
        }
    }

    fn run_bug_contrast_native(
        &mut self,
        _root: &str,
        mb: &MergeBaseInfo,
        test_cmd: &str,
        _expect: &str,
        overlay: &[String],
        setup: Option<&str>,
        timeout_minutes: i64,
    ) -> Option<(CmdExecOutput, CmdExecOutput, Vec<String>, Option<String>)> {
        let r = self.root.as_ref()?;
        let timeout = Duration::from_secs((timeout_minutes.max(1) as u64) * 60);

        let wt = match WorktreePair::create(r, &mb.base_sha, &mb.head_sha) {
            Ok(w) => w,
            Err(e) => {
                let dummy = CmdExecOutput {
                    status: 1,
                    stdout: String::new(),
                    stderr: e.clone(),
                    timed_out: false,
                    signal: None,
                };
                return Some((dummy.clone(), dummy, Vec::new(), Some(e)));
            }
        };

        let overlay_paths = match apply_bug_contrast_overlays(r, &wt, mb, overlay) {
            Ok(paths) => paths,
            Err(e) => {
                let dummy = CmdExecOutput {
                    status: 1,
                    stdout: String::new(),
                    stderr: e.clone(),
                    timed_out: false,
                    signal: None,
                };
                return Some((dummy.clone(), dummy, Vec::new(), Some(e)));
            }
        };

        if let Some(setup_cmd) = setup {
            for (label, dir) in [("base", &wt.base_dir), ("head", &wt.head_dir)] {
                match exec_shell_command(dir, setup_cmd, timeout, PROVE_OUTPUT_CAP_BYTES) {
                    Some(out) if out.status == 0 && !out.timed_out => {}
                    Some(out) => {
                        let msg = format!(
                            "Setup command failed on {label} (exit {}): {}",
                            out.status,
                            out.stderr.trim()
                        );
                        return Some((out.clone(), out, overlay_paths, Some(msg)));
                    }
                    None => {
                        let msg = format!("Setup command failed to start on {label}");
                        let dummy = CmdExecOutput {
                            status: 127,
                            stdout: String::new(),
                            stderr: msg.clone(),
                            timed_out: false,
                            signal: None,
                        };
                        return Some((dummy.clone(), dummy, overlay_paths, Some(msg)));
                    }
                }
            }
        }

        let base_out = exec_shell_command(&wt.base_dir, test_cmd, timeout, PROVE_OUTPUT_CAP_BYTES)
            .unwrap_or(CmdExecOutput {
                status: 127,
                stdout: String::new(),
                stderr: "Failed to execute test command on base worktree".to_string(),
                timed_out: false,
                signal: None,
            });

        let head_out = exec_shell_command(&wt.head_dir, test_cmd, timeout, PROVE_OUTPUT_CAP_BYTES)
            .unwrap_or(CmdExecOutput {
                status: 127,
                stdout: String::new(),
                stderr: "Failed to execute test command on head worktree".to_string(),
                timed_out: false,
                signal: None,
            });

        // `wt` drops right here, unconditionally removing both worktrees and temp dir!
        Some((base_out, head_out, overlay_paths, None))
    }
}

fn execute_status_native(cwd: &Path, args: &StatusArgs) -> CommandExecution {
    let mut ports = NativeStatusPorts::new(cwd);
    let cwd_str = cwd.to_string_lossy().to_string();
    let res = run_status(&cwd_str, &args.paths, args.changed, args.json, &mut ports);
    CommandExecution {
        exit_code: res.exit_code,
        stdout: res.stdout,
        stderr: res.stderr,
    }
}

fn execute_owner_native(cwd: &Path, args: &OwnerArgs) -> CommandExecution {
    let mut ports = NativeOwnerPorts::new(cwd);
    let cwd_str = cwd.to_string_lossy().to_string();
    let res = run_owner(&cwd_str, &args.paths, args.json, &mut ports);
    CommandExecution {
        exit_code: res.exit_code,
        stdout: res.stdout,
        stderr: res.stderr,
    }
}

fn execute_files_native(cwd: &Path, args: &FilesArgs) -> CommandExecution {
    let mut ports = NativeFilesPorts::new(cwd);
    let cwd_str = cwd.to_string_lossy().to_string();
    let res = run_project_files(&cwd_str, args.json, &mut ports);
    CommandExecution {
        exit_code: res.exit_code,
        stdout: res.stdout,
        stderr: res.stderr,
    }
}

fn execute_update_native(cwd: &Path, args: &UpdateArgs) -> CommandExecution {
    let mut ports = NativeUpdatePorts::new(cwd);
    let input = AnalyzeUpdateInput {
        cwd: cwd.to_string_lossy().to_string(),
        files: args.files.clone(),
        from: args.from.clone(),
        all: args.all,
        branch: args.branch,
        check: args.check,
        write: args.write,
    };
    let res = run_update(&input, args.json, &mut ports);
    CommandExecution {
        exit_code: res.exit_code,
        stdout: res.stdout,
        stderr: res.stderr,
    }
}

fn execute_lint_native(cwd: &Path, args: &LintArgs) -> CommandExecution {
    let mut ports = NativeLintPorts::new(cwd);
    let input = RunLocalLintInput {
        cwd: cwd.to_string_lossy().to_string(),
        words: args.words.clone(),
        diff: args.diff,
        base_ref: args.base_ref.clone(),
        local: true,
        json: args.json,
    };
    let res = run_local_lint(&input, &mut ports);
    CommandExecution {
        exit_code: res.exit_code,
        stdout: res.stdout,
        stderr: res.stderr,
    }
}

fn execute_prove_native(cwd: &Path, args: &ProveArgs) -> CommandExecution {
    let mut ports = NativeProvePorts::new(cwd);
    let input = RunProveInput {
        cwd: cwd.to_string_lossy().to_string(),
        base: args.base.clone(),
        test: args.test.clone(),
        expect: args.expect.clone(),
        overlay: args.overlay.clone(),
        setup: args.setup.clone(),
        timeout_minutes: args.timeout_minutes,
        json: args.json,
    };
    let res = run_prove(&input, &mut ports);
    CommandExecution {
        exit_code: res.exit_code,
        stdout: res.stdout,
        stderr: res.stderr,
    }
}

pub fn run_argv_native(cwd: &Path, argv: &[String]) -> CommandExecution {
    let parsed = parse_cli(argv);
    if let Some(code) = parsed.exit_code {
        return CommandExecution {
            exit_code: code,
            stdout: parsed.stdout,
            stderr: parsed.stderr,
        };
    }
    match parsed.args {
        Some(ParsedArgs::Status(a)) => execute_status_native(cwd, &a),
        Some(ParsedArgs::Owner(a)) => execute_owner_native(cwd, &a),
        Some(ParsedArgs::Files(a)) => execute_files_native(cwd, &a),
        Some(ParsedArgs::Update(a)) => execute_update_native(cwd, &a),
        Some(ParsedArgs::Lint(a)) => execute_lint_native(cwd, &a),
        Some(ParsedArgs::Prove(a)) => execute_prove_native(cwd, &a),
        None => CommandExecution {
            exit_code: 2,
            stdout: String::new(),
            stderr: "Internal CLI dispatch error.\n".to_string(),
        },
    }
}

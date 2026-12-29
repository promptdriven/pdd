// Prompt: prompts/cli/test-selection.prompt.md

pub mod affected_ci;
mod contract_cap;
pub mod contract_sections;
pub mod markdown_refs;
mod operations;
pub use operations::extract_prose_operations;
pub mod preflight;
pub mod scenario_cmds;
pub mod slice_plan;
pub mod story_plan;

pub use affected_ci::{
    is_non_code_pdd_or_doc_path, is_shared_config_manifest, plan_affected_ci_scope, AffectedCiMode,
    AffectedCiScopePlan, FALLBACK_SHARED_CONFIG_OR_UNOWNED_CODE,
};

pub use markdown_refs::{
    contract_alias_context, contract_refs_from_text, markdown_context_paths,
    parse_prompt_frontmatter, plain_prose_section_calls, prompt_prose_line_count,
    story_complexity_warning_line, PlainProseCall, PromptFrontmatter,
};
pub use preflight::{
    interface_findings, interface_schema_problems, plain_markdown_calls_problems, prompt_refusal,
    prompt_schema_refusals, valid_local_implementation,
};

use crate::prompt_meta::{interface_blocks, prose_sha256_with_blocks};
use crate::runtime_scope::RuntimeUploadPolicy;
use crate::scenario::checks::{PatchNullWarning, ScenarioRefusal};
use crate::scenario::exact_json::{
    parse_scenario_exact_json, stringify_scenario_exact_json, to_serde_value, ExactJson,
};
use crate::scenario::{compile_scenario_exact, has_acceptance_heading, V1_SCENARIO_SCHEMA};
use crate::workspace::{discovery_visible_files_with_excluded, WorkspaceError, WorkspacePolicy};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::{is_secret_path, posix_basename};
use pdd_infra::test_paths::{
    is_candidate_scenario_json_path, is_pdd_scenario_document, is_pdd_scenario_json_file,
    DEFAULT_SCENARIO_SNIFF_BYTES,
};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

pub const NO_TESTS: &str = "No tests found. The test of Story user_stories/S.md is S.json in a test or tests folder. Run `pdd help prompting` for the Story and scenario guide.";

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DiscoveredStory {
    path: String,
    title: Option<String>,
}

impl DiscoveredStory {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn title(&self) -> Option<&str> {
        self.title.as_deref()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OrphanTest {
    path: String,
    line: String,
}

impl OrphanTest {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> &str {
        &self.line
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UntestedStory {
    story: String,
    story_path: String,
    line: String,
}

impl UntestedStory {
    pub fn story(&self) -> &str {
        &self.story
    }

    pub fn story_path(&self) -> &str {
        &self.story_path
    }

    pub fn line(&self) -> &str {
        &self.line
    }
}

#[derive(Debug, Clone, Default)]
struct LoadedTestState {
    doc: Option<Value>,
    error: Option<String>,
    short_refusal: Option<ScenarioRefusal>,
    short_warnings: Vec<PatchNullWarning>,
    prompt_only_steps: Vec<String>,
    raw_line_count: usize,
    raw_had_non_v1_schema: bool,
    story_source: Option<String>,
    legacy: bool,
    documents: Option<(String, Option<String>)>,
}

#[derive(Debug, Clone)]
struct LazyTestContext {
    root: Arc<PathBuf>,
    visible_set: Arc<HashSet<String>>,
}

#[derive(Debug)]
pub struct MatchedTest {
    path: String,
    files: Vec<String>,
    story: String,
    story_path: Option<String>,
    story_paths: Vec<String>,
    problem: Option<String>,
    lazy_ctx: Option<LazyTestContext>,
    loaded: OnceLock<LoadedTestState>,
}

impl Clone for MatchedTest {
    fn clone(&self) -> Self {
        let loaded = OnceLock::new();
        if let Some(state) = self.loaded.get() {
            let _ = loaded.set(state.clone());
        }
        Self {
            path: self.path.clone(),
            files: self.files.clone(),
            story: self.story.clone(),
            story_path: self.story_path.clone(),
            story_paths: self.story_paths.clone(),
            problem: self.problem.clone(),
            lazy_ctx: self.lazy_ctx.clone(),
            loaded,
        }
    }
}

impl MatchedTest {
    fn unloaded(
        path: String,
        files: Vec<String>,
        story: String,
        story_path: Option<String>,
        story_paths: Vec<String>,
        problem: Option<String>,
        lazy_ctx: Option<LazyTestContext>,
    ) -> Self {
        Self {
            path,
            files,
            story,
            story_path,
            story_paths,
            problem,
            lazy_ctx,
            loaded: OnceLock::new(),
        }
    }

    fn cmp_by_path(&self, other: &Self) -> std::cmp::Ordering {
        self.path.cmp(&other.path)
    }

    fn matches_selection_word(&self, word: &str, dir_prefix: &str) -> bool {
        let base_no_json = posix_basename(&self.path)
            .strip_suffix(".json")
            .unwrap_or(posix_basename(&self.path));
        let prefix_match = !word.starts_with("../")
            && word != ".."
            && (self.path.starts_with(dir_prefix)
                || self.files.iter().any(|f| f.starts_with(dir_prefix))
                || self.story_paths.iter().any(|p| p.starts_with(dir_prefix))
                || self
                    .story_path
                    .as_deref()
                    .is_some_and(|p| p.starts_with(dir_prefix)));
        self.path == word
            || self.files.iter().any(|f| f == word)
            || self.story_path.as_deref() == Some(word)
            || self.story_paths.iter().any(|p| p == word)
            || self.story == word
            || word == "."
            || prefix_match
            || base_no_json == word
            || self.story_paths.iter().any(|p| story_name(p) == word)
    }

    fn loaded_state(&self) -> &LoadedTestState {
        self.loaded.get_or_init(|| {
            if let Some(ref prob) = self.problem {
                return LoadedTestState {
                    error: Some(prob.clone()),
                    ..LoadedTestState::default()
                };
            }
            let Some(ref ctx) = self.lazy_ctx else {
                return LoadedTestState::default();
            };
            load_test_state_from_disk(
                &ctx.root,
                &ctx.visible_set,
                &self.path,
                self.story_path.as_deref(),
            )
        })
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn files(&self) -> &[String] {
        &self.files
    }

    pub fn story(&self) -> &str {
        &self.story
    }

    pub fn story_path(&self) -> Option<&str> {
        self.story_path.as_deref()
    }

    pub fn story_paths(&self) -> &[String] {
        &self.story_paths
    }

    pub fn problem(&self) -> Option<&str> {
        self.problem.as_deref()
    }

    pub fn doc(&self) -> Option<&Value> {
        self.loaded_state().doc.as_ref()
    }

    pub fn error(&self) -> Option<&str> {
        if let Some(ref prob) = self.problem {
            return Some(prob.as_str());
        }
        self.loaded_state().error.as_deref()
    }

    pub fn short_refusal(&self) -> Option<&ScenarioRefusal> {
        if self.problem.is_some() {
            return None;
        }
        self.loaded_state().short_refusal.as_ref()
    }

    pub fn short_warnings(&self) -> &[PatchNullWarning] {
        if self.problem.is_some() {
            return &[];
        }
        &self.loaded_state().short_warnings
    }

    pub fn prompt_only_steps(&self) -> &[String] {
        if self.problem.is_some() {
            return &[];
        }
        &self.loaded_state().prompt_only_steps
    }

    pub fn raw_line_count(&self) -> usize {
        if self.problem.is_some() {
            return 0;
        }
        self.loaded_state().raw_line_count
    }

    pub fn raw_had_non_v1_schema(&self) -> bool {
        if self.problem.is_some() {
            return false;
        }
        self.loaded_state().raw_had_non_v1_schema
    }

    pub fn story_source(&self) -> Option<&str> {
        if self.problem.is_some() {
            return None;
        }
        self.loaded_state().story_source.as_deref()
    }
}

#[derive(Debug, Clone)]
pub struct StreamedTestInspection {
    patch_warnings: Vec<PatchNullWarning>,
    prompt_only_steps: Vec<String>,
    legacy: bool,
    documents: Option<(String, Option<String>)>,
    entry_paths: Vec<String>,
    refusals: Vec<PreflightProblem>,
    warnings: Vec<String>,
    coverage: Option<preflight::StoryCoverage>,
}

impl StreamedTestInspection {
    pub fn entry_paths(&self) -> &[String] {
        &self.entry_paths
    }

    pub fn refusals(&self) -> &[PreflightProblem] {
        &self.refusals
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }

    pub fn patch_warnings(&self) -> &[PatchNullWarning] {
        &self.patch_warnings
    }

    pub fn prompt_only_steps(&self) -> &[String] {
        &self.prompt_only_steps
    }

    pub fn coverage(&self) -> Option<&preflight::StoryCoverage> {
        self.coverage.as_ref()
    }
}

#[derive(Debug, Clone)]
pub struct MatchTestsResult {
    tests: Vec<MatchedTest>,
    untested: Vec<UntestedStory>,
    orphans: Vec<OrphanTest>,
}

impl MatchTestsResult {
    pub fn tests(&self) -> &[MatchedTest] {
        &self.tests
    }

    pub fn untested(&self) -> &[UntestedStory] {
        &self.untested
    }

    pub fn orphans(&self) -> &[OrphanTest] {
        &self.orphans
    }
}

#[derive(Debug, Clone)]
pub struct DiscoveredProject {
    root: PathBuf,
    visible: Vec<String>,
    visible_set: Arc<HashSet<String>>,
    discovery_visible: Vec<String>,
    workspace: WorkspacePolicy,
    stories: Vec<DiscoveredStory>,
    story_texts: Arc<HashMap<String, Arc<str>>>,
    tests: Vec<MatchedTest>,
    untested: Vec<UntestedStory>,
    orphans: Vec<OrphanTest>,
    warnings: Vec<String>,
}

impl DiscoveredProject {
    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn visible(&self) -> &[String] {
        &self.visible
    }

    pub fn visible_set(&self) -> &HashSet<String> {
        &self.visible_set
    }

    pub fn discovery_visible(&self) -> &[String] {
        &self.discovery_visible
    }

    pub fn workspace(&self) -> &WorkspacePolicy {
        &self.workspace
    }

    pub fn stories(&self) -> &[DiscoveredStory] {
        &self.stories
    }

    #[allow(dead_code)]
    pub(crate) fn story_texts(&self) -> &HashMap<String, Arc<str>> {
        &self.story_texts
    }

    pub fn tests(&self) -> &[MatchedTest] {
        &self.tests
    }

    pub fn untested(&self) -> &[UntestedStory] {
        &self.untested
    }

    pub fn orphans(&self) -> &[OrphanTest] {
        &self.orphans
    }

    /// Lint checks orphan scenarios so it can explain why discovery cannot run them.
    pub fn lint_orphan_tests(&self) -> Vec<MatchedTest> {
        self.orphans
            .iter()
            .map(|orphan| {
                MatchedTest::unloaded(
                    orphan.path().to_owned(),
                    vec![orphan.path().to_owned()],
                    String::new(),
                    None,
                    Vec::new(),
                    None,
                    None,
                )
            })
            .collect()
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }

    /// Parse/validate one matched test into a local temporary state, extract its
    /// `entry_paths`, `refusals`, and `warnings`, and drop the JSON DOM immediately
    /// without retaining it on `MatchedTest`.
    pub fn inspect_test_streaming(&self, test: &MatchedTest) -> StreamedTestInspection {
        let mut file_cache: HashMap<String, Option<Arc<str>>> = self
            .story_texts
            .iter()
            .map(|(k, v)| (k.clone(), Some(Arc::clone(v))))
            .collect();
        let mut preflight_cache = preflight::PreflightCache::default();
        self.inspect_test_streaming_with_cache(
            test,
            &mut file_cache,
            &mut preflight_cache,
            false,
            true,
        )
    }

    pub(crate) fn inspect_test_streaming_with_cache(
        &self,
        test: &MatchedTest,
        file_cache: &mut HashMap<String, Option<Arc<str>>>,
        preflight_cache: &mut preflight::PreflightCache,
        retain_documents: bool,
        local_lint: bool,
    ) -> StreamedTestInspection {
        let mut entry_paths = Vec::new();
        let mut warnings = Vec::new();
        if let Some(prob) = test.problem() {
            let refusals = vec![PreflightProblem::new(
                test.path(),
                "invalid-document",
                "scenario",
                prob,
            )
            .with_hint(
                "Fix the named test file, make it readable, or keep one file for the Story.",
            )];
            return StreamedTestInspection {
                patch_warnings: Vec::new(),
                prompt_only_steps: Vec::new(),
                legacy: false,
                documents: None,
                entry_paths,
                refusals,
                warnings,
                coverage: None,
            };
        }
        let state = load_test_state_from_disk_cached(
            &self.root,
            &self.visible_set,
            test.path(),
            test.story_path(),
            Some(file_cache),
            retain_documents,
        );
        for w in &state.short_warnings {
            warnings.push(w.message().to_string());
        }
        if let Some(doc_val) = state.doc.as_ref() {
            if let Some(doc) = doc_val.as_object() {
                if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
                    for step in steps {
                        if let Some(ep) = step
                            .as_object()
                            .and_then(|s| s.get("entry_path"))
                            .and_then(Value::as_str)
                        {
                            entry_paths.push(ep.to_string());
                        }
                    }
                }
                if let Some(eps) = doc.get("entry_paths").and_then(Value::as_array) {
                    for ep in eps.iter().filter_map(Value::as_str) {
                        entry_paths.push(ep.to_string());
                    }
                }
            }
        }

        let outcome = preflight::preflight_test_doc(
            &self.root,
            &self.visible_set,
            &self.workspace,
            test.path(),
            test.story_path(),
            state.doc.as_ref(),
            state.raw_line_count,
            state.error.as_deref(),
            state.short_refusal.as_ref(),
            true,
            local_lint,
            preflight_cache,
            file_cache,
        );
        let refusals = outcome.refusals;
        warnings.extend(outcome.warnings);
        // `state` (and its parsed/compiled JSON DOM) is dropped immediately here.
        StreamedTestInspection {
            patch_warnings: state.short_warnings,
            prompt_only_steps: state.prompt_only_steps,
            legacy: state.legacy,
            documents: state.documents,
            entry_paths,
            refusals,
            warnings,
            coverage: outcome.coverage,
        }
    }
}

#[derive(Debug, Clone)]
pub struct SelectionResult {
    selected: Vec<MatchedTest>,
    unknown: Vec<String>,
    untested: Vec<String>,
}

impl SelectionResult {
    pub fn selected(&self) -> &[MatchedTest] {
        &self.selected
    }

    pub fn unknown(&self) -> &[String] {
        &self.unknown
    }

    pub fn untested(&self) -> &[String] {
        &self.untested
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PreflightProblem {
    path: String,
    code: String,
    section: String,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    hint: Option<Box<str>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    step: Option<u32>,
}

impl PreflightProblem {
    pub fn new(
        path: impl Into<String>,
        code: impl Into<String>,
        section: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            path: path.into(),
            code: code.into(),
            section: section.into(),
            message: message.into(),
            hint: None,
            step: None,
        }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into().into_boxed_str());
        self
    }

    pub fn with_step(mut self, step: usize) -> Self {
        self.step = u32::try_from(step).ok();
        self
    }

    pub fn with_path(mut self, path: impl Into<String>) -> Self {
        self.path = path.into();
        self
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn section(&self) -> &str {
        &self.section
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn hint(&self) -> Option<&str> {
        self.hint.as_deref()
    }

    pub fn step(&self) -> Option<usize> {
        self.step.map(|n| n as usize)
    }

    pub fn dedup_key(&self) -> (String, String, String, String) {
        (
            self.path.clone(),
            self.code.clone(),
            self.section.clone(),
            self.message.clone(),
        )
    }
}

#[derive(Debug, Clone)]
pub struct PromptRead {
    path: String,
    text: String,
    block_count: usize,
    interface_obj: Option<serde_json::Map<String, Value>>,
    raw_interface_json: Option<String>,
    prose_sha256: Option<String>,
    frontmatter: bool,
    frontmatter_error: Option<&'static str>,
    native_only: bool,
    references: Vec<String>,
    error: Option<String>,
    refusal: Option<PreflightProblem>,
}

impl PromptRead {
    pub(crate) fn entry_missing(path: &str) -> Self {
        Self {
            path: path.to_string(),
            text: String::new(),
            block_count: 0,
            interface_obj: None,
            raw_interface_json: None,
            prose_sha256: None,
            frontmatter: false,
            frontmatter_error: None,
            native_only: false,
            references: Vec::new(),
            error: Some("entry-missing".to_string()),
            refusal: None,
        }
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn block_count(&self) -> usize {
        self.block_count
    }

    pub fn interface_obj(&self) -> Option<&serde_json::Map<String, Value>> {
        self.interface_obj.as_ref()
    }

    pub fn raw_interface_json(&self) -> Option<&str> {
        self.raw_interface_json.as_deref()
    }

    pub fn prose_sha256(&self) -> Option<&str> {
        self.prose_sha256.as_deref()
    }

    pub fn is_frontmatter(&self) -> bool {
        self.frontmatter
    }

    pub fn frontmatter_error(&self) -> Option<&'static str> {
        self.frontmatter_error
    }

    pub fn native_only(&self) -> bool {
        self.native_only
    }

    pub fn references(&self) -> &[String] {
        &self.references
    }

    pub fn error(&self) -> Option<&str> {
        self.error.as_deref()
    }

    pub fn refusal(&self) -> Option<&PreflightProblem> {
        self.refusal.as_ref()
    }
}

fn story_name(path: &str) -> &str {
    let base = posix_basename(path);
    base.strip_suffix(".md").unwrap_or(base)
}

fn path_folders(path: &str) -> Vec<&str> {
    let parts: Vec<&str> = path.split('/').collect();
    if parts.len() <= 1 {
        Vec::new()
    } else {
        parts[..parts.len() - 1].to_vec()
    }
}

pub fn is_story_path(path: &str) -> bool {
    if !path.ends_with(".md") {
        return false;
    }
    let folders = path_folders(path);
    if !folders.contains(&"user_stories") {
        return false;
    }
    let base_lower = posix_basename(path).to_ascii_lowercase();
    base_lower != "plan.md" && base_lower != "readme.md"
}

pub fn has_acceptance(text: &str) -> bool {
    has_acceptance_heading(text)
}

pub fn is_test_folder_json(path: &str) -> bool {
    is_candidate_scenario_json_path(path, false)
}

fn listed(items: &[String]) -> String {
    if items.len() < 3 {
        items.join(" and ")
    } else {
        format!(
            "{} and {}",
            items[..items.len() - 1].join(", "),
            items.last().expect("non-empty")
        )
    }
}

pub fn expected_test_path(story_path: &str) -> String {
    let parts = path_folders(story_path);
    let idx = parts
        .iter()
        .rposition(|&p| p == "user_stories")
        .unwrap_or(0);
    let mut prefix: Vec<&str> = parts[..idx].to_vec();
    prefix.push("tests");
    let fname = format!("{}.json", story_name(story_path));
    prefix.push(&fname);
    prefix.join("/")
}

fn owner_names(name: &str, names: &HashSet<String>) -> Vec<String> {
    let mut fits = Vec::new();
    if names.contains(name) {
        fits.push(name.to_string());
    }
    let mut end = name.len();
    while let Some(dot) = name[..end].rfind('.') {
        if dot == 0 {
            break;
        }
        let candidate = &name[..dot];
        if names.contains(candidate) {
            fits.push(candidate.to_string());
        }
        end = dot;
    }
    fits
}

pub fn match_tests(story_paths: &[String], files: &[String]) -> MatchTestsResult {
    match_tests_with_root(story_paths, files, None)
}

pub fn match_tests_with_root(
    story_paths: &[String],
    files: &[String],
    root: Option<&Path>,
) -> MatchTestsResult {
    match_tests_with_ctx(story_paths, files, root, None, false)
}

pub fn match_tests_for_lint(story_paths: &[String], files: &[String]) -> MatchTestsResult {
    match_tests_with_ctx(story_paths, files, None, None, true)
}

/// Find Story and scenario references that would resolve if excluded files were present.
pub fn sparse_story_dependencies(
    project: &DiscoveredProject,
    exclusions: &BTreeSet<String>,
    selected: impl Fn(&str) -> bool,
) -> BTreeSet<(String, String)> {
    if exclusions.is_empty() {
        return BTreeSet::new();
    }
    let excluded: Vec<String> = exclusions
        .iter()
        .filter(|path| !is_secret_path(path) && project.workspace.allows(path))
        .cloned()
        .collect();
    let excluded_set: HashSet<&str> = excluded.iter().map(String::as_str).collect();
    let mut visible = project.visible_set.as_ref().clone();
    visible.extend(excluded.iter().cloned());
    let selected_stories: Vec<String> = project
        .stories
        .iter()
        .filter(|story| selected(story.path()))
        .map(|story| story.path.clone())
        .collect();
    let selected_scenarios: Vec<String> = project
        .discovery_visible
        .iter()
        .filter(|path| is_candidate_scenario_json_path(path, true) && selected(path))
        .cloned()
        .collect();
    let mut gaps = BTreeSet::new();
    for story in &selected_stories {
        if let Some(text) = project.story_texts.get(story) {
            gaps.extend(
                crate::prompt_meta::extract_relative_markdown_links(text, story)
                    .iter()
                    .filter(|link| !link.is_image())
                    .filter_map(|link| {
                        let target = markdown_refs::resolve_context_path(
                            link.raw_target(),
                            story,
                            &visible,
                        )?;
                        (link.in_dependencies()
                            || target.ends_with(".prompt.md")
                            || target.ends_with(".ui.svg")
                            || crate::graph::facts::is_contract_doc_path(&target)
                            || crate::graph::facts::is_lintable_story_path(&target)
                            || is_candidate_scenario_json_path(&target, true))
                        .then_some(target)
                    })
                    .chain(sparse_uses_targets(text, story, &visible))
                    .filter(|target| excluded_set.contains(target.as_str()))
                    .map(|target| (story.clone(), target)),
            );
        }
    }
    let excluded_stories: Vec<String> = excluded
        .iter()
        .filter(|path| crate::graph::facts::is_lintable_story_path(path))
        .cloned()
        .collect();
    for test in match_tests_for_lint(&selected_stories, &excluded).tests() {
        gaps.extend(test.story_paths().iter().flat_map(|story| {
            test.files()
                .iter()
                .map(|path| (story.clone(), path.clone()))
        }));
    }
    let excluded_story_matches = match_tests_for_lint(&excluded_stories, &selected_scenarios);
    for test in excluded_story_matches.tests() {
        for path in test.files() {
            if is_pdd_scenario_json_file(&project.root, path, DEFAULT_SCENARIO_SNIFF_BYTES) {
                gaps.extend(
                    test.story_paths()
                        .iter()
                        .map(|story| (path.clone(), story.clone())),
                );
            }
        }
    }
    for scenario in selected_scenarios {
        let Some(doc) = read_text_file(&project.root, &scenario)
            .ok()
            .and_then(|text| serde_json::from_str::<Value>(&text).ok())
            .filter(is_pdd_scenario_document)
        else {
            continue;
        };
        let mut refs = crate::graph::facts::scenario_prompt_refs(&doc);
        if let Some(story) = doc["story_path"].as_str() {
            refs.push(story.strip_prefix("./").unwrap_or(story).to_owned());
        }
        gaps.extend(refs.into_iter().filter_map(|target| {
            excluded_set
                .contains(target.as_str())
                .then(|| (scenario.clone(), target))
        }));
    }
    gaps
}

pub fn sparse_uses_targets(text: &str, source: &str, visible: &HashSet<String>) -> Vec<String> {
    let prose = markdown_refs::mask_markdown_prose(text);
    text.lines()
        .zip(prose.lines())
        .filter(|(_, masked)| {
            masked
                .trim_start()
                .trim_start_matches("- ")
                .starts_with("Uses:")
        })
        .flat_map(|(line, _)| {
            let (_, targets) = line.split_once("Uses:").expect("matched Uses line");
            targets.trim().split(',').map(str::trim)
        })
        .filter_map(|target| {
            markdown_refs::resolve_context_path(target.trim_matches('`'), source, visible)
        })
        .collect()
}

fn match_tests_with_ctx(
    story_paths: &[String],
    files: &[String],
    root: Option<&Path>,
    lazy_ctx: Option<&LazyTestContext>,
    lint: bool,
) -> MatchTestsResult {
    type StoryGroup = (Vec<String>, BTreeMap<String, Vec<String>>);
    let mut groups: BTreeMap<String, StoryGroup> = BTreeMap::new();
    let mut names: HashSet<String> = HashSet::new();
    let unique_stories: BTreeSet<String> = story_paths.iter().cloned().collect();
    for path in unique_stories {
        let name = story_name(&path).to_string();
        names.insert(name.clone());
        groups.entry(name).or_default().0.push(path);
    }

    let mut tests: Vec<MatchedTest> = Vec::new();
    let mut untested: Vec<UntestedStory> = Vec::new();
    let mut orphans: Vec<OrphanTest> = Vec::new();
    let mut claimed: HashSet<String> = HashSet::new();

    let unique_files: BTreeSet<String> = files.iter().cloned().collect();
    for path in unique_files {
        if !is_candidate_scenario_json_path(&path, lint) {
            continue;
        }
        let raw_base = posix_basename(&path);
        let base = pdd_infra::path::strip_suffix_ascii_ci(raw_base, ".json")
            .unwrap_or(raw_base)
            .to_string();
        let owners = owner_names(&base, &names);
        if owners.is_empty() {
            let is_orphan = match root {
                Some(repo_root) => {
                    is_pdd_scenario_json_file(repo_root, &path, DEFAULT_SCENARIO_SNIFF_BYTES)
                }
                None => true,
            };
            if is_orphan {
                orphans.push(OrphanTest {
                    line: format!("{path} matches no Story (user_stories/**/{base}.md)."),
                    path,
                });
            }
            continue;
        }
        if owners.len() > 1 {
            let mut stories: Vec<String> = owners
                .iter()
                .flat_map(|n| groups.get(n).map(|(s, _)| s.clone()).unwrap_or_default())
                .collect();
            stories.sort();
            for n in &owners {
                claimed.insert(n.clone());
            }
            let prob = format!(
                "{path} matches {} Stories: {}. Rename one.",
                stories.len(),
                listed(&stories)
            );
            tests.push(MatchedTest::unloaded(
                path.clone(),
                vec![path],
                base.to_string(),
                None,
                stories,
                Some(prob),
                lazy_ctx.cloned(),
            ));
            continue;
        }
        let owner = &owners[0];
        if let Some((_, by_name)) = groups.get_mut(owner) {
            by_name.entry(base.to_string()).or_default().push(path);
        }
    }

    for (story, (stories, by_name)) in groups {
        if by_name.is_empty() {
            if !claimed.contains(&story) {
                for story_path in stories {
                    let expected = expected_test_path(&story_path);
                    untested.push(UntestedStory {
                        line: format!(
                            "{story_path} has no test: expected {expected} (or {story}.json in any test or tests folder)."
                        ),
                        story: story.clone(),
                        story_path,
                    });
                }
            }
            continue;
        }
        if stories.len() > 1 {
            let mut found: Vec<String> = by_name.into_values().flatten().collect();
            found.sort();
            let verb = if found.len() > 1 { "match" } else { "matches" };
            let prob = format!(
                "{} {verb} {} Stories: {}. Rename one.",
                listed(&found),
                stories.len(),
                listed(&stories)
            );
            tests.push(MatchedTest::unloaded(
                found[0].clone(),
                found,
                story.clone(),
                None,
                stories,
                Some(prob),
                lazy_ctx.cloned(),
            ));
            continue;
        }
        for (base, found) in by_name {
            let prob = if found.len() > 1 {
                Some(format!(
                    "{} has {} files named {base}.json: {}. Keep one.",
                    stories[0],
                    found.len(),
                    listed(&found)
                ))
            } else {
                None
            };
            tests.push(MatchedTest::unloaded(
                found[0].clone(),
                found,
                story.clone(),
                Some(stories[0].clone()),
                stories.clone(),
                prob,
                lazy_ctx.cloned(),
            ));
        }
    }

    tests.sort_by(MatchedTest::cmp_by_path);
    untested.sort_by(|a, b| a.story_path.cmp(&b.story_path));
    orphans.sort_by(|a, b| a.path.cmp(&b.path));
    MatchTestsResult {
        tests,
        untested,
        orphans,
    }
}

pub fn orphan_summary(orphans: &[OrphanTest]) -> String {
    if orphans.len() == 1 {
        format!("Warning: {}", orphans[0].line)
    } else {
        format!(
            "Warning: {} JSON files in test folders match no Story (the tests of user_stories/**/S.md are S.json and S.<variant>.json). pdd test --files lists them.",
            orphans.len()
        )
    }
}

pub fn select_tests(found: &DiscoveredProject, words: &[String]) -> SelectionResult {
    if words.is_empty() {
        return SelectionResult {
            selected: found.tests.clone(),
            unknown: Vec::new(),
            untested: Vec::new(),
        };
    }
    let mut selected_indices: HashSet<usize> = HashSet::new();
    let mut unknown = Vec::new();
    let mut untested = Vec::new();

    for raw in words {
        let word = raw.strip_prefix("./").unwrap_or(raw);
        let dir_prefix = format!("{}/", word.trim_end_matches('/'));
        let mut hit_any = false;
        for (idx, test) in found.tests.iter().enumerate() {
            if test.matches_selection_word(word, &dir_prefix) {
                selected_indices.insert(idx);
                hit_any = true;
            }
        }
        if !hit_any {
            let missing: Vec<&UntestedStory> = found
                .untested
                .iter()
                .filter(|item| item.story_path == word || item.story == word)
                .collect();
            if !missing.is_empty() {
                for m in missing {
                    untested.push(m.line.clone());
                }
            } else {
                unknown.push(raw.clone());
            }
        }
    }

    let selected: Vec<MatchedTest> = found
        .tests
        .iter()
        .enumerate()
        .filter(|(idx, _)| selected_indices.contains(idx))
        .map(|(_, t)| t.clone())
        .collect();
    SelectionResult {
        selected,
        unknown,
        untested,
    }
}

pub(crate) fn read_text_file(root: &Path, rel_path: &str) -> Result<String, String> {
    match read_regular_bytes(root, rel_path, DEFAULT_MAX_FILE_BYTES, false) {
        ReadStatus::Ok(bytes) => {
            if bytes.contains(&0) {
                return Err(format!("{rel_path}: binary file is not readable as UTF-8."));
            }
            String::from_utf8(bytes).map_err(|_| format!("{rel_path}: file is not valid UTF-8."))
        }
        ReadStatus::Missing => Err(format!("{rel_path}: file not found.")),
        ReadStatus::Symlink => Err(format!("{rel_path}: symlinks are not allowed.")),
        ReadStatus::NonFile => Err(format!("{rel_path}: not a regular file.")),
        ReadStatus::TooLarge => Err(format!("{rel_path}: file exceeds size limit.")),
        ReadStatus::IoError(msg) => Err(format!("{rel_path}: {msg}")),
    }
}

fn extract_story_title(text: &str) -> Option<String> {
    // Match runtime-preflight.mjs::titleOf (`text.split('\n')` + `.trim()`):
    // strips CRLF trailing `\r` while keeping bare classic CR bytes verbatim.
    let cleaned = text.strip_prefix('\u{feff}').unwrap_or(text);
    let line = cleaned.split('\n').find(|l| l.starts_with("# "))?;
    let trimmed = line[2..].trim();
    (!trimmed.is_empty()).then(|| trimmed.to_string())
}

pub fn count_text_lines(text: &str) -> usize {
    let trimmed = text
        .strip_suffix("\r\n")
        .or_else(|| text.strip_suffix('\n'))
        .unwrap_or(text);
    if trimmed.is_empty() {
        0
    } else {
        trimmed.split('\n').count()
    }
}

fn load_test_state_from_disk(
    root: &Path,
    visible_set: &HashSet<String>,
    test_path: &str,
    default_story_path: Option<&str>,
) -> LoadedTestState {
    load_test_state_from_disk_cached(
        root,
        visible_set,
        test_path,
        default_story_path,
        None,
        false,
    )
}

fn load_test_state_from_disk_cached(
    root: &Path,
    visible_set: &HashSet<String>,
    test_path: &str,
    default_story_path: Option<&str>,
    file_cache: Option<&mut HashMap<String, Option<Arc<str>>>>,
    retain_documents: bool,
) -> LoadedTestState {
    let raw_text = match read_text_file(root, test_path) {
        Ok(t) => t,
        Err(err) => {
            return LoadedTestState {
                error: Some(err),
                ..LoadedTestState::default()
            };
        }
    };
    let raw_line_count = count_text_lines(&raw_text);
    let parsed = match parse_scenario_exact_json(&raw_text) {
        Ok(doc) => doc,
        Err(err) => {
            return LoadedTestState {
                error: Some(format!("{test_path}: invalid JSON: {err}")),
                raw_line_count,
                ..LoadedTestState::default()
            };
        }
    };
    let raw_had_non_v1_schema = parsed
        .get("schema_version")
        .is_some_and(|schema| schema.as_str() != Some(V1_SCENARIO_SCHEMA));
    let target_story_path = parsed
        .get("story_path")
        .and_then(ExactJson::as_str)
        .filter(|s| !s.is_empty())
        .or(default_story_path);
    let story_source = target_story_path.and_then(|path| {
        if !visible_set.contains(path) {
            return None;
        }
        if let Some(cache) = file_cache {
            if let Some(cached) = cache.get(path) {
                return cached.as_deref().map(String::from);
            }
            let loaded = read_text_file(root, path).ok();
            cache.insert(path.to_string(), loaded.as_deref().map(Arc::from));
            loaded
        } else {
            read_text_file(root, path).ok()
        }
    });
    let legacy =
        crate::scenario::legacy_criteria(&to_serde_value(&parsed), story_source.as_deref());
    let compiled_out = compile_scenario_exact(
        &parsed,
        test_path,
        default_story_path,
        story_source.as_deref(),
        raw_text.contains('$'),
    );
    let compiled = compiled_out.doc;
    let changed = compiled_out.changed;
    let prompt_only_steps = compiled_out.prompt_only_steps;
    let mut refusal = compiled_out.refusal;
    let warnings = compiled_out.warnings;
    let doc = to_serde_value(&compiled);
    if let Some(source) = story_source.as_deref().filter(|_| refusal.is_none()) {
        refusal =
            preflight::detect_story_criterion_mismatch(&doc, default_story_path, source, test_path)
                .map(|mismatch| {
                    ScenarioRefusal::new(
                        mismatch.code(),
                        mismatch.section(),
                        mismatch.message(),
                        None,
                        mismatch.step(),
                    )
                });
        if refusal.is_none() && legacy && parsed.get("criteria").is_some() {
            use crate::scenario::criteria::{
                classify_explicit_criteria_binding, CriteriaBindingClassification,
            };
            if let CriteriaBindingClassification::StaleContentId { criterion_id, .. } =
                classify_explicit_criteria_binding(&doc, target_story_path, Some(source), true)
            {
                let message = format!("Criterion {criterion_id:?} has a stale content-bound ID.");
                refusal = Some(ScenarioRefusal::new(
                    "story-criterion-mismatch",
                    "criteria",
                    message,
                    None,
                    None,
                ));
            }
        }
    }
    let error = refusal
        .as_ref()
        .map(|problem| format!("{test_path}: {}: {}", problem.section(), problem.message()));
    let documents = retain_documents.then(|| {
        let compiled_text = error.is_none().then(|| {
            if changed {
                format!("{}\n", stringify_scenario_exact_json(&compiled, Some(2)))
            } else {
                raw_text.clone()
            }
        });
        (raw_text, compiled_text)
    });
    LoadedTestState {
        doc: Some(doc),
        error,
        short_refusal: refusal,
        short_warnings: warnings,
        prompt_only_steps,
        raw_line_count,
        raw_had_non_v1_schema,
        story_source,
        legacy,
        documents,
    }
}

pub fn discover_project(
    root: &Path,
    exclude_fixture_projects: bool,
) -> Result<DiscoveredProject, WorkspaceError> {
    discover_project_with_files(root, None, exclude_fixture_projects)
}

pub fn discover_project_with_runtime_policy(
    root: &Path,
    exclude_fixture_projects: bool,
    runtime_policy: &RuntimeUploadPolicy,
) -> Result<DiscoveredProject, WorkspaceError> {
    discover_project_with_files_and_runtime_policy(
        root,
        None,
        exclude_fixture_projects,
        runtime_policy,
    )
}

pub fn discover_project_with_files_and_runtime_policy(
    root: &Path,
    files: Option<&[String]>,
    exclude_fixture_projects: bool,
    runtime_policy: &RuntimeUploadPolicy,
) -> Result<DiscoveredProject, WorkspaceError> {
    discover_project_with_mode_and_policy(
        root,
        files,
        exclude_fixture_projects,
        false,
        Some(runtime_policy),
    )
}

pub fn discover_project_with_files(
    root: &Path,
    files: Option<&[String]>,
    exclude_fixture_projects: bool,
) -> Result<DiscoveredProject, WorkspaceError> {
    discover_project_with_mode_and_policy(root, files, exclude_fixture_projects, false, None)
}

pub fn discover_project_for_lint(
    root: &Path,
    files: &[String],
    exclude_fixture_projects: bool,
) -> Result<DiscoveredProject, WorkspaceError> {
    discover_project_with_mode_and_policy(root, Some(files), exclude_fixture_projects, true, None)
}

fn discover_project_with_mode_and_policy(
    root: &Path,
    files: Option<&[String]>,
    exclude_fixture_projects: bool,
    lint: bool,
    runtime_policy: Option<&RuntimeUploadPolicy>,
) -> Result<DiscoveredProject, WorkspaceError> {
    let (visible, mut discovery_visible, excluded_fixtures, mut workspace) =
        discovery_visible_files_with_excluded(root, files, exclude_fixture_projects)?;
    if let Some(rp) = runtime_policy.filter(|p| p.is_configured()) {
        discovery_visible.retain(|p| rp.allows(p));
        workspace = rp.scoped_workspace_policy(&visible, &workspace);
    }
    let visible_set = Arc::new(visible.iter().cloned().collect::<HashSet<String>>());
    let root_arc = Arc::new(root.to_path_buf());

    let mut all_story_files = Vec::new();
    let mut stories = Vec::new();
    let mut story_texts: HashMap<String, Arc<str>> = HashMap::new();
    let mut named_stories: HashSet<String> = HashSet::new();
    let mut story_warnings = Vec::new();

    for path in &discovery_visible {
        let is_story = if lint {
            crate::graph::facts::is_lintable_story_path(path)
        } else {
            is_story_path(path)
        };
        if !is_story {
            continue;
        }
        all_story_files.push(path.clone());
        match read_text_file(root, path) {
            Ok(text) => {
                if has_acceptance(&text) {
                    stories.push(DiscoveredStory {
                        path: path.clone(),
                        title: extract_story_title(&text),
                    });
                    named_stories.insert(path.clone());
                }
                story_texts.insert(path.clone(), Arc::from(text));
            }
            Err(err) => {
                story_warnings.push(format!("Warning: {path}: discovery unavailable ({err})."));
            }
        }
    }

    // Attach lazy context at construction — do NOT eagerly open, parse, or compile scenario JSON DOMs.
    let lazy_ctx = LazyTestContext {
        root: root_arc,
        visible_set: Arc::clone(&visible_set),
    };
    let matched = match_tests_with_ctx(
        &all_story_files,
        &discovery_visible,
        Some(root),
        Some(&lazy_ctx),
        lint,
    );
    let untested: Vec<UntestedStory> = matched
        .untested
        .into_iter()
        .filter(|u| named_stories.contains(&u.story_path))
        .collect();

    let mut warnings = Vec::new();
    for proj in &excluded_fixtures {
        warnings.push(format!("Warning: skipped nested fixture project {proj}."));
    }
    warnings.extend(story_warnings);
    for t in &matched.tests {
        if let Some(ref prob) = t.problem {
            warnings.push(format!("Warning: {prob}"));
        }
    }
    for u in &untested {
        warnings.push(format!("Warning: {}", u.line));
    }
    if !matched.orphans.is_empty() {
        warnings.push(orphan_summary(&matched.orphans));
    }

    let tests = matched.tests;

    Ok(DiscoveredProject {
        root: root.to_path_buf(),
        visible,
        visible_set,
        discovery_visible,
        workspace,
        stories,
        story_texts: Arc::new(story_texts),
        tests,
        untested,
        orphans: matched.orphans,
        warnings,
    })
}

pub fn prompt_markdown_targets(
    text: &str,
    prompt_path: &str,
    visible_set: &HashSet<String>,
) -> Vec<String> {
    markdown_context_paths(text, prompt_path, visible_set)
        .into_iter()
        .filter(|resolved| resolved != prompt_path && resolved.ends_with(".prompt.md"))
        .collect()
}

pub fn read_prompt(
    root: &Path,
    visible_set: &HashSet<String>,
    path: &str,
    workspace: &WorkspacePolicy,
) -> Result<PromptRead, PreflightProblem> {
    if let Err(ws_err) = workspace.require_path(path, "Source", &[], "prompt") {
        return Err(PreflightProblem::new(
            path,
            ws_err.code(),
            "source",
            ws_err.message(),
        ));
    }
    if !visible_set.contains(path) {
        return Err(PreflightProblem::new(
            path,
            "source-missing",
            "source",
            format!("{path} is not a Git-visible file."),
        ));
    }
    let text = read_text_file(root, path)
        .map_err(|msg| PreflightProblem::new(path, "source-missing", "source", msg))?;
    let blocks = interface_blocks(&text);
    let frontmatter = parse_prompt_frontmatter(&text);
    let references: Vec<String> = Vec::new();

    let has_interface_frontmatter = frontmatter.has_frontmatter
        && (frontmatter.error.is_some()
            || frontmatter.kind.as_deref() == Some("native-only")
            || frontmatter.reason.is_some()
            || !frontmatter.owns.is_empty());
    if has_interface_frontmatter {
        if !blocks.is_empty() {
            let refusal = PreflightProblem::new(
                path,
                "pdd-two-interfaces",
                "interface",
                format!("{path} has more than one Runtime interface declaration. Keep one."),
            );
            return Ok(PromptRead {
                path: path.to_string(),
                text,
                block_count: blocks.len(),
                interface_obj: None,
                raw_interface_json: None,
                prose_sha256: None,
                frontmatter: true,
                frontmatter_error: None,
                native_only: false,
                references,
                error: Some("pdd-two-interfaces".to_string()),
                refusal: Some(refusal),
            });
        }
        let actual_prose = prose_sha256_with_blocks(&text, &blocks);
        let mut obj = serde_json::Map::new();
        if let Some(ref k) = frontmatter.kind {
            obj.insert("kind".to_string(), Value::String(k.clone()));
        }
        if let Some(ref r) = frontmatter.reason {
            obj.insert("reason".to_string(), Value::String(r.clone()));
        }
        if let Some(err_code) = frontmatter.error {
            let msg = if err_code == "native-reason-missing" {
                format!("{path} /reason must state in plain words why the effect cannot be faked.")
            } else {
                format!("{path} frontmatter must declare only kind: native-only, reason, optional owns, or kind: screen with optional terminal: true|false. Card preferences use prompt_svg: true|false.")
            };
            let refusal = PreflightProblem::new(path, err_code, "interface", msg);
            return Ok(PromptRead {
                path: path.to_string(),
                text,
                block_count: 0,
                interface_obj: Some(obj),
                raw_interface_json: None,
                prose_sha256: Some(actual_prose),
                frontmatter: true,
                frontmatter_error: Some(err_code),
                native_only: frontmatter.kind.as_deref() == Some("native-only"),
                references,
                error: Some(err_code.to_string()),
                refusal: Some(refusal),
            });
        }
        return Ok(PromptRead {
            path: path.to_string(),
            text,
            block_count: 0,
            interface_obj: Some(obj),
            raw_interface_json: None,
            prose_sha256: Some(actual_prose),
            frontmatter: true,
            frontmatter_error: None,
            native_only: true,
            references,
            error: None,
            refusal: None,
        });
    }

    if blocks.is_empty() {
        return Ok(PromptRead {
            path: path.to_string(),
            text,
            block_count: 0,
            interface_obj: None,
            raw_interface_json: None,
            prose_sha256: None,
            frontmatter: false,
            frontmatter_error: None,
            native_only: false,
            references,
            error: Some("interface-missing".to_string()),
            refusal: None,
        });
    }
    if blocks.len() > 1 {
        let refusal = PreflightProblem::new(
            path,
            "pdd-two-interfaces",
            "interface",
            format!("{path} has more than one Runtime interface declaration. Keep one."),
        );
        return Ok(PromptRead {
            path: path.to_string(),
            text,
            block_count: blocks.len(),
            interface_obj: None,
            raw_interface_json: None,
            prose_sha256: None,
            frontmatter: false,
            frontmatter_error: None,
            native_only: false,
            references,
            error: Some("pdd-two-interfaces".to_string()),
            refusal: Some(refusal),
        });
    }

    let blk = blocks[0];
    let raw_json = text[blk.json_start()..blk.json_end()].to_string();
    let parsed: Value = match serde_json::from_str(&raw_json) {
        Ok(v) => v,
        Err(_err) => {
            let refusal = PreflightProblem::new(
                path,
                "invalid-json",
                "interface",
                format!("The Runtime interface of {path} is not valid JSON."),
            );
            return Ok(PromptRead {
                path: path.to_string(),
                text,
                block_count: 1,
                interface_obj: None,
                raw_interface_json: Some(raw_json),
                prose_sha256: None,
                frontmatter: false,
                frontmatter_error: None,
                native_only: false,
                references,
                error: Some("invalid-json".to_string()),
                refusal: Some(refusal),
            });
        }
    };
    let Some(obj) = parsed.as_object().cloned() else {
        let refusal = PreflightProblem::new(
            path,
            "invalid-json",
            "interface",
            format!("The Runtime interface of {path} is not valid JSON."),
        );
        return Ok(PromptRead {
            path: path.to_string(),
            text,
            block_count: 1,
            interface_obj: None,
            raw_interface_json: Some(raw_json),
            prose_sha256: None,
            frontmatter: false,
            frontmatter_error: None,
            native_only: false,
            references,
            error: Some("invalid-json".to_string()),
            refusal: Some(refusal),
        });
    };

    let native_only = obj.get("kind").and_then(Value::as_str) == Some("native-only");
    let actual_sha = prose_sha256_with_blocks(&text, &blocks);
    let mut refusal = None;
    let mut error = None;
    if let Some(expected_sha) = obj.get("prose_sha256").and_then(Value::as_str) {
        if expected_sha != actual_sha {
            let status = obj.get("status").and_then(Value::as_str).unwrap_or("");
            error = Some("interface-stale".to_string());
            let (msg, hint) = if status == "draft" {
                (
                    format!("{path} has a prose_sha256 that is not current."),
                    format!("pdd: {path} is a draft whose prose_sha256 is not current."),
                )
            } else {
                (
                    format!("{path} changed after its interface was approved."),
                    "pdd: the text changed after approval: update the prompt and ask the person to approve it again.".to_string(),
                )
            };
            refusal = Some(
                PreflightProblem::new(path, "interface-stale", "interface", msg).with_hint(hint),
            );
        }
    }

    Ok(PromptRead {
        path: path.to_string(),
        text,
        block_count: 1,
        interface_obj: Some(obj),
        raw_interface_json: Some(raw_json),
        prose_sha256: Some(actual_sha),
        frontmatter: false,
        frontmatter_error: None,
        native_only,
        references,
        error,
        refusal,
    })
}

pub fn preflight_test_problems(
    found: &DiscoveredProject,
    test: &MatchedTest,
) -> (Vec<PreflightProblem>, Vec<String>) {
    preflight_test_problems_with_options(found, test, true, false)
}

pub fn preflight_test_problems_with_options(
    found: &DiscoveredProject,
    test: &MatchedTest,
    allow_missing_interfaces: bool,
    local_lint: bool,
) -> (Vec<PreflightProblem>, Vec<String>) {
    let outcome = preflight_test_with_cache(
        found,
        test,
        allow_missing_interfaces,
        local_lint,
        &mut preflight::PreflightCache::default(),
    );
    (outcome.refusals, outcome.warnings)
}

pub fn contract_cap_refusals(
    found: &DiscoveredProject,
    test: &MatchedTest,
    cache: &mut preflight::PreflightCache,
) -> Vec<PreflightProblem> {
    preflight_test_with_cache(found, test, true, false, cache)
        .refusals
        .into_iter()
        .filter(|problem| problem.code() == contract_cap::CONTRACT_CAP_REFUSAL)
        .collect()
}

pub fn preflight_test_with_cache(
    found: &DiscoveredProject,
    test: &MatchedTest,
    allow_missing_interfaces: bool,
    local_lint: bool,
    cache: &mut preflight::PreflightCache,
) -> preflight::TestPreflightOutcome {
    let mut file_cache: HashMap<String, Option<Arc<str>>> = found
        .story_texts
        .iter()
        .map(|(k, v)| (k.clone(), Some(Arc::clone(v))))
        .collect();
    let state = test.loaded_state();
    preflight::preflight_test_doc(
        &found.root,
        &found.visible_set,
        &found.workspace,
        test.path(),
        test.story_path(),
        state.doc.as_ref(),
        state.raw_line_count,
        test.error(),
        test.short_refusal(),
        allow_missing_interfaces,
        local_lint,
        cache,
        &mut file_cache,
    )
}

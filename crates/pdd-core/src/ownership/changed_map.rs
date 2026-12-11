// Prompt: prompts/cli/changed-map.prompt.md

use super::is_blocked_secret_path;
pub use crate::ownership::git_diff::{extract_diff_summary, ChangedSymbol, DiffStats, DiffSummary};
use crate::ownership::git_diff::{
    git_all_entries, git_branch_entries, git_range_entries, git_unified_diff, git_working_entries,
    is_pdd_internal_path, parse_from_range, resolve_branch_base, split_diff_by_file,
    summarize_whole_file, GitEntry,
};
use crate::ownership::{
    find_owners, header_entries, header_hash_state, is_test_owned_path, is_test_prompt_path,
    normalize_candidate_rel, prompt_claims, prompt_header_hash,
};
use crate::workspace::{is_valid_allowed_path, WorkspacePolicy};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus};
use pdd_infra::git::{git_files, git_root};
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::{is_canonical_repo_path, sanitize_one_line};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_FILE_BYTES: usize = 10 * 1024 * 1024;
pub const BINDINGS_FILE_LIMIT: usize = super::PROMPT_BINDINGS_LIMIT;
const MAX_CONFIG_BYTES: usize = 65_536;
const BINARY_PROBE_BYTES: usize = 8_192;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ChangedScope {
    kind: String,
    range: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    widened_from: Option<String>,
    files: Vec<String>,
}

impl ChangedScope {
    pub fn kind(&self) -> &str {
        &self.kind
    }

    pub fn range(&self) -> Option<&str> {
        self.range.as_deref()
    }

    pub fn widened_from(&self) -> Option<&str> {
        self.widened_from.as_deref()
    }

    pub fn files(&self) -> &[String] {
        &self.files
    }

    pub(crate) fn with_widened_from(mut self, from: &str) -> Self {
        self.widened_from = Some(from.to_string());
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ChangedPromptGroup {
    prompt: String,
    status: String,
    prompt_changed: bool,
    prompt_sha256: Option<String>,
    owner_certain: bool,
    modules: Vec<String>,
    diff_stats: DiffStats,
    changed_symbols: Vec<ChangedSymbol>,
}

impl ChangedPromptGroup {
    pub fn prompt(&self) -> &str {
        &self.prompt
    }

    pub fn status(&self) -> &str {
        &self.status
    }

    pub fn prompt_changed(&self) -> bool {
        self.prompt_changed
    }

    pub fn prompt_sha256(&self) -> Option<&str> {
        self.prompt_sha256.as_deref()
    }

    pub fn owner_certain(&self) -> bool {
        self.owner_certain
    }

    pub fn modules(&self) -> &[String] {
        &self.modules
    }

    pub fn diff_stats(&self) -> &DiffStats {
        &self.diff_stats
    }

    pub fn changed_symbols(&self) -> &[ChangedSymbol] {
        &self.changed_symbols
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ChangedModuleRow {
    path: String,
    owner: String,
    owners: Vec<String>,
    source: Option<String>,
    certain: bool,
    status: String,
    prompt_sha256: Option<String>,
    header_state: Option<String>,
    diff_stats: DiffStats,
    changed_symbols: Vec<ChangedSymbol>,
    deleted: bool,
    renamed_from: Option<String>,
    note: String,
}

impl ChangedModuleRow {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn owner(&self) -> &str {
        &self.owner
    }

    pub fn owners(&self) -> &[String] {
        &self.owners
    }

    pub fn is_certain(&self) -> bool {
        self.certain
    }

    pub fn status(&self) -> &str {
        &self.status
    }

    pub fn source(&self) -> Option<&str> {
        self.source.as_deref()
    }

    pub fn header_state(&self) -> Option<&str> {
        self.header_state.as_deref()
    }

    pub fn diff_stats(&self) -> &DiffStats {
        &self.diff_stats
    }

    pub fn changed_symbols(&self) -> &[ChangedSymbol] {
        &self.changed_symbols
    }

    pub fn renamed_from(&self) -> Option<&str> {
        self.renamed_from.as_deref()
    }

    pub fn note(&self) -> &str {
        &self.note
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UnownedRow {
    path: String,
    reason: String,
}

impl UnownedRow {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn reason(&self) -> &str {
        &self.reason
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ChangedMapReport {
    schema_version: &'static str,
    ok: bool,
    scope: ChangedScope,
    prompts: Vec<ChangedPromptGroup>,
    modules: Vec<ChangedModuleRow>,
    unowned: Vec<UnownedRow>,
}

impl ChangedMapReport {
    pub fn scope(&self) -> &ChangedScope {
        &self.scope
    }

    pub fn prompts(&self) -> &[ChangedPromptGroup] {
        &self.prompts
    }

    pub fn modules(&self) -> &[ChangedModuleRow] {
        &self.modules
    }

    pub fn unowned(&self) -> &[UnownedRow] {
        &self.unowned
    }
}

#[derive(Debug, Clone)]
pub struct ChangedMapResult {
    ok: bool,
    exit_code: i32,
    error: Option<String>,
    root: Option<PathBuf>,
    report: Option<ChangedMapReport>,
}

impl ChangedMapResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn error(&self) -> Option<&str> {
        self.error.as_deref()
    }

    pub fn root(&self) -> Option<&Path> {
        self.root.as_deref()
    }

    pub fn report(&self) -> Option<&ChangedMapReport> {
        self.report.as_ref()
    }
}

#[derive(Debug, Clone)]
pub struct ChangedMapRequest<'a> {
    pub cwd: &'a Path,
    pub files: &'a [String],
    pub from: Option<&'a str>,
    pub all: bool,
    pub branch: bool,
}

struct Stop(i32, String);

impl From<(i32, String)> for Stop {
    fn from((code, msg): (i32, String)) -> Self {
        Self(code, msg)
    }
}

fn is_canonical_changed_path(value: &str) -> bool {
    !value.starts_with('-') && is_canonical_repo_path(value)
}

struct BindingEntry {
    module: String,
    prompt: Option<String>,
}

fn validate_bindings(root: &Path) -> Result<Option<Vec<BindingEntry>>, Stop> {
    match read_regular_bytes(root, "pdd-bindings.json", BINDINGS_FILE_LIMIT, false) {
        ReadStatus::Missing => Ok(None),
        ReadStatus::Symlink => Err(Stop(
            2,
            "Symlinks are not allowed: pdd-bindings.json.".to_string(),
        )),
        ReadStatus::Ok(bytes) if !bytes.contains(&0) => {
            let text = String::from_utf8_lossy(&bytes);
            let doc: Value = serde_json::from_str(&text).map_err(|_| {
                Stop(
                    2,
                    "pdd-bindings.json is malformed or unreadable; fix it before continuing."
                        .to_string(),
                )
            })?;
            let Some(obj) = doc.as_object() else {
                return Err(Stop(
                    2,
                    "pdd-bindings.json is malformed or unreadable; fix it before continuing."
                        .to_string(),
                ));
            };
            if obj.get("schema_version").and_then(Value::as_str) != Some("pdd.bindings.v1") {
                return Err(Stop(
                    2,
                    "pdd-bindings.json is malformed or unreadable; fix it before continuing."
                        .to_string(),
                ));
            }
            let Some(modules) = obj.get("modules").and_then(Value::as_array) else {
                return Err(Stop(
                    2,
                    "pdd-bindings.json is malformed or unreadable; fix it before continuing."
                        .to_string(),
                ));
            };
            let mut out = Vec::new();
            for item in modules {
                if let Some(m) = item.as_object() {
                    if let Some(mod_path) = m.get("module").and_then(Value::as_str) {
                        out.push(BindingEntry {
                            module: mod_path.to_string(),
                            prompt: m.get("prompt").and_then(Value::as_str).map(String::from),
                        });
                    }
                }
            }
            Ok(Some(out))
        }
        _ => Err(Stop(
            2,
            "pdd-bindings.json is malformed or unreadable; fix it before continuing.".to_string(),
        )),
    }
}

fn load_workspace_policy_soft(root: &Path) -> Result<WorkspacePolicy, Stop> {
    match read_regular_bytes(root, "pdd-workspace.json", MAX_CONFIG_BYTES, false) {
        ReadStatus::Missing => Ok(WorkspacePolicy::unconfigured()),
        ReadStatus::Symlink => Err(Stop(
            2,
            "Symlinks are not allowed: pdd-workspace.json.".to_string(),
        )),
        ReadStatus::Ok(bytes) if !bytes.contains(&0) => {
            if let Ok(Value::Object(obj)) =
                serde_json::from_str::<Value>(&String::from_utf8_lossy(&bytes))
            {
                if let Some(arr) = obj.get("allowed_paths").and_then(Value::as_array) {
                    let mut paths = Vec::new();
                    let mut all_valid = true;
                    for item in arr {
                        if let Some(s) = item.as_str() {
                            if is_valid_allowed_path(s) {
                                paths.push(s.to_string());
                                continue;
                            }
                        }
                        all_valid = false;
                        break;
                    }
                    if all_valid {
                        return Ok(WorkspacePolicy::from_allowed(paths));
                    }
                }
            }
            Ok(WorkspacePolicy::unconfigured())
        }
        _ => Ok(WorkspacePolicy::unconfigured()),
    }
}

fn load_ignore_matchers(root: &Path) -> Result<Vec<GlobMatcher>, Stop> {
    match read_regular_bytes(root, "pdd.json", MAX_CONFIG_BYTES, false) {
        ReadStatus::Missing => Ok(Vec::new()),
        ReadStatus::Symlink => Err(Stop(2, "Symlinks are not allowed: pdd.json.".to_string())),
        ReadStatus::Ok(bytes) if !bytes.contains(&0) => {
            let Ok(Value::Object(obj)) =
                serde_json::from_str::<Value>(&String::from_utf8_lossy(&bytes))
            else {
                return Ok(Vec::new());
            };
            let mut raw_globs = Vec::new();
            for arr in [
                obj.get("ignore").and_then(Value::as_array),
                obj.get("workspace")
                    .and_then(Value::as_object)
                    .and_then(|w| w.get("ignore"))
                    .and_then(Value::as_array),
                obj.get("update")
                    .and_then(Value::as_object)
                    .and_then(|u| u.get("ignore"))
                    .and_then(Value::as_array),
            ]
            .into_iter()
            .flatten()
            {
                for v in arr {
                    if let Some(s) = v.as_str() {
                        let t = s.trim();
                        if !t.is_empty() {
                            raw_globs.push(t.to_string());
                        }
                    }
                }
            }
            Ok(raw_globs
                .into_iter()
                .filter_map(|g| compile_glob_matcher(&g))
                .collect())
        }
        _ => Ok(Vec::new()),
    }
}

fn is_container_file(path: &str) -> bool {
    let base = path.rsplit('/').next().unwrap_or(path);
    let Some(suffix) = base
        .strip_prefix("Dockerfile")
        .or_else(|| base.strip_prefix("Containerfile"))
    else {
        return false;
    };
    if suffix.is_empty() {
        return true;
    }
    let Some(ext) = suffix.strip_prefix('.') else {
        return false;
    };
    !matches!(
        ext,
        "mjs"
            | "cjs"
            | "js"
            | "ts"
            | "tsx"
            | "jsx"
            | "py"
            | "go"
            | "rs"
            | "rb"
            | "java"
            | "kt"
            | "cs"
            | "swift"
            | "c"
            | "cc"
            | "cpp"
            | "h"
            | "hpp"
            | "php"
            | "sh"
    )
}

fn is_fixture_example_dir(path: &str) -> bool {
    static FIXTURE_DIR: OnceLock<Regex> = OnceLock::new();
    let fxd = FIXTURE_DIR
        .get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:fixtures|examples)/").expect("valid"));
    fxd.is_match(path)
}

fn is_non_candidate_path(path: &str) -> bool {
    static NON_CAND_DIR: OnceLock<Regex> = OnceLock::new();
    static DOT_SEG: OnceLock<Regex> = OnceLock::new();
    static CONFIG_FILE: OnceLock<Regex> = OnceLock::new();
    static ROOT_META: OnceLock<Regex> = OnceLock::new();
    static NON_CAND_EXT: OnceLock<Regex> = OnceLock::new();

    if !is_canonical_changed_path(path)
        || path.ends_with(".prompt.md")
        || is_pdd_internal_path(path)
        || is_test_owned_path(path)
        || is_container_file(path)
    {
        return true;
    }
    let ncd = NON_CAND_DIR.get_or_init(|| {
        Regex::new(r"(?i)^(?:user_stories|docs?|prompts|\.github|\.pdd)/").expect("valid")
    });
    let dot = DOT_SEG.get_or_init(|| Regex::new(r"(?:^|/)\.[^/]+(?:/|$)").expect("valid"));
    let cfg = CONFIG_FILE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:package[^/]*\.json|npm-shrinkwrap\.json|pnpm-lock\.yaml|yarn\.lock|bun\.lockb?|pdd[^/]*\.json|tsconfig[^/]*\.json|jsconfig\.json|Makefile|GNUmakefile|Procfile|Justfile|Vagrantfile|Rakefile|Gemfile(?:\.lock)?|Cargo\.lock|poetry\.lock|uv\.lock|go\.(?:mod|sum)|pyproject\.toml|requirements[^/]*\.txt|CODEOWNERS|AGENTS\.md|CLAUDE\.md|(?:eslint|prettier|vitest|jest|vite|webpack|rollup|babel|postcss|tailwind|next|nuxt|svelte|astro|playwright|tsup|esbuild)\.config\.[^/]+)$").expect("valid")
    });
    let rmeta = ROOT_META.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:LICENSE|LICENCE|NOTICE|AUTHORS|README|CHANGELOG)$")
            .expect("valid")
    });
    let ext = NON_CAND_EXT.get_or_init(|| {
        Regex::new(r"(?i)\.(?:mdx?|rst|txt|json|jsonl|ndjson|ya?ml|toml|ini|cfg|conf|lock|lockb|sum|csv|tsv|xml|svg|png|jpe?g|gif|webp|ico|pdf|woff2?|ttf|eot|map)$").expect("valid")
    });
    ncd.is_match(path)
        || is_fixture_example_dir(path)
        || dot.is_match(path)
        || cfg.is_match(path)
        || rmeta.is_match(path)
        || ext.is_match(path)
}

fn is_non_prompt_owned_path(
    path: &str,
    workspace_policy: &WorkspacePolicy,
    ignore_matchers: &[GlobMatcher],
) -> bool {
    is_non_candidate_path(path)
        || !workspace_policy.allows(path)
        || ignore_matchers.iter().any(|m| m.matches(path))
}

fn read_text_or_stop(
    root: &Path,
    cache: &mut HashMap<String, Vec<u8>>,
    rel: &str,
    missing_code: i32,
    missing_msg: &str,
    allow_missing: bool,
) -> Result<Option<String>, Stop> {
    if !cache.contains_key(rel) {
        match read_regular_bytes(root, rel, MAX_FILE_BYTES, false) {
            ReadStatus::Ok(bytes) => {
                cache.insert(rel.to_string(), bytes);
            }
            ReadStatus::Symlink => {
                return Err(Stop(2, format!("Symlinks are not allowed: {rel}.")));
            }
            ReadStatus::TooLarge => {
                return Err(Stop(
                    missing_code,
                    format!("File exceeds 10 MiB limit: {rel}."),
                ));
            }
            _ => {
                if allow_missing {
                    return Ok(None);
                }
                return Err(Stop(missing_code, missing_msg.to_string()));
            }
        }
    }
    let bytes = cache.get(rel).expect("inserted");
    if bytes.contains(&0) {
        return Err(Stop(2, format!("Binary file is not supported: {rel}.")));
    }
    Ok(Some(String::from_utf8_lossy(bytes).into_owned()))
}

pub fn analyze_changed_map(req: ChangedMapRequest<'_>) -> ChangedMapResult {
    match analyze_changed_map_inner(req) {
        Ok((root, report)) => ChangedMapResult {
            ok: true,
            exit_code: 0,
            error: None,
            root: Some(root),
            report: Some(report),
        },
        Err(Stop(code, msg)) => ChangedMapResult {
            ok: false,
            exit_code: code,
            error: Some(msg),
            root: None,
            report: None,
        },
    }
}

fn analyze_changed_map_inner(
    req: ChangedMapRequest<'_>,
) -> Result<(PathBuf, ChangedMapReport), Stop> {
    let scope_flags = usize::from(!req.files.is_empty())
        + usize::from(req.from.is_some())
        + usize::from(req.all)
        + usize::from(req.branch);
    if scope_flags > 1 {
        if !req.files.is_empty() && req.from.is_some() && !req.all && !req.branch {
            return Err(Stop(
                2,
                "Specify either file paths or --from RANGE, not both.".to_string(),
            ));
        }
        return Err(Stop(
            2,
            "Specify at most one scope: file paths, --from RANGE, --branch, or --all.".to_string(),
        ));
    }

    let normalized_range = match req.from {
        Some(raw) => Some(parse_from_range(raw)?),
        None => None,
    };
    let root = git_root(req.cwd)
        .ok_or_else(|| Stop(2, "This command works inside a Git repository.".to_string()))?;

    let mut scope_kind = if !req.files.is_empty() {
        "files"
    } else if normalized_range.is_some() {
        "from"
    } else if req.all {
        "all"
    } else if req.branch {
        "branch"
    } else {
        "working-tree"
    };
    let mut scope_range = normalized_range.clone();
    let mut diff_target_range = normalized_range;
    let mut widened_from: Option<String> = None;

    let safe_visible: Vec<String> = git_files(&root)
        .unwrap_or_default()
        .into_iter()
        .filter(|p| !is_blocked_secret_path(p))
        .collect();
    let bindings_doc = validate_bindings(&root)?;
    let bound_modules: HashSet<String> = bindings_doc
        .as_ref()
        .map(|list| list.iter().map(|b| b.module.clone()).collect())
        .unwrap_or_default();
    let workspace_policy = load_workspace_policy_soft(&root)?;
    let ignore_matchers = load_ignore_matchers(&root)?;

    let mut code_bytes_map: HashMap<String, Vec<u8>> = HashMap::new();
    let mut unowned_map: BTreeMap<String, UnownedRow> = BTreeMap::new();
    let mut touched_map: BTreeMap<String, GitEntry> = BTreeMap::new();
    let mut files_working_by_path: Option<HashMap<String, GitEntry>> = None;

    let files_entry_for = |working: Option<&HashMap<String, GitEntry>>,
                           rel: &str,
                           deleted: bool|
     -> Result<GitEntry, Stop> {
        if deleted {
            return Ok(GitEntry::new(
                rel.to_string(),
                'D',
                None,
                true,
                false,
                false,
            ));
        }
        let Some(work) = working.and_then(|m| m.get(rel)) else {
            return Ok(GitEntry::new(
                rel.to_string(),
                'M',
                None,
                false,
                false,
                false,
            ));
        };
        if let Some(rf) = work.renamed_from() {
            if !is_canonical_changed_path(rf) || is_blocked_secret_path(rf) {
                return Err(Stop(
                    2,
                    format!(
                        "Invalid or secret renamed path: {}.",
                        sanitize_one_line(rf, 200)
                    ),
                ));
            }
        }
        Ok(GitEntry::new(
            rel.to_string(),
            if work.deleted() { 'M' } else { work.status() },
            work.renamed_from().map(str::to_string),
            false,
            work.untracked(),
            false,
        ))
    };

    if scope_kind == "files" {
        let real_cwd = fs::canonicalize(req.cwd).unwrap_or_else(|_| root.clone());
        let mut resolved = Vec::new();
        for typed in req.files {
            if typed.trim().is_empty() {
                return Err(Stop(2, "Invalid empty file path.".to_string()));
            }
            if typed.starts_with('-') {
                return Err(Stop(
                    2,
                    format!(
                        "Invalid file path (leading '-' is not allowed): {}.",
                        sanitize_one_line(typed, 200)
                    ),
                ));
            }
            if typed.bytes().any(|b| b <= 0x1f || b == 0x7f || b == b'\\') {
                return Err(Stop(
                    2,
                    format!("Invalid file path: {}.", sanitize_one_line(typed, 200)),
                ));
            }
            if typed.split('/').any(|s| s == "..") {
                return Err(Stop(
                    2,
                    format!(
                        "Path traversal is not allowed: {}.",
                        sanitize_one_line(typed, 200)
                    ),
                ));
            }
            let rel = normalize_candidate_rel(&root, &real_cwd.join(typed))
                .filter(|r| is_canonical_changed_path(r))
                .ok_or_else(|| {
                    Stop(
                        2,
                        format!(
                            "{} is not a file path inside this repository.",
                            sanitize_one_line(typed, 200)
                        ),
                    )
                })?;
            if is_blocked_secret_path(&rel) {
                return Err(Stop(
                    2,
                    format!("Secret-looking path is not allowed: {rel}."),
                ));
            }
            match read_regular_bytes(&root, &rel, MAX_FILE_BYTES, false) {
                ReadStatus::Ok(bytes) => {
                    if bytes.contains(&0) {
                        return Err(Stop(2, format!("Binary file is not supported: {rel}.")));
                    }
                    code_bytes_map.insert(rel.clone(), bytes);
                    resolved.push(rel);
                }
                ReadStatus::Missing => return Err(Stop(2, format!("Missing file: {rel}."))),
                ReadStatus::Symlink => {
                    return Err(Stop(2, format!("Symlinks are not allowed: {rel}.")));
                }
                ReadStatus::NonFile => {
                    return Err(Stop(2, format!("Not a regular file: {rel}.")));
                }
                ReadStatus::TooLarge => {
                    return Err(Stop(2, format!("File exceeds 10 MiB limit: {rel}.")));
                }
                ReadStatus::IoError(msg) => {
                    return Err(Stop(2, format!("Could not read {rel}: {msg}.")));
                }
            }
        }
        let working_entries = git_working_entries(&root).map_err(|(c, m)| Stop(c, m))?;
        let work_map: HashMap<String, GitEntry> = working_entries
            .into_iter()
            .map(|e| (e.path().to_string(), e))
            .collect();
        files_working_by_path = Some(work_map);
        for rel in resolved {
            let entry = files_entry_for(files_working_by_path.as_ref(), &rel, false)?;
            touched_map.insert(rel, entry);
        }
    } else {
        let mut raw_entries = if scope_kind == "from" {
            git_range_entries(&root, scope_range.as_deref().unwrap_or(""))?
        } else if scope_kind == "all" {
            git_all_entries(&root, &safe_visible)?
        } else if scope_kind == "branch" {
            let (base_sha, head_sha) = resolve_branch_base(&root);
            let entries = git_branch_entries(&root, base_sha.as_deref())?;
            if let (Some(base), Some(head)) = (base_sha, head_sha) {
                if base != head {
                    scope_range = Some(format!("{base}..HEAD"));
                    diff_target_range = Some(base);
                }
            }
            entries
        } else {
            let mut entries = git_working_entries(&root)?;
            if !entries.iter().any(|e| !is_pdd_internal_path(e.path())) {
                let (base_sha, head_sha) = resolve_branch_base(&root);
                if let (Some(base), Some(head)) = (base_sha, head_sha) {
                    if base != head {
                        let branch_entries = git_branch_entries(&root, Some(&base))?;
                        if branch_entries
                            .iter()
                            .any(|e| !is_pdd_internal_path(e.path()))
                        {
                            entries = branch_entries;
                            scope_kind = "branch";
                            widened_from = Some("working-tree".to_string());
                            scope_range = Some(format!("{base}..HEAD"));
                            diff_target_range = Some(base);
                        }
                    }
                }
            }
            entries
        };

        for mut raw in raw_entries.drain(..) {
            let raw_path = raw.path().to_string();
            if is_pdd_internal_path(&raw_path) {
                continue;
            }
            if !is_canonical_changed_path(&raw_path) {
                if scope_kind == "all" {
                    continue;
                }
                return Err(Stop(
                    2,
                    format!(
                        "Invalid touched path: {}.",
                        sanitize_one_line(&raw_path, 200)
                    ),
                ));
            }
            if is_blocked_secret_path(&raw_path) {
                if scope_kind == "all" {
                    continue;
                }
                return Err(Stop(
                    2,
                    format!("Secret-looking path is not allowed: {raw_path}."),
                ));
            }
            if let Some(rf) = raw.renamed_from() {
                if !is_canonical_changed_path(rf) || is_blocked_secret_path(rf) {
                    return Err(Stop(
                        2,
                        format!(
                            "Invalid or secret renamed path: {}.",
                            sanitize_one_line(rf, 200)
                        ),
                    ));
                }
            }
            if raw.deleted() {
                touched_map.insert(raw_path, raw);
                continue;
            }
            match read_regular_bytes(&root, &raw_path, BINARY_PROBE_BYTES, true) {
                ReadStatus::Missing => {
                    raw.set_deleted(true);
                    touched_map.insert(raw_path, raw);
                }
                ReadStatus::Symlink => {
                    if scope_kind == "all" && !bound_modules.contains(&raw_path) {
                        if !is_non_prompt_owned_path(&raw_path, &workspace_policy, &ignore_matchers)
                        {
                            unowned_map.insert(
                                raw_path.clone(),
                                UnownedRow {
                                    path: raw_path,
                                    reason: "symlink (skipped)".to_string(),
                                },
                            );
                        }
                        continue;
                    }
                    return Err(Stop(2, format!("Symlinks are not allowed: {raw_path}.")));
                }
                ReadStatus::NonFile => {
                    if bound_modules.contains(&raw_path) {
                        return Err(Stop(2, format!("Not a regular file: {raw_path}.")));
                    }
                    if !is_non_prompt_owned_path(&raw_path, &workspace_policy, &ignore_matchers) {
                        unowned_map.insert(
                            raw_path.clone(),
                            UnownedRow {
                                path: raw_path,
                                reason: "non-regular entry (skipped)".to_string(),
                            },
                        );
                    }
                }
                ReadStatus::Ok(_) | ReadStatus::TooLarge => {
                    raw.set_deleted(false);
                    touched_map.insert(raw_path, raw);
                }
                ReadStatus::IoError(msg) => {
                    return Err(Stop(2, format!("Could not read {raw_path}: {msg}.")));
                }
            }
        }
    }

    let touched_entries: Vec<GitEntry> = touched_map.values().cloned().collect();
    let scope = ChangedScope {
        kind: scope_kind.to_string(),
        range: scope_range,
        widened_from,
        files: touched_entries
            .iter()
            .map(|e| e.path().to_string())
            .collect(),
    };

    let has_bindings = bindings_doc.as_ref().is_some_and(|b| !b.is_empty());
    let should_audit_bindings = has_bindings
        && (scope_kind == "all"
            || (scope_kind != "files" && touched_map.contains_key("pdd-bindings.json")));

    if touched_entries.is_empty() && unowned_map.is_empty() && !should_audit_bindings {
        return Ok((
            root,
            ChangedMapReport {
                schema_version: "pdd.changed-map.v1",
                ok: true,
                scope,
                prompts: Vec::new(),
                modules: Vec::new(),
                unowned: Vec::new(),
            },
        ));
    }

    let touched_prompts: Vec<&GitEntry> = touched_entries
        .iter()
        .filter(|e| {
            e.path().ends_with(".prompt.md")
                && (scope_kind == "files" || !is_fixture_example_dir(e.path()))
        })
        .collect();
    for entry in &touched_prompts {
        if !entry.deleted() && is_test_prompt_path(entry.path()) {
            return Err(Stop(
                1,
                format!(
                    "Error: misplaced test prompt: {}. Prompts own production modules, not test files.",
                    entry.path()
                ),
            ));
        }
    }

    let mut non_prompt_map: BTreeMap<String, GitEntry> = touched_entries
        .iter()
        .filter(|e| {
            !e.path().ends_with(".prompt.md")
                && (scope_kind == "files"
                    || bound_modules.contains(e.path())
                    || !is_fixture_example_dir(e.path()))
        })
        .map(|e| (e.path().to_string(), e.clone()))
        .collect();
    let mut touched_prompt_targets: HashSet<String> = touched_prompts
        .iter()
        .map(|e| e.path().to_string())
        .collect();
    for e in &touched_entries {
        if let Some(rf) = e.renamed_from() {
            if rf.ends_with(".prompt.md") && (scope_kind == "files" || !is_fixture_example_dir(rf))
            {
                touched_prompt_targets.insert(rf.to_string());
            }
        }
    }

    let mut prompt_text_map: HashMap<String, String> = HashMap::new();
    for entry in &touched_prompts {
        if !entry.deleted() {
            let msg = format!("Owning prompt is missing or unreadable: {}.", entry.path());
            if let Some(txt) =
                read_text_or_stop(&root, &mut code_bytes_map, entry.path(), 1, &msg, false)?
            {
                prompt_text_map.insert(entry.path().to_string(), txt);
            }
        }
    }

    if should_audit_bindings {
        if let Some(ref bindings) = bindings_doc {
            for item in bindings {
                let mod_path = &item.module;
                if !is_canonical_changed_path(mod_path) {
                    return Err(Stop(
                        2,
                        format!(
                            "Invalid bound module path in pdd-bindings.json: {}.",
                            sanitize_one_line(mod_path, 200)
                        ),
                    ));
                }
                if is_blocked_secret_path(mod_path) {
                    return Err(Stop(
                        2,
                        format!("Secret-looking path is not allowed: {mod_path}."),
                    ));
                }
                let probe = read_regular_bytes(&root, mod_path, BINARY_PROBE_BYTES, true);
                match probe {
                    ReadStatus::Symlink => {
                        return Err(Stop(2, format!("Symlinks are not allowed: {mod_path}.")));
                    }
                    ReadStatus::NonFile => {
                        return Err(Stop(2, format!("Not a regular file: {mod_path}.")));
                    }
                    _ => {}
                }
                let is_missing = matches!(probe, ReadStatus::Missing);
                non_prompt_map.entry(mod_path.clone()).or_insert_with(|| {
                    GitEntry::new(
                        mod_path.clone(),
                        if is_missing { 'D' } else { 'M' },
                        None,
                        is_missing,
                        false,
                        scope_kind == "all",
                    )
                });
            }
        }
    }

    if !touched_prompt_targets.is_empty() && scope_kind != "all" {
        let mut candidates: BTreeSet<String> = BTreeSet::new();
        if let Some(ref bindings) = bindings_doc {
            for item in bindings {
                if item
                    .prompt
                    .as_ref()
                    .is_some_and(|p| touched_prompt_targets.contains(p))
                    && is_canonical_changed_path(&item.module)
                    && !is_blocked_secret_path(&item.module)
                {
                    candidates.insert(item.module.clone());
                }
            }
        }
        for (p, txt) in &prompt_text_map {
            for claimed in prompt_claims(p, txt) {
                if is_canonical_changed_path(&claimed)
                    && !is_blocked_secret_path(&claimed)
                    && !claimed.ends_with(".prompt.md")
                {
                    candidates.insert(claimed);
                }
            }
        }
        for p in &safe_visible {
            if !is_non_candidate_path(p) {
                candidates.insert(p.clone());
            }
        }
        if !candidates.is_empty() {
            let cand_vec: Vec<String> = candidates.into_iter().collect();
            let owned = find_owners(&root, &cand_vec, Some(safe_visible.clone()));
            for row in owned.files() {
                if non_prompt_map.contains_key(row.path())
                    || !row
                        .owners()
                        .iter()
                        .any(|o| touched_prompt_targets.contains(o))
                {
                    continue;
                }
                let probe = read_regular_bytes(&root, row.path(), BINARY_PROBE_BYTES, true);
                match probe {
                    ReadStatus::Symlink => {
                        return Err(Stop(
                            2,
                            format!("Symlinks are not allowed: {}.", row.path()),
                        ));
                    }
                    ReadStatus::NonFile => continue,
                    _ => {
                        let is_missing = matches!(probe, ReadStatus::Missing);
                        let entry = if scope_kind == "files" {
                            files_entry_for(files_working_by_path.as_ref(), row.path(), is_missing)?
                        } else {
                            GitEntry::new(
                                row.path().to_string(),
                                if is_missing { 'D' } else { 'M' },
                                None,
                                is_missing,
                                false,
                                false,
                            )
                        };
                        non_prompt_map.insert(row.path().to_string(), entry);
                    }
                }
            }
        }
    }

    let candidate_entries: Vec<GitEntry> = non_prompt_map.into_values().collect();
    let cand_paths: Vec<String> = candidate_entries
        .iter()
        .map(|e| e.path().to_string())
        .collect();
    let owner_report = if cand_paths.is_empty() {
        None
    } else {
        Some(find_owners(&root, &cand_paths, Some(safe_visible)))
    };
    let owner_by_path: HashMap<&str, &crate::ownership::FileOwnerRow> = owner_report
        .as_ref()
        .map(|r| r.files().iter().map(|row| (row.path(), row)).collect())
        .unwrap_or_default();

    struct OwnedPair<'a> {
        entry: &'a GitEntry,
        owner_row: &'a crate::ownership::FileOwnerRow,
        owner: String,
    }

    let mut owned_pairs: Vec<OwnedPair<'_>> = Vec::new();
    let mut needed_prompts: BTreeSet<String> = BTreeSet::new();
    let mut code_text_map: HashMap<String, String> = HashMap::new();

    for entry in &candidate_entries {
        let Some(&owner_row) = owner_by_path.get(entry.path()) else {
            continue;
        };
        if owner_row.owners().is_empty() {
            if owner_row.source() == Some("binding") {
                return Err(Stop(
                    1,
                    format!(
                        "Owning prompt path is invalid or missing in pdd-bindings.json for {}.",
                        entry.path()
                    ),
                ));
            }
            if scope_kind != "files"
                && is_non_prompt_owned_path(entry.path(), &workspace_policy, &ignore_matchers)
            {
                continue;
            }
            let is_binary = if entry.deleted() {
                false
            } else if let Some(b) = code_bytes_map.get(entry.path()) {
                b.contains(&0)
            } else {
                matches!(
                    read_regular_bytes(&root, entry.path(), BINARY_PROBE_BYTES, true),
                    ReadStatus::Ok(b) if b.contains(&0)
                )
            };
            unowned_map.insert(
                entry.path().to_string(),
                UnownedRow {
                    path: entry.path().to_string(),
                    reason: if is_binary {
                        "binary file (skipped)".to_string()
                    } else {
                        "no owning prompt".to_string()
                    },
                },
            );
            continue;
        }
        for owner in owner_row.owners() {
            if is_blocked_secret_path(owner) {
                return Err(Stop(
                    2,
                    format!("Secret-looking path is not allowed: {owner}."),
                ));
            }
            if !is_canonical_changed_path(owner) || !owner.ends_with(".prompt.md") {
                return Err(Stop(
                    1,
                    format!(
                        "Owning prompt path is invalid: {}.",
                        sanitize_one_line(owner, 200)
                    ),
                ));
            }
            if is_test_prompt_path(owner) {
                return Err(Stop(
                    1,
                    format!(
                        "Error: misplaced test prompt: {} is claimed by {owner}. Prompts own production modules, not test files.",
                        entry.path()
                    ),
                ));
            }
        }
        if !entry.deleted() {
            let msg = format!("Cannot read file: {}.", entry.path());
            if let Some(txt) =
                read_text_or_stop(&root, &mut code_bytes_map, entry.path(), 2, &msg, false)?
            {
                code_text_map.insert(entry.path().to_string(), txt);
            }
        }
        for owner in owner_row.owners() {
            needed_prompts.insert(owner.clone());
            owned_pairs.push(OwnedPair {
                entry,
                owner_row,
                owner: owner.clone(),
            });
        }
    }

    for prompt_path in &needed_prompts {
        if prompt_text_map.contains_key(prompt_path) {
            continue;
        }
        if !is_canonical_changed_path(prompt_path) || !prompt_path.ends_with(".prompt.md") {
            return Err(Stop(
                1,
                format!(
                    "Owning prompt path is invalid: {}.",
                    sanitize_one_line(prompt_path, 200)
                ),
            ));
        }
        if is_blocked_secret_path(prompt_path) {
            return Err(Stop(
                2,
                format!("Secret-looking path is not allowed: {prompt_path}."),
            ));
        }
        let msg = format!("Owning prompt is missing or unreadable: {prompt_path}.");
        let allow_missing = true;
        if let Some(txt) = read_text_or_stop(
            &root,
            &mut code_bytes_map,
            prompt_path,
            1,
            &msg,
            allow_missing,
        )? {
            prompt_text_map.insert(prompt_path.clone(), txt);
        }
    }

    let extra_prompt_diff_paths: Vec<String> = if scope_kind == "files" {
        let mut set: BTreeSet<String> = touched_prompts
            .iter()
            .map(|e| e.path().to_string())
            .collect();
        for p in &needed_prompts {
            set.insert(p.clone());
        }
        set.into_iter().collect()
    } else {
        Vec::new()
    };
    let mut diff_path_set: BTreeSet<String> = BTreeSet::new();
    let mut known_paths: HashSet<String> = HashSet::new();
    for pair in &owned_pairs {
        diff_path_set.insert(pair.entry.path().to_string());
        known_paths.insert(pair.entry.path().to_string());
        if let Some(rf) = pair.entry.renamed_from() {
            diff_path_set.insert(rf.to_string());
        }
    }
    for p in &extra_prompt_diff_paths {
        diff_path_set.insert(p.clone());
        known_paths.insert(p.clone());
    }
    let diff_paths: Vec<String> = diff_path_set.into_iter().collect();
    let full_diff = git_unified_diff(&root, diff_target_range.as_deref(), &diff_paths);
    let diff_chunks = split_diff_by_file(&full_diff, &known_paths);

    let mut changed_prompt_targets: HashSet<String> = HashSet::new();
    if scope_kind == "all" {
        for e in &touched_prompts {
            if !e.tracked_only() {
                changed_prompt_targets.insert(e.path().to_string());
            }
        }
        for e in &touched_entries {
            if !e.tracked_only() {
                if let Some(rf) = e.renamed_from() {
                    if rf.ends_with(".prompt.md") {
                        changed_prompt_targets.insert(rf.to_string());
                    }
                }
            }
        }
    } else if scope_kind == "files" {
        for prompt_path in &extra_prompt_diff_paths {
            let entry = touched_map.get(prompt_path);
            let in_working = files_working_by_path
                .as_ref()
                .is_some_and(|m| m.contains_key(prompt_path));
            let entry_changed = entry.is_some_and(|e| {
                e.untracked()
                    || e.status() == 'A'
                    || e.status() == 'C'
                    || e.deleted()
                    || e.renamed_from().is_some()
            });
            if in_working || entry_changed || diff_chunks.contains_key(prompt_path) {
                changed_prompt_targets.insert(prompt_path.clone());
            }
        }
    } else {
        changed_prompt_targets.extend(touched_prompt_targets);
    }

    let mut modules = Vec::new();
    let mut by_prompt: BTreeMap<String, Vec<ChangedModuleRow>> = BTreeMap::new();

    for pair in &owned_pairs {
        let prompt_text = prompt_text_map.get(&pair.owner);
        let prompt_sha256 = prompt_text.map(|t| prompt_header_hash(t));
        let is_added = !pair.entry.deleted()
            && (pair.entry.untracked() || pair.entry.status() == 'A' || pair.entry.status() == 'C');
        let diff = if let Some(chunk) = diff_chunks.get(pair.entry.path()) {
            extract_diff_summary(chunk)
        } else if is_added {
            summarize_whole_file(
                code_text_map
                    .get(pair.entry.path())
                    .map(String::as_str)
                    .unwrap_or(""),
            )
        } else {
            DiffSummary::empty()
        };
        let header_state = if !pair.entry.deleted() {
            let code_txt = code_text_map
                .get(pair.entry.path())
                .map(String::as_str)
                .unwrap_or("");
            let hdr = header_entries(code_txt)
                .into_iter()
                .find(|h| h.prompt() == pair.owner);
            match (hdr, prompt_text) {
                (Some(h), Some(pt)) => Some(
                    header_hash_state(h.sha256(), Some(pt.as_bytes()))
                        .state()
                        .to_string(),
                ),
                _ => None,
            }
        } else {
            None
        };
        let code_changed = diff.added() > 0
            || diff.removed() > 0
            || pair.entry.renamed_from().is_some()
            || is_added;
        let prompt_changed = changed_prompt_targets.contains(&pair.owner);
        let status = if pair.entry.deleted() {
            "deleted"
        } else if prompt_text.is_none() {
            "prompt-missing"
        } else if header_state.as_deref() == Some("stale") {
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

        let added = diff.added();
        let removed = diff.removed();
        let row = ChangedModuleRow {
            path: pair.entry.path().to_string(),
            owner: pair.owner.clone(),
            owners: pair.owner_row.owners().to_vec(),
            source: pair.owner_row.source().map(String::from),
            certain: if prompt_text.is_none() {
                false
            } else {
                pair.owner_row.is_certain()
            },
            status: status.to_string(),
            prompt_sha256,
            header_state,
            diff_stats: DiffStats::new(added, removed),
            changed_symbols: diff.into_changed_symbols(),
            deleted: pair.entry.deleted(),
            renamed_from: pair.entry.renamed_from().map(String::from),
            note: pair.owner_row.note().to_string(),
        };
        by_prompt
            .entry(pair.owner.clone())
            .or_default()
            .push(row.clone());
        modules.push(row);
    }

    let mut prompts = Vec::with_capacity(by_prompt.len());
    for (prompt, mut rows) in by_prompt {
        rows.sort_by(|a, b| a.path.cmp(&b.path));
        let added: usize = rows.iter().map(|r| r.diff_stats.added()).sum();
        let removed: usize = rows.iter().map(|r| r.diff_stats.removed()).sum();
        let mut sym_map: BTreeMap<String, String> = BTreeMap::new();
        for r in &rows {
            for sym in &r.changed_symbols {
                match sym_map.get(sym.symbol()) {
                    Some(prev) if prev != sym.kind() => {
                        sym_map.insert(sym.symbol().to_string(), "updated".to_string());
                    }
                    None => {
                        sym_map.insert(sym.symbol().to_string(), sym.kind().to_string());
                    }
                    _ => {}
                }
            }
        }
        let statuses: HashSet<&str> = rows.iter().map(|r| r.status.as_str()).collect();
        let status = if statuses.contains("prompt-missing") {
            "prompt-missing"
        } else if statuses.contains("prompt-stale") {
            "prompt-stale"
        } else if statuses.contains("deleted") {
            "deleted"
        } else if statuses.contains("changed") {
            "changed"
        } else if statuses.contains("prompt-changed") {
            "prompt-changed"
        } else if statuses.contains("reconciled") {
            "reconciled"
        } else {
            "current"
        };
        prompts.push(ChangedPromptGroup {
            prompt_changed: changed_prompt_targets.contains(&prompt),
            prompt_sha256: rows.first().and_then(|r| r.prompt_sha256.clone()),
            owner_certain: rows.iter().all(|r| r.certain),
            modules: rows.iter().map(|r| r.path.clone()).collect(),
            diff_stats: DiffStats::new(added, removed),
            changed_symbols: sym_map
                .into_iter()
                .map(|(symbol, kind)| ChangedSymbol::new(kind, symbol))
                .collect(),
            prompt,
            status: status.to_string(),
        });
    }

    modules.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.owner.cmp(&b.owner)));
    let unowned: Vec<UnownedRow> = unowned_map.into_values().collect();
    Ok((
        root,
        ChangedMapReport {
            schema_version: "pdd.changed-map.v1",
            ok: true,
            scope,
            prompts,
            modules,
            unowned,
        },
    ))
}

fn format_symbols(symbols: &[ChangedSymbol]) -> String {
    if symbols.is_empty() {
        return String::new();
    }
    let items: Vec<String> = symbols
        .iter()
        .map(|s| {
            let prefix = match s.kind() {
                "added" => "+",
                "removed" => "-",
                "updated" => "~",
                _ => "",
            };
            format!("{prefix}{}", s.symbol())
        })
        .collect();
    format!("; symbols: {}", items.join(", "))
}

pub fn reminder_for_module(row: &ChangedModuleRow) -> Option<String> {
    match row.status.as_str() {
        "changed" => Some(format!(
            "Verify {} still matches {} (OK for pure bugfixes or split prompt/code PRs).",
            row.owner, row.path
        )),
        "prompt-changed" => Some(format!(
            "{} changed; regenerate or verify {} (OK when the edit does not change behavior).",
            row.owner, row.path
        )),
        _ => None,
    }
}

pub fn format_changed_map_json(report: &ChangedMapReport) -> String {
    format!(
        "{}\n",
        serde_json::to_string(report).unwrap_or_else(|_| "{}".to_string())
    )
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DriftedItem {
    path: String,
    owner: String,
    status: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReminderItem {
    path: String,
    owner: String,
    status: String,
    message: String,
}

impl ReminderItem {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn owner(&self) -> &str {
        &self.owner
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EvaluatedPromptGroup {
    #[serde(flatten)]
    base: ChangedPromptGroup,
    instructions: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EvaluatedChangedMapReport {
    schema_version: &'static str,
    ok: bool,
    mode: &'static str,
    scope: ChangedScope,
    prompts: Vec<EvaluatedPromptGroup>,
    modules: Vec<ChangedModuleRow>,
    unowned: Vec<UnownedRow>,
    drifted: Vec<DriftedItem>,
    reminders: Vec<ReminderItem>,
}

impl EvaluatedChangedMapReport {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn scope(&self) -> &ChangedScope {
        &self.scope
    }

    pub fn modules(&self) -> &[ChangedModuleRow] {
        &self.modules
    }

    pub fn drifted(&self) -> &[DriftedItem] {
        &self.drifted
    }

    pub fn reminders(&self) -> &[ReminderItem] {
        &self.reminders
    }
}

#[derive(Debug, Clone)]
pub struct EvaluatedChangedMapOutcome {
    pub(crate) ok: bool,
    pub(crate) exit_code: i32,
    pub(crate) error: Option<String>,
    pub(crate) report: Option<EvaluatedChangedMapReport>,
}

impl EvaluatedChangedMapOutcome {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn error(&self) -> Option<&str> {
        self.error.as_deref()
    }

    pub fn report(&self) -> Option<&EvaluatedChangedMapReport> {
        self.report.as_ref()
    }

    pub fn format_text(&self) -> String {
        match self.report.as_ref() {
            Some(rep) => format_evaluated_changed_map_text(rep, "pdd status --changed"),
            None => String::new(),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ChangedMapEvalRequest<'a> {
    pub cwd: &'a Path,
    pub files: &'a [String],
    pub from: Option<&'a str>,
    pub all: bool,
    pub branch: bool,
    pub check: bool,
}

fn is_failing_status(status: &str) -> bool {
    matches!(status, "prompt-missing" | "prompt-stale" | "deleted")
}

pub fn evaluate_changed_map(req: ChangedMapEvalRequest<'_>) -> EvaluatedChangedMapOutcome {
    let mode = if req.check { "check" } else { "plan" };
    let is_default_scope = req.files.is_empty() && req.from.is_none() && !req.all && !req.branch;
    let mut analyzed = analyze_changed_map(ChangedMapRequest {
        cwd: req.cwd,
        files: req.files,
        from: req.from,
        all: req.all,
        branch: req.branch,
    });
    if let Some(err) = analyzed.error() {
        return EvaluatedChangedMapOutcome {
            ok: false,
            exit_code: analyzed.exit_code(),
            error: Some(err.to_string()),
            report: None,
        };
    }
    let needs_widen = req.check
        && is_default_scope
        && analyzed
            .report()
            .is_some_and(|r| r.modules.is_empty() && r.prompts.is_empty());
    if needs_widen {
        let widened = analyze_changed_map(ChangedMapRequest {
            cwd: req.cwd,
            files: &[],
            from: None,
            all: true,
            branch: false,
        });
        if let Some(err) = widened.error() {
            return EvaluatedChangedMapOutcome {
                ok: false,
                exit_code: widened.exit_code(),
                error: Some(err.to_string()),
                report: None,
            };
        }
        analyzed = widened;
        if let Some(rep) = analyzed.report.as_mut() {
            rep.scope = rep.scope.clone().with_widened_from("working-tree");
        }
    }

    let base = analyzed.report.expect("analyzed report present when ok");
    let drifted: Vec<DriftedItem> = base
        .modules
        .iter()
        .filter(|m| is_failing_status(&m.status))
        .map(|m| DriftedItem {
            path: m.path.clone(),
            owner: m.owner.clone(),
            status: m.status.clone(),
        })
        .collect();
    let reminders: Vec<ReminderItem> = base
        .modules
        .iter()
        .filter_map(|m| {
            reminder_for_module(m).map(|message| ReminderItem {
                path: m.path.clone(),
                owner: m.owner.clone(),
                status: m.status.clone(),
                message,
            })
        })
        .collect();
    let ok = if mode == "check" {
        drifted.is_empty()
    } else {
        true
    };
    let exit_code = if mode == "check" && !drifted.is_empty() {
        1
    } else {
        0
    };

    let mut mods_by_prompt: HashMap<&str, Vec<&ChangedModuleRow>> = HashMap::new();
    for m in &base.modules {
        mods_by_prompt.entry(m.owner.as_str()).or_default().push(m);
    }

    let prompts: Vec<EvaluatedPromptGroup> = base
        .prompts
        .iter()
        .map(|group| {
            let rows = mods_by_prompt
                .get(group.prompt.as_str())
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let mut out = Vec::new();
            let missing: Vec<&str> = rows
                .iter()
                .filter(|r| r.status == "prompt-missing")
                .map(|r| r.path.as_str())
                .collect();
            if !missing.is_empty() {
                out.push(format!(
                    "Owning prompt is missing or unreadable: {} (referenced by {}); restore the prompt or update the // Prompt: header / pdd-bindings.json entry.",
                    group.prompt,
                    missing.join(", ")
                ));
            }
            let stale: Vec<&str> = rows
                .iter()
                .filter(|r| r.status == "prompt-stale")
                .map(|r| r.path.as_str())
                .collect();
            if !stale.is_empty() {
                out.push(format!(
                    "Legacy header hash disagrees with {} for {}; verify behavior and update or remove the legacy sha256 header.",
                    group.prompt,
                    stale.join(", ")
                ));
            }
            let deleted: Vec<&str> = rows
                .iter()
                .filter(|r| r.status == "deleted")
                .map(|r| r.path.as_str())
                .collect();
            if !deleted.is_empty() {
                out.push(format!(
                    "Bound module(s) missing on disk ({}); remove stale entries from pdd-bindings.json or restore the file.",
                    deleted.join(", ")
                ));
            }
            for row in rows {
                if let Some(reminder) = reminder_for_module(row) {
                    out.push(reminder);
                }
            }
            let instructions = if !out.is_empty() {
                out
            } else if group.status == "reconciled" {
                vec![format!("Co-changed with {}; reconciled.", group.prompt)]
            } else {
                vec!["In sync; no action needed.".to_string()]
            };
            EvaluatedPromptGroup {
                base: group.clone(),
                instructions,
            }
        })
        .collect();

    EvaluatedChangedMapOutcome {
        ok,
        exit_code,
        error: None,
        report: Some(EvaluatedChangedMapReport {
            schema_version: "pdd.changed-map.v1",
            ok,
            mode,
            scope: base.scope,
            prompts,
            modules: base.modules,
            unowned: base.unowned,
            drifted,
            reminders,
        }),
    }
}

pub fn format_changed_map_text(report: &ChangedMapReport, heading: &str) -> String {
    format_changed_rows_text(
        heading,
        report.scope.files.len(),
        &report.prompts,
        &report.modules,
        &report.unowned,
    )
}

pub(crate) fn format_evaluated_changed_map_text(
    report: &EvaluatedChangedMapReport,
    heading: &str,
) -> String {
    let base_prompts: Vec<ChangedPromptGroup> =
        report.prompts.iter().map(|g| g.base.clone()).collect();
    format_changed_rows_text(
        heading,
        report.scope.files.len(),
        &base_prompts,
        &report.modules,
        &report.unowned,
    )
}

fn format_changed_rows_text(
    heading: &str,
    touched_count: usize,
    prompts: &[ChangedPromptGroup],
    modules: &[ChangedModuleRow],
    unowned: &[UnownedRow],
) -> String {
    if prompts.is_empty() && unowned.is_empty() {
        if touched_count == 0 {
            return format!("{heading}: no touched files in scope.\n");
        }
        return format!(
            "{heading}: 0 prompt(s), 0 owned module(s), 0 unowned ({touched_count} non-module file{} touched).\n",
            if touched_count == 1 { "" } else { "s" }
        );
    }
    let mut lines = vec![format!(
        "{heading}: {} prompt(s), {} owned module(s), {} unowned",
        prompts.len(),
        modules.len(),
        unowned.len()
    )];
    let mut by_prompt: HashMap<&str, Vec<&ChangedModuleRow>> = HashMap::new();
    for m in modules {
        by_prompt.entry(m.owner.as_str()).or_default().push(m);
    }
    for group in prompts {
        let sha_label = group
            .prompt_sha256
            .as_deref()
            .map(|s| &s[..s.len().min(12)])
            .unwrap_or_else(|| {
                if group.status == "prompt-missing" {
                    "missing"
                } else {
                    "deleted"
                }
            });
        lines.push(format!(
            "{} [{}] (prompt_sha256: {sha_label})",
            group.prompt, group.status
        ));
        if let Some(mods) = by_prompt.get(group.prompt.as_str()) {
            for m in mods {
                let renamed = m
                    .renamed_from
                    .as_deref()
                    .map(|rf| format!(" (renamed from {rf})"))
                    .unwrap_or_default();
                lines.push(format!(
                    "  - {} [{}] (+{}/-{}){}{renamed}",
                    m.path,
                    m.status,
                    m.diff_stats.added(),
                    m.diff_stats.removed(),
                    format_symbols(&m.changed_symbols)
                ));
                if let Some(reminder) = reminder_for_module(m) {
                    lines.push(format!("    reminder: {reminder}"));
                } else if m.status == "prompt-missing" {
                    lines.push(format!(
                        "    error: Owning prompt is missing or unreadable: {}.",
                        m.owner
                    ));
                } else if m.status == "prompt-stale" {
                    lines.push(format!(
                        "    error: Legacy header hash disagrees with {}; verify behavior and update or remove the legacy sha256 header.",
                        m.owner
                    ));
                } else if m.status == "deleted" {
                    lines.push(format!(
                        "    error: Bound module is missing on disk; remove stale entry from pdd-bindings.json or restore {}.",
                        m.path
                    ));
                }
                if !m.note.is_empty() {
                    lines.push(format!("    note: {}", m.note));
                }
            }
        }
    }
    if !unowned.is_empty() {
        lines.push(format!("Unowned files ({}):", unowned.len()));
        for item in unowned {
            lines.push(format!("  - {} ({})", item.path, item.reason));
        }
    }
    format!("{}\n", lines.join("\n"))
}

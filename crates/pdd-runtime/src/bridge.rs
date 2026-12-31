// Prompt: prompts/cli/runtime-seam.prompt.md

//! Thin Rust delegation bridge to `@promptdriven/runtime-client` via `runtime-jit/runtime-runner.mjs`.
//!
//! Routes all hosted Prompt Runtime commands (`pdd test`, `pdd lint --remote`,
//! `pdd <PROMPT.md|STORY|.>`, `pdd mcp`, `pdd jobs`, `saved_evidence`, and `--request`)
//! through the single managed `@promptdriven/runtime-client@2.2.0+` package while preserving
//! secret redaction, clean exit codes, and server-hinted non-blocking refresh.

mod arch_graph;
mod call;
mod comparison;
pub(crate) mod metadata;
mod scope;
pub(crate) mod verification;

pub use call::{
    classify_plain_ui_serve, plan_headless_call, run_call, run_call_captured,
    run_call_captured_with_world, validate_max_calls_budget, CallRequest, HeadlessCallPlanRequest,
    HeadlessCallPlanResult, MaxCallsBudgetResult, PlainUiServeInput, PlainUiServeMode,
    CHECK_MAX_CALLS, TRY_MAX_CALLS,
};
pub use metadata::{
    normalize_remote_to_repo_slug, repo_metadata_opted_out, resolve_repo_metadata,
    RepoMetadataHeaders,
};

use crate::client::auth::{resolve_runtime_state_dir_info, CLIENT_VERSION};
use crate::jit::{check_node, NodeCheck, NODE_EXEC_PATH_ENV};
use crate::manager::{
    resolve_runtime_client, ResolveOptions, RESOLVED_RUNTIME_CLIENT_DIR_ENV,
    RESOLVED_RUNTIME_CLIENT_SOURCE_ENV,
};
use crate::runners::{
    collect_scenario_overlay_for_root, materialize_embedded_runner, ScenarioOverlay,
    RUNNER_RUNTIME_RUNNER,
};
use comparison::capture_story_results;
pub(crate) use comparison::run_check_for_comparison;
use pdd_core::discovery::discover_project_with_runtime_policy;
use pdd_core::discovery::story_plan::{summarize, ReportingPlan, RunResults, Verdict};
use pdd_infra::git::git_root;
use pdd_infra::redact::redact_secrets;
use pdd_infra::subprocess::{lookup_env_ci, lookup_path_env, write_stdout_epipe_safe};
use scope::{
    load_runtime_policy_for_cwd, validate_explicit_words_against_runtime_policy,
    write_runtime_scope_error,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;

pub const RUNTIME_RUNNER_PATH_ENV: &str = "PDD_RUNTIME_RUNNER_PATH";
pub const RUNTIME_RUNNER_RELATIVE_PATH: &str = "runtime-jit/runtime-runner.mjs";
pub const RUNTIME_NODE_REQUIRED_MESSAGE: &str =
    "Hosted Prompt Interpreter, live preview, and `pdd mcp` commands require Node.js >= 22.16.0 (offline Rust commands such as lint, draw, status, and prove run without Node).";
/// `pdd test --retry-unresolved` fails closed: the runtime client would run every Story again.
pub const RETRY_UNRESOLVED_UNSUPPORTED: &str = "pdd test --retry-unresolved is not supported by the runtime client. Run `pdd test --reconcile <BATCH>` followed by `pdd test --retry <BATCH>` (for unstarted checks) or `pdd test --lf` (for failed Stories).\n";
/// `pdd test --lf` with `--fresh` or `--cache-clear` fails closed: both clear the test cache that
/// `--lf` reads, so the runtime client would drop `--lf` and run the normal selection.
pub const LF_CACHE_RESET_UNSUPPORTED: &str = "pdd test --lf cannot be combined with --fresh or --cache-clear: both clear the test cache that --lf reads. Run `pdd test --lf` for the last failures or `pdd test --cache-clear` for fresh checks.\n";
/// `pdd test --step` is strictly for an ordinary new hosted diagnostic subset run.
pub const STEP_MODE_UNSUPPORTED: &str =
    "--step accepts an ordinary new test selection; start a fresh selected pdd test.\n";
/// `pdd test --step` requires exactly one scenario or Story operand.
pub const STEP_TARGET_REQUIRED: &str =
    "Diagnostic --step selection requires one unambiguous scenario or Story target.\n";
const EXE_ANCESTOR_LEVELS: usize = 8;

#[derive(Debug, Clone, Default)]
pub struct CheckOptions {
    pub lint_only: bool,
    pub local_only: bool,
    pub remote: bool,
    pub affected: bool,
    pub affected_base_sha: Option<String>,
    pub journeys: Option<Option<String>>,
    pub files: bool,
    pub explain_bindings: bool,
    pub read: Option<Option<String>>,
    pub retry: Option<String>,
    pub reconcile: Option<String>,
    pub reconcile_stale: bool,
    pub last_failed: bool,
    pub fresh: bool,
    pub cache_clear: bool,
    pub details: bool,
    pub json: bool,
    pub no_open: bool,
    pub no_repo_metadata: bool,
    pub max_calls: Option<u64>,
    pub max_total_calls: Option<u64>,
    pub timeout_secs: Option<u64>,
    pub batch_timeout_secs: Option<u64>,
    pub maintenance_timeout_secs: Option<u64>,
    pub fail_fast: bool,
    pub no_restart_replacement: bool,
    pub single_request: bool,
    pub scenario_only: bool,
    pub steps: Vec<String>,
    pub poll_ms: Option<u64>,
    pub exclude_fixture_projects: Option<bool>,
}

#[derive(Debug, Clone, Default)]
pub struct LiveLocalOptions {
    pub enabled: bool,
    pub command_manifest: Option<String>,
    pub allow_live_writes: bool,
}

pub const REAL_CODE_HANDOFF_SCHEMA_VERSION: &str = "pdd.real-code-handoff.v1";

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealCodeUnit {
    pub prompt: String,
    pub state: String,
    pub kind: String,
    pub program: Vec<String>,
    pub cwd: String,
    pub env: BTreeMap<String, String>,
    pub operations: Vec<String>,
    pub files: Vec<String>,
    pub file_hashes: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub setup: Option<crate::code_jit::DoorSetup>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealCodeHandoff {
    pub schema_version: String,
    pub commit: String,
    pub worktree: String,
    pub units: BTreeMap<String, RealCodeUnit>,
}

fn is_lowercase_hex(s: &str) -> bool {
    s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_valid_handoff_commit(commit: &str) -> bool {
    if let Some(rest) = commit.strip_prefix("dirty:") {
        return rest.len() == 32 && is_lowercase_hex(rest);
    }
    (commit.len() == 40 || commit.len() == 64) && is_lowercase_hex(commit)
}

fn is_safe_handoff_rel_path(path: &str) -> bool {
    if path.is_empty()
        || path.len() > 1024
        || path.contains('\0')
        || Path::new(path).is_absolute()
        || path.starts_with('/')
        || path.starts_with('\\')
    {
        return false;
    }
    let bytes = path.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return false;
    }
    !path.split(['/', '\\']).any(|seg| seg == "..")
}

impl RealCodeHandoff {
    /// Fail-closed validation of a host-to-client real-code handoff payload.
    /// `allow_unverified` MUST be `false` for Check / CI / proof runs.
    pub fn is_valid(&self, allow_unverified: bool) -> bool {
        if self.schema_version != REAL_CODE_HANDOFF_SCHEMA_VERSION {
            return false;
        }
        if !is_valid_handoff_commit(&self.commit) {
            return false;
        }
        if self.worktree.is_empty()
            || self.worktree.len() > 1024
            || self.worktree.contains('\0')
            || !Path::new(&self.worktree).is_absolute()
        {
            return false;
        }
        if self.units.is_empty() || self.units.len() > 256 {
            return false;
        }
        let worktree_path = Path::new(&self.worktree);
        for (key, unit) in &self.units {
            if key != &unit.prompt || !is_safe_handoff_rel_path(key) {
                return false;
            }
            let state_ok = matches!(unit.state.as_str(), "ready" | "declared-unowned")
                || (allow_unverified && unit.state == "unverified");
            if !state_ok {
                return false;
            }
            if !matches!(unit.kind.as_str(), "door" | "cli" | "http" | "mcp") {
                return false;
            }
            if unit.program.is_empty()
                || unit.program.iter().any(|arg| arg.contains('\0'))
                || crate::code_jit::validate_binding(&pdd_core::code_jit::Binding {
                    kind: unit.kind.clone(),
                    build: Vec::new(),
                    start: unit.program.clone(),
                    env: Vec::new(),
                })
                .is_err()
            {
                return false;
            }
            let cwd_path = Path::new(&unit.cwd);
            if unit.cwd.is_empty()
                || unit.cwd.len() > 1024
                || unit.cwd.contains('\0')
                || !cwd_path.is_absolute()
                || cwd_path
                    .components()
                    .any(|c| matches!(c, std::path::Component::ParentDir))
                || !cwd_path.starts_with(worktree_path)
            {
                return false;
            }
            if unit.env.iter().any(|(k, v)| {
                k.is_empty() || k.contains('\0') || k.contains('=') || v.contains('\0')
            }) {
                return false;
            }
            if unit
                .operations
                .iter()
                .any(|op| op.is_empty() || op.len() > 256 || op.contains('\0'))
                || !unit.operations.windows(2).all(|w| w[0] < w[1])
            {
                return false;
            }
            if unit.files.iter().any(|f| !is_safe_handoff_rel_path(f))
                || !unit.files.windows(2).all(|w| w[0] < w[1])
            {
                return false;
            }
            let unique_files: BTreeSet<&str> = unit.files.iter().map(String::as_str).collect();
            if unique_files.len() != unit.file_hashes.len() {
                return false;
            }
            if unit.file_hashes.iter().any(|(f, h)| {
                !unique_files.contains(f.as_str())
                    || h.len() != 64
                    || !h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            }) {
                return false;
            }
            let Ok(launch_files) = crate::code_jit::expected_handoff_launch_files(
                worktree_path,
                cwd_path,
                &unit.kind,
                &unit.program,
            ) else {
                return false;
            };
            if launch_files
                .iter()
                .any(|lf| !unique_files.contains(lf.as_str()))
            {
                return false;
            }
            let mut setup_referenced = BTreeSet::new();
            if let Some(setup) = &unit.setup {
                if unit.kind != "door" || crate::code_jit::validate_door_setup(setup, None).is_err()
                {
                    return false;
                }
                if let Some(sf) = setup.file.as_deref() {
                    setup_referenced.insert(sf.replace('\\', "/"));
                }
                for m in setup.modules.values() {
                    if m.swap.is_none() {
                        setup_referenced.insert(m.file.replace('\\', "/"));
                    }
                    for target_type in m.errors.values() {
                        if let Some((err_file, _)) = target_type.split_once('#') {
                            setup_referenced.insert(err_file.replace('\\', "/"));
                        }
                    }
                }
                if setup_referenced
                    .iter()
                    .any(|rf| !unique_files.contains(rf.as_str()))
                {
                    return false;
                }
                if let Some(setup_hashes) = &setup.file_hashes {
                    for (fp, expected) in setup_hashes {
                        let norm = fp.replace('\\', "/");
                        if !unit
                            .file_hashes
                            .get(&norm)
                            .is_some_and(|actual| actual.eq_ignore_ascii_case(expected))
                        {
                            return false;
                        }
                    }
                }
            }
            if crate::code_jit::is_bundled_python_door_without_file_target(
                worktree_path,
                &unit.kind,
                &unit.program,
            ) {
                let Some(setup) = &unit.setup else {
                    return false;
                };
                let Some(setup_hashes) = &setup.file_hashes else {
                    return false;
                };
                if setup_referenced.is_empty() || setup_hashes.is_empty() {
                    return false;
                }
                let setup_hash_keys: BTreeSet<String> =
                    setup_hashes.keys().map(|k| k.replace('\\', "/")).collect();
                if setup_referenced
                    .iter()
                    .any(|rf| !setup_hash_keys.contains(rf.as_str()))
                {
                    return false;
                }
            }
        }
        true
    }
}

#[derive(Debug, Clone, Default)]
pub struct CheckOptionsExt {
    pub base: CheckOptions,
    pub retry_unresolved: Option<String>,
    pub live_local: LiveLocalOptions,
    pub skip_auto_reconcile: bool,
    pub suppress_stdout: bool,
    pub real_code: Option<RealCodeHandoff>,
    /// Preserves whole-repo fixture exclusion when a whole-repo local-proof run dispatches
    /// individual Stories sequentially.
    pub whole_repo_verification: bool,
}

#[derive(Debug, Clone, Default)]
pub struct TryOptions {
    pub tab: Option<String>,
    pub new_session: bool,
    pub fresh: bool,
    pub cli: bool,
    pub shell: bool,
    pub serve: Option<u16>,
    pub page: bool,
    pub stop: bool,
    pub save_last: bool,
    pub product: bool,
    pub parts: Option<String>,
    pub journey: Option<String>,
    pub max_calls: Option<u64>,
    pub maintenance_timeout_secs: Option<u64>,
    pub fail_fast: bool,
    pub no_open: bool,
    pub no_repo_metadata: bool,
    pub direct: bool,
    pub no_wait: bool,
    pub interactive: bool,
    pub wait: bool,
    pub data_file: Option<String>,
    pub show_data: bool,
    pub quiet: bool,
}

#[derive(Debug, Clone, Default)]
pub struct ServeOptions {
    pub allow_origins: Option<String>,
    pub trust_proxy: bool,
    pub serve_token: Option<String>,
    pub serve_header: Option<String>,
    pub explicit_port: bool,
    pub auto_rollover: bool,
    pub host_mode: Option<String>,
    pub surfaces: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct JitShellContext {
    pub enabled: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub host_executable: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub root: Option<String>,
    #[serde(default)]
    pub interactive: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub effort: Option<String>,
    #[serde(default)]
    pub revisions: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub door_marker_path: Option<String>,
}

#[derive(Debug, Clone, Default)]
pub struct TryOptionsExt {
    pub base: TryOptions,
    pub serve_options: ServeOptions,
    pub live_local: LiveLocalOptions,
    pub real_code: Option<RealCodeHandoff>,
    pub allow_unverified_real_code: bool,
    pub jit_shell: Option<JitShellContext>,
}

#[derive(Debug, Clone)]
pub struct SavedStoryEvidenceInput<'a> {
    pub root: &'a Path,
    pub comparison_root: Option<&'a Path>,
    pub any_root: bool,
    pub limit: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SavedStoryEvidenceRow {
    pub story: String,
    pub pass: bool,
    pub current: bool,
    pub result: String,
    #[serde(default)]
    pub at: i64,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CapturedSourceSummary {
    pub sha256: String,
    pub files: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SavedStoryEvidenceReply {
    pub stories: Vec<SavedStoryEvidenceRow>,
    pub warnings: Vec<String>,
}

pub fn is_valid_uuid(s: &str) -> bool {
    uuid::Uuid::parse_str(s.trim()).is_ok()
}

pub fn exit_for(state: &str) -> i32 {
    match state {
        "passed" => 0,
        "failed" => 1,
        "refused" => 4,
        "not_run" | "not run" => 5,
        _ => 3,
    }
}

fn write_err(text: &str) {
    let mut err = io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.flush();
}

fn forward_lines<R: Read, W: Write>(reader: R, mut writer: W) {
    let mut reader = BufReader::new(reader);
    let mut buf = Vec::new();
    loop {
        buf.clear();
        match reader.read_until(b'\n', &mut buf) {
            Ok(0) | Err(_) => break,
            Ok(_) => {
                let line = redact_secrets(&String::from_utf8_lossy(&buf), &[]);
                if writer
                    .write_all(line.as_bytes())
                    .and_then(|()| writer.flush())
                    .is_err()
                {
                    let _ = io::copy(&mut reader, &mut io::sink());
                    break;
                }
            }
        }
    }
}

pub fn locate_runtime_runner_on_disk(
    env: &BTreeMap<String, String>,
    cwd: &Path,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
) -> Result<Option<PathBuf>, String> {
    if let Some(raw) = env
        .get(RUNTIME_RUNNER_PATH_ENV)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        let p = PathBuf::from(raw);
        let full = if p.is_absolute() { p } else { cwd.join(p) };
        if full.is_file() {
            return Ok(Some(full));
        }
        return Err("PDD_RUNTIME_RUNNER_PATH does not name a file.".to_string());
    }
    if let Some(root) = package_root {
        let cand = root.join(RUNTIME_RUNNER_RELATIVE_PATH);
        if cand.is_file() {
            return Ok(Some(cand));
        }
    }
    if let Some(env_root) = env
        .get("PDD_PACKAGE_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        let cand = Path::new(env_root).join(RUNTIME_RUNNER_RELATIVE_PATH);
        if cand.is_file() {
            return Ok(Some(cand));
        }
    }
    if let Some(exe) = current_exe {
        let canon = fs::canonicalize(exe).unwrap_or_else(|_| exe.to_path_buf());
        for dir in canon.ancestors().skip(1).take(EXE_ANCESTOR_LEVELS) {
            let cand = dir.join(RUNTIME_RUNNER_RELATIVE_PATH);
            if cand.is_file() {
                return Ok(Some(cand));
            }
        }
    }
    Ok(None)
}

pub fn verify_runner_supports_managed_serve(runner_path: &Path) -> Result<(), String> {
    let Some(dir) = runner_path.parent() else {
        return Err(
            "The resolved runtime runner does not support --host-mode / --surfaces (missing managed-serve.mjs). Run `pdd update` or reinstall @promptdriven/pdd."
                .to_string(),
        );
    };
    if !dir.join("managed-serve.mjs").is_file() {
        return Err(
            "The resolved runtime runner does not support --host-mode / --surfaces (missing managed-serve.mjs). Run `pdd update` or reinstall @promptdriven/pdd."
                .to_string(),
        );
    }
    let source = fs::read_to_string(runner_path).map_err(|_| {
        "The resolved runtime runner could not be read to verify managed preview support. Run `pdd update` or reinstall @promptdriven/pdd."
            .to_string()
    })?;
    if !source.contains("./managed-serve.mjs") || !source.contains("prepareManagedServeRun") {
        return Err(
            "The resolved runtime runner is stale and does not wire managed-serve.mjs for --host-mode / --surfaces. Run `pdd update` or reinstall @promptdriven/pdd."
                .to_string(),
        );
    }
    Ok(())
}

pub fn locate_runtime_runner(
    env: &BTreeMap<String, String>,
    cwd: &Path,
    package_root: Option<&Path>,
    current_exe: Option<&Path>,
) -> Result<PathBuf, String> {
    if let Some(found) = locate_runtime_runner_on_disk(env, cwd, package_root, current_exe)? {
        return Ok(found);
    }
    materialize_embedded_runner(env, RUNNER_RUNTIME_RUNNER).map_err(|detail| {
        format!(
            "PDD runtime runner (runtime-jit/runtime-runner.mjs) not found ({detail}). Reinstall @promptdriven/pdd from npm."
        )
    })
}

type CheckOutput = Arc<Mutex<Option<String>>>;

struct BridgeEnv {
    node: PathBuf,
    runner: PathBuf,
    child_env: BTreeMap<String, String>,
    check_output: Option<CheckOutput>,
    /// Set only for `--target both`: receives the runner's measured checks line.
    measured_output: Option<CheckOutput>,
    report_plan: Option<ReportingPlan>,
}

pub(crate) fn collect_scenario_overlay(cwd: &Path) -> ScenarioOverlay {
    let Some(root) = git_root(cwd) else {
        return ScenarioOverlay::default();
    };
    collect_scenario_overlay_for_root(&root, false)
}

fn prepare_bridge(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    allow_first_run_install: bool,
    needs_write: bool,
    quiet: bool,
) -> Result<BridgeEnv, (i32, String)> {
    let mut lookup_env = env.clone();
    for key in [
        "PATH",
        "HOME",
        "USERPROFILE",
        NODE_EXEC_PATH_ENV,
        "PDD_RUNTIME_CLIENT_HOME",
        "PDD_RUNTIME_CLIENT_PATH",
    ] {
        if lookup_env_ci(&lookup_env, key).is_none() {
            if let Ok(val) = std::env::var(key) {
                if !val.trim().is_empty() {
                    lookup_env.insert(key.to_string(), val);
                }
            }
        }
    }
    let node = match check_node(&lookup_env) {
        NodeCheck::Supported { path, .. } => path,
        NodeCheck::Missing | NodeCheck::TooOld { .. } => {
            return Err((5, RUNTIME_NODE_REQUIRED_MESSAGE.to_string()));
        }
    };
    let current_exe = std::env::current_exe().ok();
    let package_root = lookup_env
        .get("PDD_PACKAGE_ROOT")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    let runner = locate_runtime_runner(
        &lookup_env,
        cwd,
        package_root.as_deref(),
        current_exe.as_deref(),
    )
    .map_err(|msg| (5, msg))?;

    let resolved = resolve_runtime_client(&ResolveOptions {
        env: &lookup_env,
        cwd,
        package_root: package_root.as_deref(),
        current_exe: current_exe.as_deref(),
        allow_first_run_install,
    })
    .map_err(|e| (5, e.message()))?;

    let mut child_env = env.clone();
    if lookup_path_env(&child_env).is_none() {
        if let Some(sys_path) = lookup_path_env(&lookup_env) {
            child_env.insert("PATH".to_string(), sys_path.to_string());
        }
    }
    if lookup_env_ci(&child_env, NODE_EXEC_PATH_ENV).is_none() {
        if let Some(node_exec) = lookup_env_ci(&lookup_env, NODE_EXEC_PATH_ENV) {
            child_env.insert(NODE_EXEC_PATH_ENV.to_string(), node_exec.to_string());
        }
    }
    child_env.insert(
        RESOLVED_RUNTIME_CLIENT_DIR_ENV.to_string(),
        resolved.dir.to_string_lossy().into_owned(),
    );
    child_env.insert(
        RESOLVED_RUNTIME_CLIENT_SOURCE_ENV.to_string(),
        resolved.source.as_str().to_string(),
    );
    let resolved_state =
        resolve_runtime_state_dir_info(&lookup_env, Some(cwd), needs_write, quiet)?;
    let has_explicit_state_dir = lookup_env
        .get("PDD_STATE_DIR")
        .map(|v| !v.trim().is_empty())
        .unwrap_or(false);
    if !has_explicit_state_dir && resolved_state.used_fallback {
        child_env.insert(
            "PDD_STATE_DIR".to_string(),
            resolved_state.path.to_string_lossy().into_owned(),
        );
    }
    Ok(BridgeEnv {
        node,
        runner,
        child_env,
        check_output: None,
        measured_output: None,
        report_plan: None,
    })
}

fn secs_to_minutes_json(secs: u64) -> Value {
    if secs.is_multiple_of(60) {
        Value::Number((secs / 60).into())
    } else {
        serde_json::Number::from_f64(secs as f64 / 60.0)
            .map(Value::Number)
            .unwrap_or_else(|| Value::Number(1.into()))
    }
}

fn build_check_options_json(ext: &CheckOptionsExt) -> (Map<String, Value>, Option<String>) {
    let o = &ext.base;
    let mut map = Map::new();
    let mut extra_word: Option<String> = None;

    if o.lint_only {
        map.insert("--lint".to_string(), Value::Bool(true));
    }
    if o.local_only {
        map.insert("--local".to_string(), Value::Bool(true));
    }
    if o.remote {
        map.insert("--remote".to_string(), Value::Bool(true));
    }
    if o.affected {
        map.insert("--affected".to_string(), Value::Bool(true));
        if let Some(ref anchor) = o.affected_base_sha {
            map.insert("--base".to_string(), Value::String(anchor.clone()));
        }
    }
    if let Some(ref j) = o.journeys {
        map.insert("--journeys".to_string(), Value::Bool(true));
        if let Some(name) = j.as_ref().filter(|s| !s.is_empty()) {
            extra_word = Some(name.clone());
        }
    }
    if o.files {
        map.insert("--files".to_string(), Value::Bool(true));
    }
    if o.explain_bindings {
        map.insert("--explain-bindings".to_string(), Value::Bool(true));
    }
    if let Some(ref r) = o.read {
        match r {
            Some(id) if !id.is_empty() => {
                map.insert("--read".to_string(), Value::String(id.clone()));
            }
            _ => {
                map.insert("--read".to_string(), Value::Bool(true));
            }
        }
    }
    if let Some(ref retry) = o.retry {
        map.insert("--retry".to_string(), Value::String(retry.clone()));
    }
    if let Some(ref rec) = o.reconcile {
        map.insert("--reconcile".to_string(), Value::String(rec.clone()));
    }
    if o.reconcile_stale {
        map.insert("--reconcile-stale".to_string(), Value::Bool(true));
    }
    if o.last_failed {
        map.insert("--lf".to_string(), Value::Bool(true));
    }
    // The runtime client has no check `--fresh`; its `--cache-clear` clears the
    // test cache and requests `fresh: true`. `--lf` with either is refused before
    // this point because a cleared cache would drop `--lf`.
    if o.fresh || o.cache_clear {
        map.insert("--cache-clear".to_string(), Value::Bool(true));
    }
    if o.details {
        map.insert("--details".to_string(), Value::Bool(true));
    }
    if o.json {
        map.insert("--json".to_string(), Value::Bool(true));
    }
    if o.no_open {
        map.insert("--no-open".to_string(), Value::Bool(true));
    }
    if let Some(mc) = o.max_calls {
        map.insert("--max-calls".to_string(), Value::Number(mc.into()));
    }
    if let Some(mtc) = o.max_total_calls {
        map.insert("--max-total-calls".to_string(), Value::Number(mtc.into()));
    }
    if let Some(ts) = o.timeout_secs {
        map.insert("--timeout".to_string(), secs_to_minutes_json(ts));
    }
    if let Some(bts) = o.batch_timeout_secs {
        map.insert("--batch-timeout".to_string(), secs_to_minutes_json(bts));
    }
    if let Some(mts) = o.maintenance_timeout_secs {
        map.insert(
            "--maintenance-timeout".to_string(),
            Value::Number(mts.into()),
        );
    }
    if o.fail_fast {
        map.insert("--fail-fast".to_string(), Value::Bool(true));
    }
    if o.no_restart_replacement {
        map.insert("--no-restart-replacement".to_string(), Value::Bool(true));
    }
    if o.scenario_only {
        map.insert("--scenario-only".to_string(), Value::Bool(true));
    }
    if o.single_request {
        map.insert("--single-request".to_string(), Value::Bool(true));
    }
    if !o.steps.is_empty() {
        map.insert(
            "--step".to_string(),
            Value::Array(o.steps.iter().cloned().map(Value::String).collect()),
        );
    }
    if ext.live_local.enabled {
        map.insert("--live-local".to_string(), Value::Bool(true));
        if let Some(ref cm) = ext.live_local.command_manifest {
            map.insert("--command-manifest".to_string(), Value::String(cm.clone()));
        }
        if ext.live_local.allow_live_writes {
            map.insert("--allow-live-writes".to_string(), Value::Bool(true));
        }
    }
    (map, extra_word)
}

const NON_INTERACTIVE_ENV_VARS: &[&str] = &[
    "CI",
    "CODEX_THREAD_ID",
    "CLAUDECODE",
    "ANTIGRAVITY_AGENT",
    "GEMINI_CLI_SESSION",
    "GEMINI_CLI_SESSION_ID",
    "PDD_NO_OPEN",
    "PDD_NONINTERACTIVE",
];

fn is_truthy_env_value(value: &str) -> bool {
    let trimmed = value.trim();
    !trimmed.is_empty()
        && trimmed != "0"
        && !trimmed.eq_ignore_ascii_case("false")
        && !trimmed.eq_ignore_ascii_case("no")
        && !trimmed.eq_ignore_ascii_case("off")
}

fn has_truthy_env(env: &BTreeMap<String, String>, key: &str) -> bool {
    pdd_infra::subprocess::lookup_env_ci(env, key).is_some_and(is_truthy_env_value)
}

fn has_non_interactive_env(env: &BTreeMap<String, String>) -> bool {
    NON_INTERACTIVE_ENV_VARS
        .iter()
        .any(|key| has_truthy_env(env, key))
        || env.iter().any(|(k, v)| {
            k.to_ascii_uppercase().starts_with("GEMINI_CLI_SESSION") && is_truthy_env_value(v)
        })
}

fn should_use_interactive_door(
    ext: &TryOptionsExt,
    env: &BTreeMap<String, String>,
    stdin_is_terminal: bool,
) -> bool {
    let o = &ext.base;
    if !(o.cli || o.shell) || !stdin_is_terminal || o.no_wait {
        return false;
    }
    let explicit_interactive = o.interactive || o.wait || o.shell;
    !has_non_interactive_env(env) || explicit_interactive
}

fn build_try_options_json(
    ext: &TryOptionsExt,
    words: &[String],
    env: &BTreeMap<String, String>,
) -> Map<String, Value> {
    let o = &ext.base;
    let mut map = Map::new();
    if let Some(ref tab) = o.tab {
        map.insert("--tab".to_string(), Value::String(tab.clone()));
    }
    if o.new_session {
        map.insert("--new".to_string(), Value::Bool(true));
    }
    if o.fresh {
        map.insert("--fresh".to_string(), Value::Bool(true));
    }
    if o.cli {
        map.insert("--cli".to_string(), Value::Bool(true));
    }
    if o.shell {
        map.insert("--shell".to_string(), Value::Bool(true));
    }
    if let Some(port) = o.serve {
        if ext.serve_options.explicit_port || port != 0 {
            map.insert("--serve".to_string(), Value::String(port.to_string()));
        } else {
            map.insert("--serve".to_string(), Value::Bool(true));
        }
    }
    if o.page {
        map.insert("--page".to_string(), Value::Bool(true));
    }
    if o.stop {
        map.insert("--stop".to_string(), Value::Bool(true));
    }
    if o.save_last {
        map.insert("--save-last".to_string(), Value::Bool(true));
    }
    if o.product {
        map.insert("--product".to_string(), Value::Bool(true));
    }
    if let Some(ref parts) = o.parts {
        map.insert("--parts".to_string(), Value::String(parts.clone()));
    }
    if let Some(ref journey) = o.journey {
        map.insert("--journey".to_string(), Value::String(journey.clone()));
    }
    if let Some(mc) = o.max_calls {
        map.insert("--max-calls".to_string(), Value::Number(mc.into()));
    }
    if let Some(mts) = o.maintenance_timeout_secs {
        map.insert(
            "--maintenance-timeout".to_string(),
            Value::Number(mts.into()),
        );
    }
    if o.fail_fast {
        map.insert("--fail-fast".to_string(), Value::Bool(true));
    }
    // The same rule the runtime client uses to run a prompt as a direct program, which refuses
    // `--no-open`. A lone `--data` is not in it: that run may open a browser session, so it keeps
    // the person's `--no-open`.
    let runs_as_direct_program = words.first().is_some_and(|w| w.ends_with(".prompt.md"))
        && (words.len() > 1 || o.show_data || o.quiet);
    let is_direct_cli_prompt = runs_as_direct_program
        || (words.len() == 1
            && words[0].ends_with(".prompt.md")
            && !o.page
            && !o.cli
            && !o.shell
            && o.serve.is_none()
            && !o.product
            && o.tab.is_none());
    let headless_linux = {
        #[cfg(all(unix, not(target_os = "macos")))]
        {
            env.get("DISPLAY")
                .map(|s| s.trim())
                .unwrap_or("")
                .is_empty()
                && env
                    .get("WAYLAND_DISPLAY")
                    .map(|s| s.trim())
                    .unwrap_or("")
                    .is_empty()
        }
        #[cfg(not(all(unix, not(target_os = "macos"))))]
        {
            false
        }
    };
    let is_non_browser_try = o.save_last || o.stop || is_direct_cli_prompt;
    if (o.no_open && !runs_as_direct_program)
        || (!is_non_browser_try
            && (headless_linux
                || env.get("PDD_NO_BROWSER").is_some_and(|v| {
                    matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes")
                })))
    {
        map.insert("--no-open".to_string(), Value::Bool(true));
    }
    if o.direct {
        map.insert("--direct".to_string(), Value::Bool(true));
    }
    if o.interactive {
        map.insert("--interactive".to_string(), Value::Bool(true));
    }
    if o.wait {
        map.insert("--wait".to_string(), Value::Bool(true));
    }
    let explicit_interactive = o.interactive || o.wait || o.shell;
    let can_auto_no_wait = !o.stop
        && !o.save_last
        && !ext.live_local.enabled
        && !is_direct_cli_prompt
        && ext.serve_options.host_mode.is_none()
        && ext.serve_options.surfaces.is_none();
    if o.no_wait || (has_non_interactive_env(env) && !explicit_interactive && can_auto_no_wait) {
        map.insert("--no-wait".to_string(), Value::Bool(true));
    }
    if let Some(ref data_file) = o.data_file {
        map.insert("--data".to_string(), Value::String(data_file.clone()));
    }
    if o.show_data {
        map.insert("--show-data".to_string(), Value::Bool(true));
    }
    if o.quiet {
        map.insert("--quiet".to_string(), Value::Bool(true));
    }
    if let Some(ref ao) = ext.serve_options.allow_origins {
        map.insert("--allow-origins".to_string(), Value::String(ao.clone()));
    }
    if ext.serve_options.trust_proxy {
        map.insert("--trust-proxy".to_string(), Value::Bool(true));
    }
    if let Some(ref tok) = ext.serve_options.serve_token {
        map.insert("--serve-token".to_string(), Value::String(tok.clone()));
    }
    if let Some(ref hdr) = ext.serve_options.serve_header {
        map.insert("--serve-header".to_string(), Value::String(hdr.clone()));
    }
    if ext.serve_options.auto_rollover {
        map.insert("--auto-rollover".to_string(), Value::Bool(true));
    }
    if let Some(ref host_mode) = ext.serve_options.host_mode {
        map.insert("--host-mode".to_string(), Value::String(host_mode.clone()));
    }
    if let Some(ref surfaces) = ext.serve_options.surfaces {
        map.insert("--surfaces".to_string(), Value::String(surfaces.clone()));
    }
    if ext.live_local.enabled {
        map.insert("--live-local".to_string(), Value::Bool(true));
        if let Some(ref cm) = ext.live_local.command_manifest {
            map.insert("--command-manifest".to_string(), Value::String(cm.clone()));
        }
        if ext.live_local.allow_live_writes {
            map.insert("--allow-live-writes".to_string(), Value::Bool(true));
        }
    }
    map
}

const INLINE_PAYLOAD_ENV_LIMIT_BYTES: usize = 16 * 1024;

struct PayloadTempFile(PathBuf);

impl Drop for PayloadTempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn write_private_payload_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut file = opts.open(path)?;
    file.write_all(bytes)?;
    file.flush()
}

fn attach_payload_env(
    cmd: &mut Command,
    child_env: &BTreeMap<String, String>,
    payload_str: String,
) -> Option<PayloadTempFile> {
    // Linux limits any single env var to MAX_ARG_STRLEN (128 KiB) and Windows to ~32 KiB.
    // Pass larger payloads via PDD_RUNTIME_PAYLOAD_FILE (read by runtime-runner.mjs).
    if payload_str.len() <= INLINE_PAYLOAD_ENV_LIMIT_BYTES {
        cmd.env("PDD_RUNTIME_PAYLOAD", payload_str);
        return None;
    }
    let tmp_dir = child_env
        .get("TMPDIR")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let path = tmp_dir.join(format!("pdd-runtime-payload-{}.json", uuid::Uuid::new_v4()));
    if write_private_payload_file(&path, payload_str.as_bytes()).is_ok() {
        cmd.env("PDD_RUNTIME_PAYLOAD_FILE", &path);
        return Some(PayloadTempFile(path));
    }
    cmd.env("PDD_RUNTIME_PAYLOAD", payload_str);
    None
}

#[cfg(unix)]
fn attach_payload_pipe(cmd: &mut Command) -> io::Result<(io::PipeReader, io::PipeWriter)> {
    use std::os::fd::AsRawFd;
    use std::os::unix::process::CommandExt;
    let (reader, writer) = io::pipe()?;
    let source = reader.as_raw_fd();
    let target = if source == 63 { 62 } else { 63 };
    cmd.env("PDD_RUNTIME_PAYLOAD_FD", target.to_string());
    // The reader stays open in the parent until spawn completes. The child
    // inherits just the duplicate and closes it after consuming the snapshot.
    unsafe {
        cmd.pre_exec(move || {
            if libc::dup2(source, target) < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    Ok((reader, writer))
}

fn spawn_runner(
    bridge: &BridgeEnv,
    subcommand: &str,
    cwd: &Path,
    payload: &Value,
    json_stdout: bool,
    suppress_stdout: bool,
    inherit_all_stdio: bool,
) -> i32 {
    // The Rust router has already selected hosted execution. The separate
    // opt-in Client JIT bridge is the only caller that may install a compiler.
    let mut payload = payload.clone();
    if matches!(subcommand, "check" | "try" | "call" | "mcp") {
        payload["interpreter_only"] = Value::Bool(true);
    }
    let payload_str = serde_json::to_string(&payload).unwrap_or_else(|_| "{}".to_string());
    let mut cmd = Command::new(&bridge.node);
    cmd.arg(&bridge.runner)
        .arg(subcommand)
        .env_clear()
        .envs(&bridge.child_env)
        .current_dir(cwd);
    for key in [
        "PDD_RUNTIME_PAYLOAD_FD",
        "PDD_RUNTIME_PAYLOAD_STDIN",
        "PDD_RUNTIME_PAYLOAD_FILE",
        "PDD_RUNTIME_PAYLOAD",
    ] {
        cmd.env_remove(key);
    }
    if subcommand == "try" {
        cmd.env_remove("PDD_JIT_SHELL_CONTEXT");
        cmd.env_remove("PDD_JIT_SHELL_DISABLED");
    }
    #[cfg(unix)]
    let (payload_reader, payload_writer) = if subcommand == "check"
        || subcommand == "call"
        || payload["compiled_scenarios"]
            .as_object()
            .is_some_and(|files| !files.is_empty())
    {
        match attach_payload_pipe(&mut cmd) {
            Ok((reader, writer)) => (Some(reader), Some(writer)),
            Err(err) => {
                write_err(&format!(
                    "Could not allocate hosted scenario transport: {err}\n"
                ));
                return 5;
            }
        }
    } else {
        (None, None)
    };
    #[cfg(not(unix))]
    let (payload_reader, payload_writer): (Option<io::PipeReader>, Option<io::PipeWriter>) =
        (None, None);
    let _payload_guard = if payload_writer.is_none() {
        attach_payload_env(&mut cmd, &bridge.child_env, payload_str.clone())
    } else {
        None
    };

    if inherit_all_stdio {
        cmd.stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit());
    } else {
        cmd.stdin(Stdio::inherit())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
    }
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(err) => {
            write_err(&format!(
                "Could not start PDD runtime bridge: {}\n",
                redact_secrets(&err.to_string(), &[])
            ));
            return 5;
        }
    };

    drop(payload_reader);
    // Drain both output streams while the child reads large snapshots.
    let sender = payload_writer
        .map(|mut pipe| thread::spawn(move || pipe.write_all(payload_str.as_bytes())));
    if inherit_all_stdio {
        if let Some(sender) = sender {
            let _ = sender.join();
        }
        return child
            .wait()
            .ok()
            .and_then(|status| status.code())
            .unwrap_or(1);
    }

    let stderr = child.stderr.take().expect("piped stderr");
    let capture_story_rows = bridge.report_plan.is_some();
    let capture_measured = bridge.measured_output.is_some();
    let stderr_thread =
        thread::spawn(move || capture_story_results(stderr, capture_story_rows, capture_measured));
    let stdout = child.stdout.take().expect("piped stdout");
    let capture_check_output = bridge.check_output.is_some();
    let stdout_thread = thread::spawn(move || {
        let mut reader = stdout;
        if json_stdout && (!suppress_stdout || capture_check_output) {
            let mut raw = Vec::new();
            let _ = reader.read_to_end(&mut raw);
            return raw;
        } else if suppress_stdout {
            let _ = io::copy(&mut reader, &mut io::sink());
        } else {
            forward_lines(reader, io::stdout());
        }
        Vec::new()
    });
    if let Some(sender) = sender {
        let _ = sender.join();
    }
    let code = child
        .wait()
        .ok()
        .and_then(|status| status.code())
        .unwrap_or(1);
    let stdout = stdout_thread.join().unwrap_or_default();
    let (receipt, measured) = stderr_thread.join().unwrap_or((None, None));
    if let (Some(slot), Some(raw)) = (bridge.measured_output.as_ref(), measured) {
        if let Ok(mut guard) = slot.lock() {
            *guard = Some(raw);
        }
    }
    let mut output = stdout;
    if json_stdout {
        if let (Some(plan), Some(rows)) = (bridge.report_plan.as_ref(), receipt) {
            output = report_story_results(plan, &rows, output);
        }
        if let Some(slot) = bridge.check_output.as_ref() {
            if let Ok(mut guard) = slot.lock() {
                *guard = String::from_utf8(output.clone()).ok();
            }
        }
    }
    if !suppress_stdout && !output.is_empty() {
        let mut writer = io::stdout().lock();
        if json_stdout {
            let _ = writer.write_all(&output);
        } else {
            forward_lines(output.as_slice(), &mut writer);
        }
        let _ = writer.flush();
    }
    code
}

fn report_story_results(plan: &ReportingPlan, rows: &[Value], output: Vec<u8>) -> Vec<u8> {
    let mut results = RunResults::default();
    for row in rows {
        let Some(path) = row["test"].as_str() else {
            continue;
        };
        let Some(checks) = plan.files.get(path) else {
            continue;
        };
        let all_passed = !checks.is_empty()
            && row["checks"]["passed"].as_u64() == Some(checks.len() as u64)
            && row["checks"]["total"].as_u64() == Some(checks.len() as u64);
        let state = match row["state"].as_str() {
            Some("passed") if all_passed => Verdict::Passed,
            Some("failed") => Verdict::Failed,
            _ => Verdict::Partial,
        };
        results.files.insert(path.to_string(), state);
        let actual = row["all_checks"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        let mut used = vec![false; actual.len()];
        for check in checks {
            let matches = |result: &Value| {
                result["step_id"].as_str() == Some(check.step_id.as_str())
                    && ((result["target"].as_str() == Some(check.target.as_str())
                        && result["path"].as_str() == Some(check.path.as_str()))
                        || (check.html
                            && result["target"].as_str().is_some_and(|target| {
                                target == "result" || target.starts_with("html")
                            })))
                    && result["criterion_id"]
                        .as_str()
                        .is_some_and(|id| id == check.wire_id || id == check.name)
            };
            let recorded = actual
                .iter()
                .enumerate()
                .find(|(index, value)| !used[*index] && matches(value))
                .and_then(|(index, value)| {
                    used[index] = true;
                    value["passed"].as_bool()
                });
            let failed = row["failed_checks"]
                .as_array()
                .is_some_and(|failed| failed.iter().any(matches));
            let verdict = match recorded {
                Some(true) => Verdict::Passed,
                Some(false) => Verdict::Failed,
                None if failed => Verdict::Failed,
                None if all_passed && state == Verdict::Passed => Verdict::Passed,
                None => Verdict::Partial,
            };
            results
                .checks
                .insert((path.to_string(), check.step, check.check), verdict);
        }
    }
    let stories = summarize(plan, &results);
    if stories.is_empty() {
        return output;
    }
    let Ok(mut body) = serde_json::from_slice::<Value>(&output) else {
        return output;
    };
    body["stories"] = json!(stories);
    format!("{body}\n").into_bytes()
}

fn hosted_refusal(problem: &pdd_core::discovery::PreflightProblem) -> Value {
    let mut result = json!(problem);
    result["message"] = json!(problem
        .message()
        .replace(": invalid JSON:", ": not valid JSON:"));
    result
}

pub fn run_check(
    cwd: &Path,
    words: &[String],
    opts: &CheckOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let ext = CheckOptionsExt {
        base: opts.clone(),
        ..CheckOptionsExt::default()
    };
    run_check_ext(cwd, words, &ext, env)
}

pub use verification::CapturedCheckRun;

pub fn run_check_ext_captured(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> CapturedCheckRun {
    let verification = verification::capture_verification_run(cwd, words, ext);
    let receipt = verification.as_ref().and_then(|_| {
        let path =
            std::env::temp_dir().join(format!("pdd-verification-{}.json", uuid::Uuid::new_v4()));
        write_private_payload_file(&path, b"").ok()?;
        Some(PayloadTempFile(path))
    });
    let failed_receipt = verification.as_ref().and_then(|_| {
        let path =
            std::env::temp_dir().join(format!("pdd-failed-stories-{}.json", uuid::Uuid::new_v4()));
        write_private_payload_file(&path, b"").ok()?;
        Some(PayloadTempFile(path))
    });
    let output = ext.base.json.then(CheckOutput::default);
    let code = run_check_command(
        cwd,
        words,
        ext,
        env,
        receipt.as_ref(),
        failed_receipt.as_ref(),
        output.as_ref().map(|slot| (slot.clone(), None)),
    );
    let passed_tests = if code == 0 {
        receipt
            .as_ref()
            .and_then(|r| fs::read(&r.0).ok())
            .and_then(|raw| serde_json::from_slice::<BTreeSet<String>>(&raw).ok())
            .unwrap_or_default()
    } else {
        BTreeSet::new()
    };
    let (failed_tests, failed_stories) = if code == 1 {
        read_failed_receipt(failed_receipt.as_ref())
    } else {
        (BTreeSet::new(), BTreeSet::new())
    };
    let stdout = output
        .and_then(Arc::into_inner)
        .and_then(|slot| slot.into_inner().ok())
        .flatten();
    CapturedCheckRun {
        exit_code: code,
        stdout,
        passed_tests,
        failed_tests,
        failed_stories,
        verification,
    }
}

pub fn run_check_ext(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> i32 {
    if ext.suppress_stdout {
        return run_check_command(cwd, words, ext, env, None, None, None);
    }
    let mut captured = run_check_ext_captured(cwd, words, ext, env);
    if captured.exit_code == 0 {
        captured.save_prompt_verification();
    } else if captured.exit_code == 1 {
        captured.save_prompt_failure();
    }
    captured.exit_code
}

const NON_ORDINARY_CHECK_FLAGS: &[&str] = &[
    "--step",
    "--lf",
    "--retry",
    "--request",
    "--read",
    "--reconcile",
    "--reconcile-stale",
    "--screen",
    "--drawing",
    "--affected",
    "--journeys",
    "--files",
    "--explain-bindings",
    "--live-local",
];

fn is_ordinary_check(options_map: &Map<String, Value>) -> bool {
    !NON_ORDINARY_CHECK_FLAGS
        .iter()
        .any(|flag| options_map.contains_key(*flag))
}

fn is_client_narrowed_check(ext: &CheckOptionsExt, single_story_lf: bool) -> bool {
    ext.base.affected || ext.base.journeys.is_some() || (ext.base.last_failed && !single_story_lf)
}

fn is_scoped_files_check(
    ext: &CheckOptionsExt,
    options_map: &Map<String, Value>,
    client_narrows: bool,
) -> bool {
    ext.base.files
        && !client_narrows
        && !ext.base.lint_only
        && !ext.base.local_only
        && !ext.base.remote
        && !ext.base.scenario_only
        && !NON_ORDINARY_CHECK_FLAGS
            .iter()
            .filter(|&&flag| flag != "--files")
            .any(|flag| options_map.contains_key(*flag))
}

fn read_failed_receipt(receipt: Option<&PayloadTempFile>) -> (BTreeSet<String>, BTreeSet<String>) {
    let Some(file) = receipt else {
        return (BTreeSet::new(), BTreeSet::new());
    };
    let Some(val) = fs::read(&file.0)
        .ok()
        .and_then(|raw| serde_json::from_slice::<Value>(&raw).ok())
    else {
        return (BTreeSet::new(), BTreeSet::new());
    };
    let tests: BTreeSet<String> = val
        .get("tests")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_string)
        .collect();
    let stories: BTreeSet<String> = val
        .get("stories")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_string)
        .collect();
    (tests, stories)
}

fn run_check_command(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
    receipt: Option<&PayloadTempFile>,
    failed_receipt: Option<&PayloadTempFile>,
    check_output: Option<(CheckOutput, Option<CheckOutput>)>,
) -> i32 {
    let refusal_slot = check_output.as_ref().map(|(s, _)| s.clone());
    if ext.retry_unresolved.is_some() {
        write_err(RETRY_UNRESOLVED_UNSUPPORTED);
        return 2;
    }
    if ext.base.last_failed && (ext.base.fresh || ext.base.cache_clear) {
        write_err(LF_CACHE_RESET_UNSUPPORTED);
        return 2;
    }
    if ext.base.single_request {
        let o = &ext.base;
        let conflict = if o.lint_only || o.remote {
            Some("--lint")
        } else if o.local_only {
            Some("--local")
        } else if o.files {
            Some("--files")
        } else if o.read.is_some() {
            Some("--read")
        } else if o.retry.is_some() {
            Some("--retry")
        } else if o.reconcile.is_some() {
            Some("--reconcile")
        } else if o.reconcile_stale {
            Some("--reconcile-stale")
        } else if o.explain_bindings {
            Some("--explain-bindings")
        } else {
            None
        };
        if let Some(flag) = conflict {
            write_err(&format!(
                "--single-request requires a new Check and cannot be combined with {flag}.\n"
            ));
            return 2;
        }
    }
    if !ext.base.steps.is_empty() {
        if ext.base.steps.iter().any(|s| s.trim().is_empty()) {
            write_err("--step needs one or more nonblank step IDs.\n");
            return 2;
        }
        let o = &ext.base;
        if o.lint_only
            || o.local_only
            || o.remote
            || o.affected
            || o.affected_base_sha.is_some()
            || o.journeys.is_some()
            || o.files
            || o.explain_bindings
            || o.read.is_some()
            || o.retry.is_some()
            || o.reconcile.is_some()
            || o.reconcile_stale
            || o.last_failed
            || o.fresh
            || o.cache_clear
            || ext.live_local.enabled
        {
            write_err(STEP_MODE_UNSUPPORTED);
            return 2;
        }
        if words.len() != 1 {
            write_err(STEP_TARGET_REQUIRED);
            return 2;
        }
    }
    let (policy_root, runtime_policy) = match load_runtime_policy_for_cwd(cwd) {
        Ok(loaded) => loaded,
        Err(err) => {
            if ext.suppress_stdout && ext.base.json {
                if let Some(slot) = refusal_slot.as_ref() {
                    let payload = json!({
                        "exit_code": err.exit_code(),
                        "ok": false,
                        "rows": [],
                        "problems": [{
                            "path": "pdd.json",
                            "code": err.code(),
                            "section": "runtime",
                            "message": err.message(),
                        }],
                    });
                    if let Ok(mut guard) = slot.lock() {
                        *guard = Some(format!("{payload}\n"));
                    }
                    return err.exit_code();
                }
            }
            return write_runtime_scope_error(&err, ext.base.json);
        }
    };
    let non_path_words = ext.base.read.is_some()
        || ext.base.retry.is_some()
        || ext.base.reconcile.is_some()
        || ext.base.reconcile_stale;
    if !non_path_words {
        if let Err(err) = validate_explicit_words_against_runtime_policy(
            &policy_root,
            cwd,
            words,
            &runtime_policy,
        ) {
            if ext.suppress_stdout && ext.base.json {
                if let Some(slot) = refusal_slot.as_ref() {
                    let payload = json!({
                        "exit_code": err.exit_code(),
                        "ok": false,
                        "rows": [],
                        "problems": [{
                            "path": "pdd.json",
                            "code": err.code(),
                            "section": "runtime",
                            "message": err.message(),
                        }],
                    });
                    if let Ok(mut guard) = slot.lock() {
                        *guard = Some(format!("{payload}\n"));
                    }
                    return err.exit_code();
                }
            }
            return write_runtime_scope_error(&err, ext.base.json);
        }
    }
    let state_needs_write =
        !(ext.base.files || ext.base.explain_bindings || ext.base.read.is_some());
    let mut bridge = match prepare_bridge(cwd, env, true, state_needs_write, !state_needs_write) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_err(&format!("{msg}\n"));
            return code;
        }
    };
    if let Some((summary, measured)) = check_output {
        bridge.check_output = Some(summary);
        bridge.measured_output = measured;
    }
    let (options_map, extra_word) = build_check_options_json(ext);
    let mut final_words = words.to_vec();
    if let Some(w) = extra_word {
        if !final_words.iter().any(|x| x == &w) {
            final_words.push(w);
        }
    }
    // A saved pass has no measured values, so a comparison always asks the service.
    let cache = !ext.base.scenario_only
        && !ext.base.fresh
        && ext.base.steps.is_empty()
        && bridge.measured_output.is_none();
    let mut partial_tests = BTreeSet::new();
    let mut compiled_scenarios = Map::new();
    let mut authored_line_counts = Map::new();
    let mut criterion_names = BTreeMap::new();
    let mut authored_ids = BTreeMap::new();
    if let Some(root) = git_root(cwd) {
        use pdd_core::discovery::scenario_cmds::normalize_selection_words;
        use pdd_core::discovery::select_tests;
        use pdd_core::discovery::story_plan::{plan, PlanOptions, NAMED_CRITERIA_WARNING};
        let root = fs::canonicalize(&root).unwrap_or(root);
        if let Ok(found) =
            discover_project_with_runtime_policy(&root, final_words.is_empty(), &runtime_policy)
        {
            let normalized = normalize_selection_words(&final_words, cwd, &root, &found);
            let selection = select_tests(&found, &normalized);
            let selected: Vec<_> = selection.selected().iter().collect();
            let is_step = !ext.base.steps.is_empty();
            let ordinary = is_ordinary_check(&options_map);
            // A refused compact scenario has no compiled overlay. Delegating it
            // would diagnose the raw document as a malformed canonical scenario.
            // Client-narrowed runs (--affected, --journeys, or multi-Story --lf) may
            // drop a malformed scenario in the runtime client, so only refuse or
            // scope planning when the bridge owns the final selection. Two tests
            // without a Story (story_path == None) are unrelated and never count as
            // one Story.
            let single_story_lf = ext.base.last_failed
                && !ext.base.files
                && !ext.base.explain_bindings
                && ext.base.read.is_none()
                && ext.base.retry.is_none()
                && ext.base.reconcile.is_none()
                && !ext.base.reconcile_stale
                && selected
                    .first()
                    .and_then(|first| first.story_path())
                    .is_some_and(|story| {
                        selected.iter().all(|test| test.story_path() == Some(story))
                    });
            let client_narrows = is_client_narrowed_check(ext, single_story_lf);
            let scoped_files = is_scoped_files_check(ext, &options_map, client_narrows);
            let live_local_direct = ext.live_local.enabled
                && !ext.base.files
                && !ext.base.explain_bindings
                && ext.base.read.is_none()
                && ext.base.retry.is_none()
                && ext.base.reconcile.is_none()
                && !ext.base.reconcile_stale;
            let refused_binding = !client_narrows
                && (scoped_files || is_step || single_story_lf || live_local_direct)
                && selected.iter().any(|test| {
                    test.short_refusal()
                        .is_some_and(|r| r.code() == "invalid-simulation-binding")
                });
            let all: Vec<_>;
            let plan_selection = if ordinary || is_step || scoped_files || refused_binding {
                &selected
            } else {
                all = found.tests().iter().collect();
                &all
            };
            let plan = plan(
                &found,
                plan_selection,
                PlanOptions {
                    include_documents: true,
                    explicit_file: ordinary
                        && matches!(normalized.as_slice(), [word] if word.ends_with(".json")),
                },
            );
            if ordinary && !normalized.is_empty() {
                for story in plan.stories.values() {
                    if story.members.iter().any(|path| !plan.files[path].selected) {
                        partial_tests.extend(
                            story
                                .members
                                .iter()
                                .filter(|path| plan.files[*path].selected)
                                .cloned(),
                        );
                    }
                }
            }
            if ordinary || refused_binding {
                if ordinary && plan.named_criteria_warning() {
                    write_err(&format!("Warning: {NAMED_CRITERIA_WARNING}\n"));
                }
                let problems: Vec<_> = plan
                    .files
                    .values()
                    .filter(|file| file.selected)
                    .flat_map(|file| file.inspection.refusals().iter())
                    .cloned()
                    .chain(
                        plan.stories
                            .keys()
                            .filter(|_| ordinary)
                            .filter_map(|path| plan.coverage_problem(path)),
                    )
                    .collect();
                if !problems.is_empty() {
                    if ext.base.json {
                        let rows: Vec<_> = plan
                            .files
                            .values()
                            .filter(|file| file.selected)
                            .filter_map(|file| {
                                let refusals: Vec<_> = file
                                    .inspection
                                    .refusals()
                                    .iter()
                                    .cloned()
                                    .chain(
                                        file.test
                                            .story_path()
                                            .filter(|_| ordinary)
                                            .and_then(|story| plan.coverage_problem(story)),
                                    )
                                    .map(|problem| hosted_refusal(&problem))
                                    .collect();
                                (!refusals.is_empty()).then(|| {
                                    json!({
                                        "story": file.test.story(), "test": file.test.path(),
                                        "state": "refused", "refusals": refusals,
                                    })
                                })
                            })
                            .collect();
                        let mut report = json!({
                            "exit_code": 4, "rows": rows,
                            "problems": problems.iter().map(hosted_refusal).collect::<Vec<_>>(),
                        });
                        if ext.base.scenario_only {
                            report["scenario_only"] = json!(true);
                            report["scenario_passed"] = json!(false);
                            report["story_passed"] = json!(false);
                            report["partial_story"] = json!(!partial_tests.is_empty());
                            report["summary_line"] = json!("Check did not complete.");
                        }
                        let rendered = format!("{report}\n");
                        if ext.suppress_stdout {
                            if let Some(slot) = &refusal_slot {
                                if let Ok(mut guard) = slot.lock() {
                                    *guard = Some(rendered);
                                }
                            }
                        } else {
                            let _ = write_stdout_epipe_safe(&rendered);
                        }
                    } else {
                        for problem in problems {
                            write_err(&format!(
                                "{} [{}]: {}\n",
                                problem.path(),
                                problem.code(),
                                problem
                                    .message()
                                    .replace(": invalid JSON:", ": not valid JSON:")
                            ));
                        }
                    }
                    return 4;
                }
            }
            if ordinary
                && !ext.base.lint_only
                && (matches!(normalized.as_slice(), [word] if word.ends_with(".json"))
                    || plan.files.values().any(|file| !file.legacy()))
            {
                let reporting = plan.reporting();
                if !reporting.files.is_empty() {
                    bridge.report_plan = Some(reporting);
                }
            }
            for (path, story) in plan.stories {
                if let Some(text) = story.hosted_text {
                    compiled_scenarios.insert(
                        root.join(path).to_string_lossy().into_owned(),
                        Value::String(text),
                    );
                }
            }
            for (path, file) in plan.files {
                let lines = file
                    .authored
                    .as_deref()
                    .map(pdd_core::discovery::count_text_lines)
                    .unwrap_or_else(|| file.test.raw_line_count());
                authored_line_counts.insert(path.clone(), Value::from(lines));
                if !file.legacy() {
                    criterion_names.extend(file.names_by_id.clone());
                } else if bridge.measured_output.is_some() {
                    authored_ids.insert(path.clone(), file.authored_ids());
                }
                if let Some(compiled) = file.hosted_document() {
                    compiled_scenarios.insert(
                        root.join(path).to_string_lossy().into_owned(),
                        Value::String(compiled),
                    );
                }
            }
        }
    }
    let repo_metadata = resolve_repo_metadata(cwd, env, ext.base.no_repo_metadata);
    let arch_graph_path = if arch_graph::should_attach_check_arch_graph(&ext.base) {
        arch_graph::prepare_arch_graph(cwd, &runtime_policy)
    } else {
        None
    };
    let mut payload = json!({
        "cwd": cwd.to_string_lossy(),
        "words": final_words,
        "options": options_map,
        "cache": cache && partial_tests.is_empty(),
        "partial_story_tests": partial_tests,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": compiled_scenarios,
        "authored_line_counts": authored_line_counts,
        "verification_receipt": receipt.map(|receipt| &receipt.0),
        "failed_stories_receipt": failed_receipt.map(|receipt| &receipt.0),
        "criterion_names": criterion_names,
        "report_story_results": bridge.report_plan.is_some(),
        "report_measured_checks": bridge.measured_output.is_some(),
        "authored_ids": authored_ids,
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
        "terminal_output": io::IsTerminal::is_terminal(&io::stdout()) && io::IsTerminal::is_terminal(&io::stderr()),
    });
    if let (Some(map), Some(path)) = (payload.as_object_mut(), arch_graph_path) {
        map.insert("arch_graph_path".to_string(), Value::String(path));
    }
    let check_allows_real_code = !ext.live_local.enabled
        && !ext.base.lint_only
        && !ext.base.local_only
        && !ext.base.files
        && !ext.base.explain_bindings
        && ext.base.read.is_none();
    if check_allows_real_code {
        if let Some(handoff) = ext.real_code.as_ref().filter(|h| h.is_valid(false)) {
            if let (Some(map), Ok(val)) = (payload.as_object_mut(), serde_json::to_value(handoff)) {
                map.insert("real_code".to_string(), val);
                if let Ok(exe) = std::env::current_exe() {
                    map.insert(
                        "host_executable".to_string(),
                        Value::String(exe.to_string_lossy().into_owned()),
                    );
                }
            }
        }
    }
    // Agent timing reads its logs while the test runs, and sends them only if the runner
    // really submitted a hosted check (it creates the marker file then).
    let timing = home_dir(env).and_then(|home| {
        crate::agent_timing_sync::start(cwd, env, &home, crate::client::auth::read_gh_token)
    });
    if let Some(t) = &timing {
        let (key, value) = t.marker_env();
        bridge.child_env.insert(key, value);
    }
    let code = spawn_runner(
        &bridge,
        "check",
        cwd,
        &payload,
        ext.base.json,
        ext.suppress_stdout,
        false,
    );
    if let Some(t) = timing {
        let _ = t.finish(crate::agent_timing_sync::EXIT_WAIT);
    }
    code
}

fn home_dir(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    pdd_infra::subprocess::lookup_env_ci(env, "HOME")
        .or_else(|| pdd_infra::subprocess::lookup_env_ci(env, "USERPROFILE"))
        .map(str::trim)
        .filter(|h| !h.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
}

pub fn run_request_mode(
    req_id: &str,
    as_json: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    let bridge = match prepare_bridge(cwd, env, true, false, true) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_err(&format!("{msg}\n"));
            return code;
        }
    };
    let payload = json!({
        "cwd": cwd.to_string_lossy(),
        "request_id": req_id,
        "json": as_json,
        "client_version": CLIENT_VERSION,
    });
    spawn_runner(&bridge, "request", cwd, &payload, as_json, false, false)
}

pub fn run_try(
    cwd: &Path,
    words: &[String],
    opts: &TryOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let ext = TryOptionsExt {
        base: opts.clone(),
        ..TryOptionsExt::default()
    };
    run_try_ext(cwd, words, &ext, env)
}

fn is_app_map_operand(word: &str) -> bool {
    word.rsplit(['/', '\\'])
        .next()
        .unwrap_or(word)
        .eq_ignore_ascii_case("app-map.json")
}

pub fn run_try_ext(
    cwd: &Path,
    words: &[String],
    ext: &TryOptionsExt,
    env: &BTreeMap<String, String>,
) -> i32 {
    if words.iter().any(|w| is_app_map_operand(w)) {
        write_err("app-map.json was removed; pass a .prompt.md, Story, or . target instead.\n");
        return 2;
    }
    if ext.base.product && words.iter().any(|w| w.ends_with(".prompt.md")) {
        write_err("--product runs the product map; omit prompt files.\n");
        return 2;
    }
    let (policy_root, runtime_policy) = match load_runtime_policy_for_cwd(cwd) {
        Ok(loaded) => loaded,
        Err(err) => return write_runtime_scope_error(&err, false),
    };
    if let Some(first_word) = words.first() {
        if let Err(err) = validate_explicit_words_against_runtime_policy(
            &policy_root,
            cwd,
            std::slice::from_ref(first_word),
            &runtime_policy,
        ) {
            return write_runtime_scope_error(&err, false);
        }
    }
    let bridge = match prepare_bridge(cwd, env, true, true, ext.base.quiet) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_err(&format!("{msg}\n"));
            return code;
        }
    };
    if ext.serve_options.host_mode.is_some() || ext.serve_options.surfaces.is_some() {
        if let Err(msg) = verify_runner_supports_managed_serve(&bridge.runner) {
            write_err(&format!("{msg}\n"));
            return 5;
        }
    }
    let options_map = build_try_options_json(ext, words, env);
    let overlay = collect_scenario_overlay(cwd);
    let repo_metadata = resolve_repo_metadata(cwd, env, ext.base.no_repo_metadata);
    let arch_graph_path = if arch_graph::should_attach_try_arch_graph(&ext.base) {
        arch_graph::prepare_arch_graph(cwd, &runtime_policy)
    } else {
        None
    };
    let mut payload = json!({
        "cwd": cwd.to_string_lossy(),
        "words": words,
        "options": options_map,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": overlay.compiled_scenarios,
        "authored_line_counts": overlay.authored_line_counts,
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
        "terminal_output": io::IsTerminal::is_terminal(&io::stdout()) && io::IsTerminal::is_terminal(&io::stderr()),
    });
    if let (Some(map), Some(path)) = (payload.as_object_mut(), arch_graph_path) {
        map.insert("arch_graph_path".to_string(), Value::String(path));
    }
    let is_ci = env
        .get("CI")
        .is_some_and(|v| !v.is_empty() && v != "0" && !v.eq_ignore_ascii_case("false"));
    let allow_unverified = ext.allow_unverified_real_code && !is_ci;
    if !ext.live_local.enabled {
        if let Some(handoff) = ext
            .real_code
            .as_ref()
            .filter(|h| h.is_valid(allow_unverified))
        {
            if let (Some(map), Ok(val)) = (payload.as_object_mut(), serde_json::to_value(handoff)) {
                map.insert("real_code".to_string(), val);
                if allow_unverified {
                    map.insert("real_code_dev".to_string(), Value::Bool(true));
                }
                if let Ok(exe) = std::env::current_exe() {
                    map.insert(
                        "host_executable".to_string(),
                        Value::String(exe.to_string_lossy().into_owned()),
                    );
                }
            }
        }
    }
    if let (Some(map), Some(ctx)) = (payload.as_object_mut(), ext.jit_shell.as_ref()) {
        if let Ok(val) = serde_json::to_value(ctx) {
            map.insert("jit_shell".to_string(), val);
        }
    }
    let interactive_door =
        should_use_interactive_door(ext, env, io::IsTerminal::is_terminal(&io::stdin()));
    spawn_runner(
        &bridge,
        "try",
        cwd,
        &payload,
        false,
        false,
        interactive_door,
    )
}

/// A spawned `@promptdriven/runtime-client` `mcp` child process with piped stdio,
/// keeping any temporary payload file alive for the lifetime of the child.
pub struct SpawnedMcpChild {
    pub child: std::process::Child,
    _payload_guard: Option<PayloadTempFile>,
    _payload_sender: Option<thread::JoinHandle<io::Result<()>>>,
}

/// Fail-closed runtime policy preflight for `pdd mcp` before reading stdio frames.
/// Rejects symlinked or invalid `pdd.json` with exit code 4 (`runtime-config-unsafe`).
pub fn preflight_mcp_runtime_policy(cwd: &Path) -> Result<(), i32> {
    match load_runtime_policy_for_cwd(cwd) {
        Ok(_) => Ok(()),
        Err(err) => Err(write_runtime_scope_error(&err, false)),
    }
}

/// Spawn the downstream `@promptdriven/runtime-client` `mcp` server with piped stdin/stdout
/// so the native Rust MCP multiplexer can relay `try_*` tool calls while serving `pdd_*`
/// tools natively.
pub fn spawn_mcp_child(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<SpawnedMcpChild, (i32, String)> {
    let (_, runtime_policy) = load_runtime_policy_for_cwd(cwd).map_err(|err| {
        let msg = format!("{}: {}", err.code(), err.message());
        (4, msg)
    })?;
    let root = git_root(cwd);
    let overlay = root
        .as_deref()
        .map(|path| collect_scenario_overlay_for_root(path, true))
        .unwrap_or_default();
    let bridge = prepare_bridge(cwd, env, true, true, false)?;
    let repo_metadata = resolve_repo_metadata(cwd, env, false);
    let mut payload = json!({
        "cwd": cwd.to_string_lossy(),
        "snapshot_executable": std::env::current_exe().ok(),
        "root": root,
        "words": [],
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": overlay.compiled_scenarios,
        "authored_line_counts": overlay.authored_line_counts,
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
        "interpreter_only": true,
    });
    let payload_str = serde_json::to_string(&payload).unwrap_or_else(|_| "{}".to_string());
    let mut cmd = Command::new(&bridge.node);
    cmd.arg(&bridge.runner)
        .arg("mcp")
        .env_clear()
        .envs(&bridge.child_env)
        .current_dir(cwd);
    for key in [
        "PDD_RUNTIME_PAYLOAD_FD",
        "PDD_RUNTIME_PAYLOAD_STDIN",
        "PDD_RUNTIME_PAYLOAD_FILE",
        "PDD_RUNTIME_PAYLOAD",
    ] {
        cmd.env_remove(key);
    }
    #[cfg(unix)]
    let (payload_reader, payload_writer) = match attach_payload_pipe(&mut cmd) {
        Ok((reader, writer)) => (Some(reader), Some(writer)),
        Err(err) => {
            return Err((
                5,
                format!("Could not allocate hosted scenario transport: {err}"),
            ));
        }
    };
    #[cfg(not(unix))]
    let (payload_reader, payload_writer): (Option<io::PipeReader>, Option<io::PipeWriter>) =
        (None, None);
    let payload_guard = if payload_writer.is_none() {
        attach_payload_env(&mut cmd, &bridge.child_env, payload_str.clone())
    } else {
        None
    };
    let _ = &mut payload;
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
    let child = cmd.spawn().map_err(|err| {
        (
            5,
            format!(
                "Could not start PDD runtime bridge: {}",
                redact_secrets(&err.to_string(), &[])
            ),
        )
    })?;
    drop(payload_reader);
    let payload_sender = payload_writer
        .map(|mut pipe| thread::spawn(move || pipe.write_all(payload_str.as_bytes())));
    Ok(SpawnedMcpChild {
        child,
        _payload_guard: payload_guard,
        _payload_sender: payload_sender,
    })
}

pub fn run_mcp(cwd: &Path, env: &BTreeMap<String, String>) -> i32 {
    let (_, runtime_policy) = match load_runtime_policy_for_cwd(cwd) {
        Ok(loaded) => loaded,
        Err(err) => return write_runtime_scope_error(&err, false),
    };
    let root = git_root(cwd);
    let overlay = root
        .as_deref()
        .map(|path| collect_scenario_overlay_for_root(path, true))
        .unwrap_or_default();
    // The running MCP host requests a fresh offline snapshot before saving.
    if env
        .get("PDD_INTERNAL_MCP_SNAPSHOT")
        .is_some_and(|v| v == "1")
    {
        return if serde_json::to_writer(io::stdout().lock(), &overlay.compiled_scenarios).is_ok() {
            0
        } else {
            1
        };
    }
    let bridge = match prepare_bridge(cwd, env, true, true, false) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_err(&format!("{msg}\n"));
            return code;
        }
    };
    let repo_metadata = resolve_repo_metadata(cwd, env, false);
    let payload = json!({
        "cwd": cwd.to_string_lossy(),
        "snapshot_executable": std::env::current_exe().ok(),
        "root": root,
        "words": [],
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": overlay.compiled_scenarios,
        "authored_line_counts": overlay.authored_line_counts,
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
    });
    spawn_runner(&bridge, "mcp", cwd, &payload, false, false, true)
}

pub fn run_jobs(env: &BTreeMap<String, String>) -> i32 {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let bridge = match prepare_bridge(&cwd, env, true, false, true) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_err(&format!("{msg}\n"));
            return code;
        }
    };
    let payload = json!({
        "cwd": cwd.to_string_lossy(),
        "client_version": CLIENT_VERSION,
    });
    spawn_runner(&bridge, "jobs", &cwd, &payload, false, false, false)
}

pub fn read_saved_story_evidence(
    input: &SavedStoryEvidenceInput<'_>,
    env: &BTreeMap<String, String>,
) -> SavedStoryEvidenceReply {
    let bridge = match prepare_bridge(input.root, env, true, false, true) {
        Ok(b) => b,
        Err((_, msg)) => {
            return SavedStoryEvidenceReply {
                stories: Vec::new(),
                warnings: vec![msg],
            };
        }
    };
    let mut overlay = collect_scenario_overlay(input.root);
    let authored_line_counts = if let Some(cmp_root) = input.comparison_root {
        let cmp = collect_scenario_overlay(cmp_root);
        for (k, v) in cmp.compiled_scenarios {
            overlay.compiled_scenarios.insert(k, v);
        }
        // Two roots can share identical repo-relative paths; let pre-overlay
        // canonical-path measurement distinguish primary vs comparison_root.
        Map::new()
    } else {
        overlay.authored_line_counts
    };
    let payload = json!({
        "root": input.root.to_string_lossy(),
        "comparison_root": input.comparison_root.map(|p| p.to_string_lossy().into_owned()),
        "any_root": input.any_root,
        "limit": input.limit,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": overlay.compiled_scenarios,
        "authored_line_counts": authored_line_counts,
    });
    let payload_str = serde_json::to_string(&payload).unwrap_or_else(|_| "{}".to_string());
    let mut cmd = Command::new(&bridge.node);
    cmd.arg(&bridge.runner)
        .arg("saved-evidence")
        .env_clear()
        .envs(&bridge.child_env)
        .current_dir(input.root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let _payload_guard = attach_payload_env(&mut cmd, &BTreeMap::new(), payload_str);
    let output = cmd.output();
    match output {
        Ok(out) if out.status.success() => {
            let text = String::from_utf8_lossy(&out.stdout);
            serde_json::from_str::<SavedStoryEvidenceReply>(&text).unwrap_or_else(|e| {
                SavedStoryEvidenceReply {
                    stories: Vec::new(),
                    warnings: vec![format!("Could not parse saved story evidence JSON: {e}")],
                }
            })
        }
        Ok(out) => {
            let err = String::from_utf8_lossy(&out.stderr).trim().to_string();
            SavedStoryEvidenceReply {
                stories: Vec::new(),
                warnings: if err.is_empty() {
                    vec!["Could not read saved story evidence.".to_string()]
                } else {
                    vec![redact_secrets(&err, &[])]
                },
            }
        }
        Err(err) => SavedStoryEvidenceReply {
            stories: Vec::new(),
            warnings: vec![format!(
                "Could not start saved story evidence bridge: {err}"
            )],
        },
    }
}

pub fn capture_source_summary(
    root: &Path,
    tests: Option<&[String]>,
    env: &BTreeMap<String, String>,
) -> Result<CapturedSourceSummary, String> {
    let (policy_root, runtime_policy) =
        load_runtime_policy_for_cwd(root).map_err(|e| e.message().to_string())?;
    if let Some(explicit) = tests {
        validate_explicit_words_against_runtime_policy(
            &policy_root,
            root,
            explicit,
            &runtime_policy,
        )
        .map_err(|e| e.message().to_string())?;
    }
    let bridge = prepare_bridge(root, env, true, false, true).map_err(|(_, msg)| msg)?;
    let overlay = collect_scenario_overlay(root);
    let payload = json!({
        "root": root.to_string_lossy(),
        "tests": tests,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": overlay.compiled_scenarios,
        "authored_line_counts": overlay.authored_line_counts,
        "runtime_scope": runtime_policy.to_json(),
    });
    let payload_str = serde_json::to_string(&payload).unwrap_or_else(|_| "{}".to_string());
    let mut cmd = Command::new(&bridge.node);
    cmd.arg(&bridge.runner)
        .arg("capture-source")
        .env_clear()
        .envs(&bridge.child_env)
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let _payload_guard = attach_payload_env(&mut cmd, &BTreeMap::new(), payload_str);
    let output = cmd
        .output()
        .map_err(|e| format!("Could not start capture-source bridge: {e}"))?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).trim().to_string());
    }
    serde_json::from_slice::<CapturedSourceSummary>(&output.stdout)
        .map_err(|e| format!("Could not parse capture-source JSON: {e}"))
}

#[cfg(test)]
mod payload_file_tests {
    use super::*;

    #[test]
    fn large_runtime_payload_spills_to_private_temp_file_and_cleans_up() {
        let large = format!(r#"{{"blob":"{}"}}"#, "x".repeat(200 * 1024));
        let mut cmd = Command::new("node");
        let guard = attach_payload_env(&mut cmd, &BTreeMap::new(), large.clone());
        let guard = guard.expect("expected >16 KiB payload to spill to temp file");
        let path = guard.0.clone();
        assert!(
            path.exists(),
            "temp payload file should exist while guard is alive"
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), large);
        let envs: BTreeMap<_, _> = cmd
            .get_envs()
            .filter_map(|(k, v)| {
                Some((
                    k.to_string_lossy().into_owned(),
                    v?.to_string_lossy().into_owned(),
                ))
            })
            .collect();
        assert_eq!(
            envs.get("PDD_RUNTIME_PAYLOAD_FILE").map(String::as_str),
            Some(path.to_string_lossy().as_ref())
        );
        assert!(!envs.contains_key("PDD_RUNTIME_PAYLOAD"));
        drop(guard);
        assert!(
            !path.exists(),
            "temp payload file should be removed when guard drops"
        );
    }

    #[cfg(unix)]
    #[test]
    fn prepare_bridge_honors_node_exec_path_and_preserves_case_insensitive_path() {
        let tmp = tempfile::tempdir().unwrap();
        let empty_path_dir = tmp.path().join("empty-bin");
        let node_dir = tmp.path().join("custom-node");
        let client_dir = tmp.path().join("runtime-client");
        let runner = tmp.path().join("runtime-runner.mjs");
        fs::create_dir_all(&empty_path_dir).unwrap();
        fs::create_dir_all(&node_dir).unwrap();
        fs::create_dir_all(client_dir.join("src/runtime")).unwrap();
        fs::write(&runner, "// stub\n").unwrap();
        fs::write(
            client_dir.join("package.json"),
            r#"{"name":"@promptdriven/runtime-client","version":"2.2.0","type":"module"}"#,
        )
        .unwrap();
        fs::write(client_dir.join("src/index.mjs"), "export {};\n").unwrap();
        fs::write(client_dir.join("src/runtime/index.mjs"), "export {};\n").unwrap();

        let fake_node = node_dir.join("node");
        crate::test_executable::write_executable(&fake_node, "#!/bin/sh\necho v22.16.0\n", 0o755);

        // Windows-style `Path` with no Node + explicit `PDD_NODE_EXEC_PATH` succeeds and preserves `Path`.
        let mut env = BTreeMap::new();
        env.insert(
            "Path".to_string(),
            empty_path_dir.to_string_lossy().into_owned(),
        );
        env.insert(
            NODE_EXEC_PATH_ENV.to_string(),
            fake_node.to_string_lossy().into_owned(),
        );
        env.insert(
            "PDD_RUNTIME_CLIENT_PATH".to_string(),
            client_dir.to_string_lossy().into_owned(),
        );
        env.insert(
            RUNTIME_RUNNER_PATH_ENV.to_string(),
            runner.to_string_lossy().into_owned(),
        );

        let bridge = prepare_bridge(tmp.path(), &env, false, false, true)
            .expect("bridge should resolve node");
        assert_eq!(bridge.node, fake_node);
        assert_eq!(
            bridge.child_env.get("Path").map(String::as_str),
            Some(empty_path_dir.to_string_lossy().as_ref())
        );
        assert!(
            !bridge.child_env.contains_key("PATH"),
            "must not shadow Windows-style Path with duplicate PATH"
        );
        assert_eq!(
            bridge.child_env.get(NODE_EXEC_PATH_ENV).map(String::as_str),
            Some(fake_node.to_string_lossy().as_ref())
        );

        // Missing Node yields exit 5 with accurate non-contradictory error wording.
        let mut missing_env = BTreeMap::new();
        missing_env.insert(
            "PATH".to_string(),
            empty_path_dir.to_string_lossy().into_owned(),
        );
        missing_env.insert(NODE_EXEC_PATH_ENV.to_string(), String::new());
        let (code, msg) = match prepare_bridge(tmp.path(), &missing_env, false, false, true) {
            Ok(_) => panic!("expected prepare_bridge to fail when Node is missing"),
            Err(err) => err,
        };
        assert_eq!(code, 5);
        assert_eq!(msg, RUNTIME_NODE_REQUIRED_MESSAGE);
        assert!(!msg.contains("Client JIT"));
        assert!(!msg.contains("regular pdd commands"));
        assert!(msg.contains("22.16.0"));
    }

    #[cfg(unix)]
    #[test]
    fn prepare_bridge_injects_tmpdir_fallback_state_dir_on_readonly_home() {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let ro_home = tmp.path().join("ro-home");
        let rw_tmp = tmp.path().join("rw-tmp");
        let ro_tmp = tmp.path().join("ro-tmp");
        let node_dir = tmp.path().join("node");
        let client_dir = tmp.path().join("runtime-client");
        let runner = tmp.path().join("runtime-runner.mjs");
        fs::create_dir_all(&ro_home).unwrap();
        fs::create_dir_all(&rw_tmp).unwrap();
        fs::create_dir_all(&ro_tmp).unwrap();
        fs::create_dir_all(&node_dir).unwrap();
        fs::create_dir_all(client_dir.join("src/runtime")).unwrap();
        fs::write(
            client_dir.join("package.json"),
            r#"{"name":"@promptdriven/runtime-client","version":"2.6.0"}"#,
        )
        .unwrap();
        fs::write(client_dir.join("src/index.mjs"), "export {};\n").unwrap();
        fs::write(client_dir.join("src/runtime/index.mjs"), "export {};\n").unwrap();
        fs::write(&runner, "// runner\n").unwrap();
        let fake_node = node_dir.join("node");
        crate::test_executable::write_executable(&fake_node, "#!/bin/sh\necho v22.20.0\n", 0o755);
        fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o555)).unwrap();
        fs::set_permissions(&ro_tmp, fs::Permissions::from_mode(0o555)).unwrap();

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), ro_home.to_string_lossy().into_owned());
        env.insert("TMPDIR".to_string(), rw_tmp.to_string_lossy().into_owned());
        env.insert(
            NODE_EXEC_PATH_ENV.to_string(),
            fake_node.to_string_lossy().into_owned(),
        );
        env.insert(
            "PDD_RUNTIME_CLIENT_PATH".to_string(),
            client_dir.to_string_lossy().into_owned(),
        );
        env.insert(
            RUNTIME_RUNNER_PATH_ENV.to_string(),
            runner.to_string_lossy().into_owned(),
        );

        let bridge = prepare_bridge(tmp.path(), &env, false, true, true)
            .expect("prepare_bridge should fall back to writable TMPDIR");
        let injected = PathBuf::from(
            bridge
                .child_env
                .get("PDD_STATE_DIR")
                .expect("prepare_bridge must inject PDD_STATE_DIR"),
        );
        assert!(
            injected.starts_with(fs::canonicalize(&rw_tmp).unwrap()),
            "expected fallback inside {}, got {}",
            rw_tmp.display(),
            injected.display()
        );

        // Both HOME and TMPDIR read-only -> exit 2 with PDD_STATE_DIR guidance
        let mut both_ro = env.clone();
        both_ro.insert("TMPDIR".to_string(), ro_tmp.to_string_lossy().into_owned());
        let (code, msg) = match prepare_bridge(tmp.path(), &both_ro, false, true, true) {
            Ok(_) => {
                panic!("expected prepare_bridge to fail when both HOME and TMPDIR are read-only")
            }
            Err(err) => err,
        };
        assert_eq!(code, 2);
        assert!(msg.contains("PDD_STATE_DIR"), "got: {msg}");

        let _ = fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o755));
        let _ = fs::set_permissions(&ro_tmp, fs::Permissions::from_mode(0o755));
    }

    #[test]
    fn real_code_handoff_validates_strictly_and_fails_closed() {
        let worktree = if cfg!(windows) {
            r"C:\repo\shop".to_string()
        } else {
            "/repo/shop".to_string()
        };
        let valid_hash = "a".repeat(64);
        let valid_unit = || RealCodeUnit {
            prompt: "prompts/basket.prompt.md".into(),
            state: "ready".into(),
            kind: "door".into(),
            program: vec!["python3".into(), "shop/door.py".into()],
            cwd: worktree.clone(),
            env: BTreeMap::from([("SHOP_MODE".into(), "test".into())]),
            operations: vec!["fill".into()],
            files: vec!["shop/basket.py".into(), "shop/door.py".into()],
            file_hashes: BTreeMap::from([
                ("shop/basket.py".into(), valid_hash.clone()),
                ("shop/door.py".into(), valid_hash.clone()),
            ]),
            setup: Some(crate::code_jit::DoorSetup {
                file_hashes: Some(BTreeMap::from([(
                    "shop/basket.py".into(),
                    valid_hash.clone(),
                )])),
                declared_errors: vec!["OUT_OF_STOCK".into()],
                ..Default::default()
            }),
        };
        let make = |u: RealCodeUnit| RealCodeHandoff {
            schema_version: REAL_CODE_HANDOFF_SCHEMA_VERSION.into(),
            commit: "0123456789abcdef0123456789abcdef01234567".into(),
            worktree: worktree.clone(),
            units: BTreeMap::from([(u.prompt.clone(), u)]),
        };

        let good = make(valid_unit());
        assert!(good.is_valid(false));
        assert!(good.is_valid(true));

        let mut unv = valid_unit();
        unv.state = "unverified".into();
        assert!(!make(unv.clone()).is_valid(false));
        assert!(make(unv).is_valid(true));

        let mut bad_schema = good.clone();
        bad_schema.schema_version = "pdd.real-code-handoff.v2".into();
        assert!(!bad_schema.is_valid(true));

        for bad_commit in [
            "main",
            "x".repeat(161).as_str(),
            "dirty:short",
            "dirty:0123456789ABCDEF0123456789ABCDEF",
            "0123456789ABCDEF0123456789ABCDEF01234567",
        ] {
            let mut c = good.clone();
            c.commit = bad_commit.to_owned();
            assert!(!c.is_valid(true), "must reject invalid commit {bad_commit}");
        }
        let mut dirty_ok = good.clone();
        dirty_ok.commit = format!("dirty:{}", "b".repeat(32));
        assert!(dirty_ok.is_valid(true));

        let mut empty_units = good.clone();
        empty_units.units.clear();
        assert!(!empty_units.is_valid(true));

        let mut indirect = valid_unit();
        indirect.program = vec!["cargo".into(), "run".into()];
        assert!(!make(indirect).is_valid(true));

        let mut outside_cwd = valid_unit();
        outside_cwd.cwd = if cfg!(windows) {
            r"C:\other".into()
        } else {
            "/other".into()
        };
        assert!(!make(outside_cwd).is_valid(true));

        let mut cli_with_setup = valid_unit();
        cli_with_setup.kind = "cli".into();
        assert!(!make(cli_with_setup).is_valid(true));

        let mut bad_hash = valid_unit();
        bad_hash
            .file_hashes
            .insert("shop/basket.py".into(), "not-a-sha".into());
        assert!(!make(bad_hash).is_valid(true));

        let mut env_indirect = valid_unit();
        env_indirect.program = vec!["env".into(), "cargo".into(), "run".into()];
        assert!(!make(env_indirect).is_valid(true));

        let mut mismatched_files = valid_unit();
        mismatched_files.files.push("shop/extra.py".into());
        assert!(!make(mismatched_files).is_valid(true));

        let mut extra_hash = valid_unit();
        extra_hash
            .file_hashes
            .insert("shop/extra.py".into(), valid_hash.clone());
        assert!(!make(extra_hash).is_valid(true));

        let mut unsorted_ops = valid_unit();
        unsorted_ops.operations = vec!["z".into(), "a".into()];
        assert!(!make(unsorted_ops).is_valid(true));

        let mut unsorted_files = valid_unit();
        unsorted_files.files = vec!["shop/door.py".into(), "shop/basket.py".into()];
        assert!(!make(unsorted_files).is_valid(true));

        let mut unpinned_launch = valid_unit();
        unpinned_launch.files = vec!["shop/basket.py".into()];
        unpinned_launch.file_hashes = BTreeMap::from([("shop/basket.py".into(), valid_hash)]);
        assert!(!make(unpinned_launch).is_valid(true));
    }
}

#[cfg(test)]
mod flag_forwarding_tests;

// Prompt: prompts/cli/runtime-seam.prompt.md

//! Thin Rust delegation bridge to `@promptdriven/runtime-client` via `runtime-jit/runtime-runner.mjs`.
//!
//! Routes all hosted Prompt Runtime commands (`pdd test`, `pdd lint --remote`,
//! `pdd <PROMPT.md|STORY|.>`, `pdd mcp`, `pdd jobs`, `saved_evidence`, and `--request`)
//! through the single managed `@promptdriven/runtime-client@2.2.0+` package while preserving
//! secret redaction, clean exit codes, and server-hinted non-blocking refresh.

mod arch_graph;
mod call;
pub(crate) mod metadata;
mod scope;
pub(crate) mod verification;

pub use call::{
    classify_plain_ui_serve, plan_headless_call, run_call, CallRequest, HeadlessCallPlanRequest,
    HeadlessCallPlanResult, PlainUiServeInput, PlainUiServeMode,
};
pub use metadata::{
    normalize_remote_to_repo_slug, repo_metadata_opted_out, resolve_repo_metadata,
    RepoMetadataHeaders,
};

use crate::client::auth::CLIENT_VERSION;
use crate::jit::{check_node, NodeCheck, NODE_EXEC_PATH_ENV};
use crate::manager::{
    resolve_runtime_client, ResolveOptions, RESOLVED_RUNTIME_CLIENT_DIR_ENV,
    RESOLVED_RUNTIME_CLIENT_SOURCE_ENV,
};
use crate::runners::{
    collect_compiled_scenarios_for_root, materialize_embedded_runner, RUNNER_RUNTIME_RUNNER,
};
use pdd_core::discovery::discover_project_with_runtime_policy;
use pdd_core::discovery::story_plan::{summarize, ReportingPlan, RunResults, Verdict};
use pdd_core::runtime_scope::load_runtime_upload_policy;
use pdd_core::verification_records::{VerificationRun, VerificationScope};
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
use verification::is_verification;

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
    pub steps: Vec<String>,
    pub poll_ms: Option<u64>,
}

#[derive(Debug, Clone, Default)]
pub struct LiveLocalOptions {
    pub enabled: bool,
    pub command_manifest: Option<String>,
    pub allow_live_writes: bool,
}

#[derive(Debug, Clone, Default)]
pub struct CheckOptionsExt {
    pub base: CheckOptions,
    pub retry_unresolved: Option<String>,
    pub live_local: LiveLocalOptions,
    pub skip_auto_reconcile: bool,
    pub suppress_stdout: bool,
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
}

#[derive(Debug, Clone, Default)]
pub struct TryOptionsExt {
    pub base: TryOptions,
    pub serve_options: ServeOptions,
    pub live_local: LiveLocalOptions,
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
    report_plan: Option<ReportingPlan>,
}

fn collect_compiled_scenarios(cwd: &Path) -> Map<String, Value> {
    let Some(root) = git_root(cwd) else {
        return Map::new();
    };
    collect_compiled_scenarios_for_root(&root)
}

fn prepare_bridge(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    allow_first_run_install: bool,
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
    Ok(BridgeEnv {
        node,
        runner,
        child_env,
        check_output: None,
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
    if o.no_wait {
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

fn attach_payload_env(cmd: &mut Command, payload_str: String) -> Option<PayloadTempFile> {
    // Linux limits any single env var to MAX_ARG_STRLEN (128 KiB) and Windows to ~32 KiB.
    // Pass larger payloads via PDD_RUNTIME_PAYLOAD_FILE (read by runtime-runner.mjs).
    if payload_str.len() <= INLINE_PAYLOAD_ENV_LIMIT_BYTES {
        cmd.env("PDD_RUNTIME_PAYLOAD", payload_str);
        return None;
    }
    let path =
        std::env::temp_dir().join(format!("pdd-runtime-payload-{}.json", uuid::Uuid::new_v4()));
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
    let payload_str = serde_json::to_string(payload).unwrap_or_else(|_| "{}".to_string());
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
        attach_payload_env(&mut cmd, payload_str.clone())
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
    let stderr_thread = thread::spawn(move || capture_story_results(stderr, capture_story_rows));
    let stdout = child.stdout.take().expect("piped stdout");
    let capture_check_output = bridge.check_output.is_some();
    let stdout_thread = thread::spawn(move || {
        let mut reader = stdout;
        if (json_stdout && (!suppress_stdout || capture_check_output))
            || (!suppress_stdout && capture_story_rows)
        {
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
    let mut code = child
        .wait()
        .ok()
        .and_then(|status| status.code())
        .unwrap_or(1);
    let stdout = stdout_thread.join().unwrap_or_default();
    let receipt = stderr_thread.join().ok().flatten();
    let mut output = stdout;
    if let (Some(plan), Some(rows)) = (bridge.report_plan.as_ref(), receipt) {
        output = report_story_results(plan, &rows, code, json_stdout, output, &mut code);
    }
    if json_stdout {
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

const STORY_RESULTS_PREFIX: &str = "pdd: internal Story results ";

fn capture_story_results<R: Read>(reader: R, capture: bool) -> Option<Vec<Value>> {
    if !capture {
        forward_lines(reader, io::stderr());
        return None;
    }
    let mut results = None;
    for line in BufReader::new(reader).lines().map_while(Result::ok) {
        if let Some(value) = line.strip_prefix(STORY_RESULTS_PREFIX) {
            results = serde_json::from_str(value).ok();
        } else {
            write_err(&format!("{}\n", redact_secrets(&line, &[])));
        }
    }
    results
}

fn report_story_results(
    plan: &ReportingPlan,
    rows: &[Value],
    bridge_exit: i32,
    json_mode: bool,
    output: Vec<u8>,
    exit: &mut i32,
) -> Vec<u8> {
    let mut results = RunResults::default();
    let mut passed_slices = BTreeMap::new();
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
        let passed_slice = plan.explicit_file
            && bridge_exit == 5
            && all_passed
            && matches!(row["state"].as_str(), Some("not_run" | "not run"))
            && row["note_code"].as_str() == Some("criteria-not-checked");
        let state = match row["state"].as_str() {
            Some("passed") if all_passed => Verdict::Passed,
            Some("failed") => Verdict::Failed,
            _ if passed_slice => Verdict::Passed,
            _ => Verdict::Partial,
        };
        if passed_slice {
            passed_slices.insert(path, row["report_url"].as_str());
        }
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
    let partial = !passed_slices.is_empty()
        && results
            .files
            .values()
            .all(|state| *state == Verdict::Passed);
    let partial_line = passed_slices
        .keys()
        .map(|path| format!("{path} passed. Story partial."))
        .collect::<Vec<_>>()
        .join("\n");
    if partial {
        *exit = 0;
    }
    if json_mode {
        let Ok(mut body) = serde_json::from_slice::<Value>(&output) else {
            return output;
        };
        if partial {
            body["exit_code"] = json!(0);
            body["summary_line"] = json!(partial_line);
            if let Some(scope) = body.get_mut("check_scope") {
                scope["target"]["state"] = json!("passed");
                scope["target"]["passed"] = json!(passed_slices.keys().collect::<Vec<_>>());
                scope["target"]["unresolved"] = json!([]);
                scope["guidance"] = json!("The selected file passed. The Story is partial.");
            }
            for row in body["rows"].as_array_mut().into_iter().flatten() {
                if row["test"]
                    .as_str()
                    .is_some_and(|path| passed_slices.contains_key(path))
                {
                    row["state"] = json!("passed");
                    row["summary_line"] = json!(partial_line);
                    if let Some(row) = row.as_object_mut() {
                        row.remove("reason");
                    }
                }
            }
        }
        body["stories"] = json!(stories);
        return format!("{body}\n").into_bytes();
    }
    if partial {
        let mut text = format!("{partial_line}\n");
        for url in passed_slices.values().flatten() {
            text.push_str(&format!("Report: {url}\n"));
        }
        for story in stories {
            for (name, verdict) in story.criteria {
                let state = match verdict {
                    Verdict::Passed => "passed",
                    Verdict::Failed => "failed",
                    Verdict::Partial => "not run",
                };
                text.push_str(&format!("  {name}: {state}\n"));
            }
        }
        text.into_bytes()
    } else {
        output
    }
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

pub fn run_check_ext(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> i32 {
    let verification = if !ext.suppress_stdout && is_verification(ext) {
        git_root(cwd).and_then(|root| {
            let exclude_fixture_projects = words.is_empty();
            let runtime_policy = load_runtime_upload_policy(&root).ok()?;
            let found = discover_project_with_runtime_policy(
                &root,
                exclude_fixture_projects,
                &runtime_policy,
            )
            .ok()?;
            Some(VerificationRun::capture(
                &found,
                found.tests(),
                false,
                exclude_fixture_projects,
            ))
        })
    } else {
        None
    };
    let receipt = verification.as_ref().and_then(|_| {
        let path =
            std::env::temp_dir().join(format!("pdd-verification-{}.json", uuid::Uuid::new_v4()));
        write_private_payload_file(&path, b"").ok()?;
        Some(PayloadTempFile(path))
    });
    let code = run_check_command(cwd, words, ext, env, receipt.as_ref(), None);
    if code == 0 {
        if let (Some(verification), Some(receipt)) = (verification, receipt) {
            let tests: BTreeSet<String> = fs::read(&receipt.0)
                .ok()
                .and_then(|raw| serde_json::from_slice(&raw).ok())
                .unwrap_or_default();
            verification.save_passed(VerificationScope::Prompt, &tests);
        }
    }
    code
}

pub(crate) fn run_check_for_comparison(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
) -> (i32, Option<String>) {
    let output = CheckOutput::default();
    let code = run_check_command(cwd, words, ext, env, None, Some(output.clone()));
    (
        code,
        Arc::into_inner(output)
            .and_then(|slot| slot.into_inner().ok())
            .flatten(),
    )
}

fn run_check_command(
    cwd: &Path,
    words: &[String],
    ext: &CheckOptionsExt,
    env: &BTreeMap<String, String>,
    receipt: Option<&PayloadTempFile>,
    check_output: Option<CheckOutput>,
) -> i32 {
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
        Err(err) => return write_runtime_scope_error(&err, ext.base.json),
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
            return write_runtime_scope_error(&err, ext.base.json);
        }
    }
    let mut bridge = match prepare_bridge(cwd, env, true) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_err(&format!("{msg}\n"));
            return code;
        }
    };
    bridge.check_output = check_output;
    let (options_map, extra_word) = build_check_options_json(ext);
    let mut final_words = words.to_vec();
    if let Some(w) = extra_word {
        if !final_words.iter().any(|x| x == &w) {
            final_words.push(w);
        }
    }
    let cache = !ext.base.fresh && ext.base.steps.is_empty();
    let mut compiled_scenarios = Map::new();
    let mut criterion_names = BTreeMap::new();
    if let Some(root) = git_root(cwd) {
        use pdd_core::discovery::scenario_cmds::normalize_selection_words;
        use pdd_core::discovery::select_tests;
        use pdd_core::discovery::story_plan::{plan, PlanOptions, MIGRATION_WARNING};
        let root = fs::canonicalize(&root).unwrap_or(root);
        if let Ok(found) =
            discover_project_with_runtime_policy(&root, final_words.is_empty(), &runtime_policy)
        {
            let normalized = normalize_selection_words(&final_words, cwd, &root, &found);
            let selection = select_tests(&found, &normalized);
            let selected: Vec<_> = selection.selected().iter().collect();
            let is_step = !ext.base.steps.is_empty();
            let ordinary = ![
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
            ]
            .iter()
            .any(|flag| options_map.contains_key(*flag));
            let all: Vec<_> = found.tests().iter().collect();
            let plan = plan(
                &found,
                if ordinary || is_step { &selected } else { &all },
                PlanOptions {
                    include_documents: true,
                    explicit_file: ordinary
                        && matches!(normalized.as_slice(), [word] if word.ends_with(".json")),
                },
            );
            if ordinary {
                if plan.migration_warning() {
                    write_err(&format!("Warning: {MIGRATION_WARNING}\n"));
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
                        let _ = write_stdout_epipe_safe(&format!(
                            "{}\n",
                            json!({"exit_code": 4, "rows": rows, "problems": problems.iter().map(hosted_refusal).collect::<Vec<_>>()})
                        ));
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
                if !file.legacy() {
                    criterion_names.extend(file.names_by_id.clone());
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
        "cache": cache,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": compiled_scenarios,
        "verification_receipt": receipt.map(|receipt| &receipt.0),
        "criterion_names": criterion_names,
        "report_story_results": bridge.report_plan.is_some(),
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
        "terminal_output": io::IsTerminal::is_terminal(&io::stdout()) && io::IsTerminal::is_terminal(&io::stderr()),
    });
    if let (Some(map), Some(path)) = (payload.as_object_mut(), arch_graph_path) {
        map.insert("arch_graph_path".to_string(), Value::String(path));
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
    let bridge = match prepare_bridge(cwd, env, true) {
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
    let bridge = match prepare_bridge(cwd, env, true) {
        Ok(b) => b,
        Err((code, msg)) => {
            write_err(&format!("{msg}\n"));
            return code;
        }
    };
    let options_map = build_try_options_json(ext, words, env);
    let compiled_scenarios = collect_compiled_scenarios(cwd);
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
        "compiled_scenarios": compiled_scenarios,
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
        "terminal_output": io::IsTerminal::is_terminal(&io::stdout()) && io::IsTerminal::is_terminal(&io::stderr()),
    });
    if let (Some(map), Some(path)) = (payload.as_object_mut(), arch_graph_path) {
        map.insert("arch_graph_path".to_string(), Value::String(path));
    }
    let interactive_door =
        (ext.base.cli || ext.base.shell) && io::IsTerminal::is_terminal(&io::stdin());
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

pub fn run_mcp(cwd: &Path, env: &BTreeMap<String, String>) -> i32 {
    let (_, runtime_policy) = match load_runtime_policy_for_cwd(cwd) {
        Ok(loaded) => loaded,
        Err(err) => return write_runtime_scope_error(&err, false),
    };
    let root = git_root(cwd);
    let compiled_scenarios = root
        .as_deref()
        .map(|path| crate::runners::scenario_overlay(path, true))
        .unwrap_or_default();
    // The running MCP host requests a fresh offline snapshot before saving.
    if env
        .get("PDD_INTERNAL_MCP_SNAPSHOT")
        .is_some_and(|v| v == "1")
    {
        return if serde_json::to_writer(io::stdout().lock(), &compiled_scenarios).is_ok() {
            0
        } else {
            1
        };
    }
    let bridge = match prepare_bridge(cwd, env, true) {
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
        "compiled_scenarios": compiled_scenarios,
        "runtime_scope": runtime_policy.to_json(),
        "repo_metadata": repo_metadata,
    });
    spawn_runner(&bridge, "mcp", cwd, &payload, false, false, true)
}

pub fn run_jobs(env: &BTreeMap<String, String>) -> i32 {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let bridge = match prepare_bridge(&cwd, env, true) {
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
    let bridge = match prepare_bridge(input.root, env, true) {
        Ok(b) => b,
        Err((_, msg)) => {
            return SavedStoryEvidenceReply {
                stories: Vec::new(),
                warnings: vec![msg],
            };
        }
    };
    let mut compiled_scenarios = collect_compiled_scenarios(input.root);
    if let Some(cmp_root) = input.comparison_root {
        for (k, v) in collect_compiled_scenarios(cmp_root) {
            compiled_scenarios.insert(k, v);
        }
    }
    let payload = json!({
        "root": input.root.to_string_lossy(),
        "comparison_root": input.comparison_root.map(|p| p.to_string_lossy().into_owned()),
        "any_root": input.any_root,
        "limit": input.limit,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": compiled_scenarios,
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
    let _payload_guard = attach_payload_env(&mut cmd, payload_str);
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
    let bridge = prepare_bridge(root, env, true).map_err(|(_, msg)| msg)?;
    let compiled_scenarios = collect_compiled_scenarios(root);
    let payload = json!({
        "root": root.to_string_lossy(),
        "tests": tests,
        "client_version": CLIENT_VERSION,
        "compiled_scenarios": compiled_scenarios,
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
    let _payload_guard = attach_payload_env(&mut cmd, payload_str);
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
        let guard = attach_payload_env(&mut cmd, large.clone());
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
        use std::os::unix::fs::PermissionsExt;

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
        fs::write(&fake_node, "#!/bin/sh\necho v22.16.0\n").unwrap();
        fs::set_permissions(&fake_node, fs::Permissions::from_mode(0o755)).unwrap();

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

        let bridge = prepare_bridge(tmp.path(), &env, false).expect("bridge should resolve node");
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
        let (code, msg) = match prepare_bridge(tmp.path(), &missing_env, false) {
            Ok(_) => panic!("expected prepare_bridge to fail when Node is missing"),
            Err(err) => err,
        };
        assert_eq!(code, 5);
        assert_eq!(msg, RUNTIME_NODE_REQUIRED_MESSAGE);
        assert!(!msg.contains("Client JIT"));
        assert!(!msg.contains("regular pdd commands"));
        assert!(msg.contains("22.16.0"));
    }
}

#[cfg(test)]
mod flag_forwarding_tests {
    use super::*;

    fn words(items: &[&str]) -> Vec<String> {
        items.iter().map(|w| w.to_string()).collect()
    }

    fn display_env(no_browser: bool) -> BTreeMap<String, String> {
        let mut env = BTreeMap::from([("DISPLAY".to_string(), ":0".to_string())]);
        if no_browser {
            env.insert("PDD_NO_BROWSER".to_string(), "1".to_string());
        }
        env
    }

    #[test]
    fn check_fresh_is_forwarded_as_cache_clear() {
        let ext = CheckOptionsExt {
            base: CheckOptions {
                fresh: true,
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        let (map, _) = build_check_options_json(&ext);
        assert_eq!(map.get("--cache-clear"), Some(&Value::Bool(true)));
        assert!(!map.contains_key("--fresh"));
    }

    #[test]
    fn check_step_is_forwarded_as_string_array_and_skips_verification() {
        let ext = CheckOptionsExt {
            base: CheckOptions {
                steps: vec!["s1".to_string(), "s2".to_string()],
                max_calls: Some(5),
                max_total_calls: Some(12),
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        let (map, _) = build_check_options_json(&ext);
        assert_eq!(map.get("--step"), Some(&json!(["s1", "s2"])));
        assert_eq!(map.get("--max-calls"), Some(&json!(5)));
        assert_eq!(map.get("--max-total-calls"), Some(&json!(12)));
        assert!(!verification::is_verification(&ext));
    }

    #[test]
    fn check_single_request_forwards_independently_of_no_restart_replacement() {
        let (default_map, _) = build_check_options_json(&CheckOptionsExt::default());
        assert!(!default_map.contains_key("--single-request"));
        assert!(!default_map.contains_key("--no-restart-replacement"));

        let single_only = CheckOptionsExt {
            base: CheckOptions {
                single_request: true,
                cache_clear: true,
                max_calls: Some(5),
                max_total_calls: Some(12),
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        let (map, _) = build_check_options_json(&single_only);
        assert_eq!(map.get("--single-request"), Some(&Value::Bool(true)));
        assert_eq!(map.get("--cache-clear"), Some(&Value::Bool(true)));
        assert_eq!(map.get("--max-calls"), Some(&json!(5)));
        assert_eq!(map.get("--max-total-calls"), Some(&json!(12)));
        assert!(!map.contains_key("--no-restart-replacement"));

        let restart_only = CheckOptionsExt {
            base: CheckOptions {
                no_restart_replacement: true,
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        let (map, _) = build_check_options_json(&restart_only);
        assert_eq!(
            map.get("--no-restart-replacement"),
            Some(&Value::Bool(true))
        );
        assert!(!map.contains_key("--single-request"));

        let both = CheckOptionsExt {
            base: CheckOptions {
                single_request: true,
                no_restart_replacement: true,
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        let (map, _) = build_check_options_json(&both);
        assert_eq!(map.get("--single-request"), Some(&Value::Bool(true)));
        assert_eq!(
            map.get("--no-restart-replacement"),
            Some(&Value::Bool(true))
        );
    }

    #[test]
    fn single_request_with_incompatible_check_modes_fails_closed_before_node() {
        let cwd = tempfile::tempdir().unwrap();
        let env = BTreeMap::new();
        let incompatible = [
            CheckOptions {
                single_request: true,
                lint_only: true,
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                local_only: true,
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                remote: true,
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                files: true,
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                read: Some(None),
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                retry: Some("20261220-100000-ab12".to_string()),
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                reconcile: Some("20261220-100000-ab12".to_string()),
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                reconcile_stale: true,
                ..CheckOptions::default()
            },
            CheckOptions {
                single_request: true,
                explain_bindings: true,
                ..CheckOptions::default()
            },
        ];
        for base in incompatible {
            let ext = CheckOptionsExt {
                base,
                ..CheckOptionsExt::default()
            };
            assert_eq!(run_check_ext(cwd.path(), &[], &ext, &env), 2);
        }
    }

    #[test]
    fn check_no_open_is_forwarded_only_when_requested() {
        let mut ext = CheckOptionsExt::default();
        assert!(!build_check_options_json(&ext).0.contains_key("--no-open"));
        ext.base.no_open = true;
        assert_eq!(
            build_check_options_json(&ext).0["--no-open"],
            Value::Bool(true)
        );
    }

    #[test]
    fn affected_check_forwards_the_resolved_anchor() {
        let mut ext = CheckOptionsExt::default();
        ext.base.affected = true;
        let (flags, _) = build_check_options_json(&ext);
        assert!(!flags.contains_key("--base"));
        let anchor = "e7fdf7640066d71ad16a86fbcbb9c6a10a18af4f";
        ext.base.affected_base_sha = Some(anchor.to_string());
        let (flags, _) = build_check_options_json(&ext);
        assert_eq!(
            flags.get("--base"),
            Some(&Value::String(anchor.to_string()))
        );
    }

    #[test]
    fn unsupported_check_forms_fail_closed_before_node() {
        let cwd = tempfile::tempdir().unwrap();
        let env = BTreeMap::new();
        let lf_fresh = CheckOptionsExt {
            base: CheckOptions {
                last_failed: true,
                fresh: true,
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        assert_eq!(run_check_ext(cwd.path(), &[], &lf_fresh, &env), 2);
        let lf_cache_clear = CheckOptionsExt {
            base: CheckOptions {
                last_failed: true,
                cache_clear: true,
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        assert_eq!(run_check_ext(cwd.path(), &[], &lf_cache_clear, &env), 2);
        let retry_unresolved = CheckOptionsExt {
            retry_unresolved: Some("20261125-100000-ab12".to_string()),
            ..CheckOptionsExt::default()
        };
        assert_eq!(run_check_ext(cwd.path(), &[], &retry_unresolved, &env), 2);
        let step_with_lf = CheckOptionsExt {
            base: CheckOptions {
                steps: vec!["s1".to_string()],
                last_failed: true,
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        assert_eq!(run_check_ext(cwd.path(), &[], &step_with_lf, &env), 2);
        let step_blank = CheckOptionsExt {
            base: CheckOptions {
                steps: vec!["   ".to_string()],
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        assert_eq!(
            run_check_ext(cwd.path(), &["orders".to_string()], &step_blank, &env),
            2
        );
        let step_no_target = CheckOptionsExt {
            base: CheckOptions {
                steps: vec!["s1".to_string()],
                ..CheckOptions::default()
            },
            ..CheckOptionsExt::default()
        };
        assert_eq!(run_check_ext(cwd.path(), &[], &step_no_target, &env), 2);
        assert_eq!(
            run_check_ext(
                cwd.path(),
                &["a".to_string(), "b".to_string()],
                &step_no_target,
                &env
            ),
            2
        );
    }

    #[test]
    fn serve_sends_explicit_ports_as_text_and_bare_flag_as_true() {
        let serve = |port: u16, explicit_port: bool| {
            let ext = TryOptionsExt {
                base: TryOptions {
                    serve: Some(port),
                    ..TryOptions::default()
                },
                serve_options: ServeOptions {
                    explicit_port,
                    ..ServeOptions::default()
                },
                ..TryOptionsExt::default()
            };
            build_try_options_json(&ext, &words(&["."]), &display_env(false))
                .get("--serve")
                .cloned()
        };
        assert_eq!(serve(0, true), Some(Value::String("0".to_string())));
        assert_eq!(serve(9000, true), Some(Value::String("9000".to_string())));
        assert_eq!(serve(0, false), Some(Value::Bool(true)));
    }

    #[test]
    fn no_open_is_kept_off_direct_cli_runs_only() {
        let no_open = |argv: &[&str], base: TryOptions, no_browser: bool| {
            let ext = TryOptionsExt {
                base,
                ..TryOptionsExt::default()
            };
            build_try_options_json(&ext, &words(argv), &display_env(no_browser))
                .contains_key("--no-open")
        };
        let asked = TryOptions {
            no_open: true,
            ..TryOptions::default()
        };
        // A direct program run (prompt plus program args, --show-data, -q or --quiet) never
        // gets --no-open, because the runtime client refuses it there.
        assert!(!no_open(
            &["prompts/calc.prompt.md", "add", "1"],
            asked.clone(),
            false
        ));
        assert!(!no_open(
            &["prompts/calc.prompt.md"],
            TryOptions {
                quiet: true,
                ..asked.clone()
            },
            false
        ));
        assert!(!no_open(
            &["prompts/calc.prompt.md", "add"],
            TryOptions::default(),
            true
        ));
        // Browser and session runs keep --no-open.
        assert!(no_open(
            &["prompts/app.prompt.md"],
            TryOptions {
                page: true,
                ..asked.clone()
            },
            false
        ));
        assert!(no_open(&["my-story"], asked.clone(), false));
        // A lone --data may open a browser session, so the person's --no-open stays; with program
        // args it is a direct program run and --no-open is left out.
        let with_data = TryOptions {
            data_file: Some("world.json".to_string()),
            ..asked.clone()
        };
        assert!(no_open(
            &["prompts/app.prompt.md"],
            with_data.clone(),
            false
        ));
        assert!(!no_open(
            &["prompts/calc.prompt.md", "add"],
            with_data.clone(),
            false
        ));
        // Extra words after a Story are not a direct CLI run, so PDD_NO_BROWSER still applies.
        assert!(no_open(&["my-story", "extra"], TryOptions::default(), true));
    }
}

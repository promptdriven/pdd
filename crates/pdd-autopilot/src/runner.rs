//! Isolated child environments, git worktree lifecycle, failure classification,
//! and bounded stage execution matching `src/autopilot/workspace-runner.mjs`.

use crate::account_pool::{
    acquire_provider_account, release_provider_account, AcquireProviderAccountOptions,
};
use crate::providers::{
    build_stage_invocation, is_shipped_wrapper, parse_provider_output, run_bounded_subprocess,
    BuildInvocationOptions, ParsedProviderOutput,
};
use crate::redaction::{
    autopilot_state_root, redact_json_line, redact_outbound, register_env_secrets,
};
use crate::run_bundle::{parse_output_object, RunBundle, MAX_OUTPUT_BYTES};
use crate::workflow::{
    is_valid_branch_ref, unwrap_env_argv, ProviderConfig, WorkflowConfig, WorkflowHooks,
};
use pdd_infra::fs_safe::short_hash;
use pdd_infra::fs_safe::{read_safe_utf8, set_unix_mode};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use uuid::Uuid;

const BASE_ALLOW_KEYS: &[&str] = &[
    "HOME",
    "PATH",
    "USER",
    "LOGNAME",
    "SHELL",
    "TMPDIR",
    "LANG",
    "TERM",
    "COLORTERM",
    "TZ",
    "HTTP_PROXY",
    "HTTPS_PROXY",
    "NO_PROXY",
    "ALL_PROXY",
    "http_proxy",
    "https_proxy",
    "no_proxy",
    "all_proxy",
    "SSL_CERT_FILE",
    "SSL_CERT_DIR",
    "NODE_EXTRA_CA_CERTS",
];

const PROVIDER_SCOPED_ALL: &[&str] = &[
    "CODEX_HOME",
    "CLAUDE_CONFIG_DIR",
    "GEMINI_CLI_HOME",
    "ANTIGRAVITY_APP_DATA_DIR",
    "AGY_HOME",
    "PDD_CLOUD_STEP_ISOLATED",
    "ANTHROPIC_BASE_URL",
    "OPENAI_BASE_URL",
    "GOOGLE_GENAI_USE_VERTEXAI",
    "GOOGLE_GENAI_USE_GCA",
];

const OUTAGE_ERR_CODES: &[&str] = &[
    "provider_spawn_failed",
    "ECONNREFUSED",
    "ECONNRESET",
    "ETIMEDOUT",
    "ENOTFOUND",
    "EAI_AGAIN",
    "EHOSTUNREACH",
    "ENETUNREACH",
    "EPIPE",
    "ECONNABORTED",
    "UND_ERR_CONNECT_TIMEOUT",
    "UND_ERR_SOCKET",
    "ENOENT",
    "EACCES",
    "all_cooling",
    "account_unavailable",
    "rate_limited",
    "auth_failed",
];

fn forbidden_env_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:GH_TOKEN|GITHUB_TOKEN|GITHUB_PAT|GH_.*|GITHUB_.*|PDD_.*TOKEN.*|NPM_TOKEN|NODE_AUTH_TOKEN|HF_TOKEN|DATABASE_PASSWORD|AWS_.*|SLACK_.*|DISCORD_.*|SSH_AUTH_SOCK|SSH_AGENT_PID|BASH_ENV|ENV|LD_PRELOAD|DYLD_.*|NODE_OPTIONS|GIT_ASKPASS|SSH_ASKPASS|PDD_TEST_ENV_.*|PDD_AUTOPILOT_CONTEXT|PDD_AGENT_SESSION|CLAUDECODE|CLAUDE_CODE_.*|CLAUDE_PID|CODEX_THREAD_ID|CODEX_SANDBOX.*|GEMINI_CLI_SESSION.*|AGY_SESSION.*|OPENAI_API_KEY|AZURE_OPENAI_API_KEY|CODEX_API_KEY|CODEX_ACCESS_TOKEN|CODEX_CONNECTORS_TOKEN|ANTHROPIC_API_KEY|ANTHROPIC_AUTH_TOKEN|GEMINI_API_KEY|GOOGLE_API_KEY|GOOGLE_APPLICATION_CREDENTIALS)$|(?:^|_)(?:TOKEN|SECRET|PASSWORD|PASSWD|CREDENTIAL|API_KEY|PRIVATE_KEY|ACCESS_KEY|WEBHOOK)$")
            .expect("re")
    })
}

fn base_prefix_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^(?:LC|XDG)_[A-Z0-9_]+$").expect("re"))
}

fn sha_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^[0-9a-f]{40}(?:[0-9a-f]{24})?$").expect("re"))
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

fn provider_scoped_keys(provider_name: Option<&str>) -> &'static [&'static str] {
    match provider_name
        .map(|s| s.trim().to_ascii_lowercase())
        .as_deref()
    {
        Some("codex") => &[
            "CODEX_HOME",
            "PDD_CODEX_GATEWAY_GRANT",
            "OPENAI_BASE_URL",
            "PDD_CLOUD_STEP_ISOLATED",
        ],
        Some("claude") => &[
            "CLAUDE_CONFIG_DIR",
            "ANTHROPIC_BASE_URL",
            "PDD_CLOUD_STEP_ISOLATED",
        ],
        Some("gemini") => &[
            "GEMINI_CLI_HOME",
            "GOOGLE_GENAI_USE_VERTEXAI",
            "GOOGLE_GENAI_USE_GCA",
            "PDD_CLOUD_STEP_ISOLATED",
        ],
        Some("agy") => &[
            "ANTIGRAVITY_APP_DATA_DIR",
            "AGY_HOME",
            "PDD_CLOUD_STEP_ISOLATED",
        ],
        Some("") | None => PROVIDER_SCOPED_ALL,
        Some(_) => &[],
    }
}

pub fn build_child_env(
    base_env: &BTreeMap<String, String>,
    provider_env: Option<&BTreeMap<String, String>>,
    provider_name: Option<&str>,
) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (k, v) in base_env {
        if matches!(k.as_str(), "__proto__" | "constructor" | "prototype")
            || forbidden_env_re().is_match(k)
            || v.contains('\0')
        {
            continue;
        }
        if BASE_ALLOW_KEYS.contains(&k.as_str()) || base_prefix_re().is_match(k) {
            out.insert(k.clone(), v.clone());
        }
    }
    if let Some(pe) = provider_env {
        let allowed = provider_scoped_keys(provider_name);
        for (k, v) in pe {
            if matches!(k.as_str(), "__proto__" | "constructor" | "prototype")
                || forbidden_env_re().is_match(k)
                || v.contains('\0')
            {
                continue;
            }
            if allowed.contains(&k.as_str()) {
                out.insert(k.clone(), v.clone());
            }
        }
    }
    out.insert("GH_CONFIG_DIR".into(), "/nonexistent".into());
    out
}

// Inherited Git policy for subprocesses. Hooks and checks can use local remotes.
pub(crate) fn restrict_git_transport(env: &mut BTreeMap<String, String>, allow_file: bool) {
    env.insert(
        "GIT_ALLOW_PROTOCOL".into(),
        if allow_file { "file" } else { "" }.into(),
    );
}

pub(crate) fn run_git_env(
    repo_root: &Path,
    args: &[&str],
    env: &BTreeMap<String, String>,
) -> Result<String, String> {
    let mut git_env = build_child_env(env, None, None);
    git_env.insert("GIT_TERMINAL_PROMPT".to_string(), "0".to_string());
    git_env.insert("GIT_NO_REPLACE_OBJECTS".into(), "1".into());
    let out = Command::new("git")
        .args(args)
        .current_dir(repo_root)
        .env_clear()
        .envs(&git_env)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("git spawn failed: {e}"))?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).trim().to_string())
    }
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HookOutcome {
    pub exit_code: Option<i32>,
    pub exit_signal: Option<String>,
    pub timed_out: bool,
    pub stalled: bool,
    pub stderr: String,
}

#[derive(Debug, Clone)]
pub struct CreatedWorktree {
    pub worktree_path: PathBuf,
    pub branch_name: String,
    pub base_sha: String,
    pub hook_result: Option<HookOutcome>,
}

enum WorktreeStart<'a> {
    Remote,
    Stack(&'a str),
    Resume { branch: &'a str, head: &'a str },
}

pub fn create_issue_worktree(
    repo_root: &Path,
    issue_number: u64,
    base_ref: &str,
    worktree_root: Option<&Path>,
    hooks: Option<&WorkflowHooks>,
    prior_pr_closed_or_merged: bool,
    env: &BTreeMap<String, String>,
) -> Result<CreatedWorktree, String> {
    create_worktree(
        repo_root,
        issue_number,
        base_ref,
        worktree_root,
        hooks,
        prior_pr_closed_or_merged,
        WorktreeStart::Remote,
        env,
    )
}

pub(crate) fn create_code_worktree(
    repo_root: &Path,
    issue_number: u64,
    base_ref: &str,
    worktree_root: &Path,
    hooks: &WorkflowHooks,
    prompt_head: &str,
    env: &BTreeMap<String, String>,
) -> Result<CreatedWorktree, String> {
    create_worktree(
        repo_root,
        issue_number,
        base_ref,
        Some(worktree_root),
        Some(hooks),
        false,
        WorktreeStart::Stack(prompt_head),
        env,
    )
}

pub(crate) fn reopen_issue_worktree(
    repo_root: &Path,
    issue_number: u64,
    worktree_root: &Path,
    hooks: &WorkflowHooks,
    branch: &str,
    head: &str,
    env: &BTreeMap<String, String>,
) -> Result<CreatedWorktree, String> {
    create_worktree(
        repo_root,
        issue_number,
        branch,
        Some(worktree_root),
        Some(hooks),
        false,
        WorktreeStart::Resume { branch, head },
        env,
    )
}

#[allow(clippy::too_many_arguments)]
fn create_worktree(
    repo_root: &Path,
    issue_number: u64,
    base_ref: &str,
    worktree_root: Option<&Path>,
    hooks: Option<&WorkflowHooks>,
    prior_pr_closed_or_merged: bool,
    start: WorktreeStart<'_>,
    env: &BTreeMap<String, String>,
) -> Result<CreatedWorktree, String> {
    if issue_number == 0 {
        return Err("issueNumber must be a positive integer".to_string());
    }
    let real_repo =
        fs::canonicalize(repo_root).map_err(|_| "repoRoot does not exist".to_string())?;
    if !fs::symlink_metadata(&real_repo)
        .map(|m| m.is_dir())
        .unwrap_or(false)
    {
        return Err("repoRoot must be a directory".to_string());
    }
    let branch = base_ref.strip_prefix("origin/").unwrap_or(base_ref);
    if !is_valid_branch_ref(branch) {
        return Err(format!("Invalid baseRef \"{base_ref}\""));
    }
    let after_create = hooks.map(|h| h.after_create.trim()).unwrap_or("");
    if after_create.contains('\0') {
        return Err("hooks.after_create must not contain NUL bytes".to_string());
    }
    let base = match start {
        WorktreeStart::Remote => format!("refs/remotes/origin/{branch}"),
        WorktreeStart::Stack(head) => head.to_owned(),
        WorktreeStart::Resume { branch, .. } => format!("refs/heads/{branch}"),
    };
    let base_sha = run_git_env(
        &real_repo,
        &["rev-parse", "--verify", &format!("{base}^{{commit}}")],
        env,
    )?
    .trim()
    .to_string();
    if !sha_re().is_match(&base_sha) {
        return Err(format!("Unable to resolve {base} commit SHA"));
    }
    if let WorktreeStart::Resume { head, .. } = start {
        if base_sha != head {
            return Err("Prompt Space branch moved since verification".into());
        }
    }

    let raw_root = worktree_root.map(Path::to_path_buf).unwrap_or_else(|| {
        autopilot_state_root(env)
            .join("worktrees")
            .join(short_hash(&real_repo.to_string_lossy()))
    });
    if raw_root == Path::new("/")
        || raw_root.starts_with(&real_repo)
        || real_repo.starts_with(&raw_root)
    {
        return Err("worktreeRoot cannot be / or repoRoot".to_string());
    }
    if let Ok(st) = fs::symlink_metadata(&raw_root) {
        if st.file_type().is_symlink() || !st.is_dir() {
            return Err("worktreeRoot must be a non-symlink directory".to_string());
        }
    }
    fs::create_dir_all(&raw_root).map_err(|e| format!("mkdir worktreeRoot: {e}"))?;
    let real_root =
        fs::canonicalize(&raw_root).map_err(|e| format!("realpath worktreeRoot: {e}"))?;
    if real_root == Path::new("/")
        || real_root.starts_with(&real_repo)
        || real_repo.starts_with(&real_root)
    {
        return Err("worktreeRoot resolves to unsafe path".to_string());
    }

    set_unix_mode(&real_root, 0o700).map_err(|e| e.to_string())?;

    let ref_exists = |b: &str| -> bool {
        for r in [
            format!("refs/heads/{b}"),
            format!("refs/remotes/origin/{b}"),
        ] {
            if run_git_env(&real_repo, &["show-ref", "--verify", "--quiet", &r], env).is_ok() {
                return true;
            }
        }
        false
    };

    let (mut branch_name, dir_kind, new_branch) = match start {
        WorktreeStart::Remote => (format!("pdd/issue-{issue_number}"), "issue", true),
        WorktreeStart::Stack(_) => (format!("pdd/code-{issue_number}"), "issue-code", true),
        WorktreeStart::Resume { branch, .. } => (branch.to_owned(), "issue-resume", false),
    };
    let mut wt_path = real_root.join(format!("{dir_kind}-{issue_number}"));
    if prior_pr_closed_or_merged
        || (new_branch && ref_exists(&branch_name))
        || fs::symlink_metadata(&wt_path).is_ok()
    {
        let suffix = (0..5)
            .find_map(|_| {
                let nonce = &Uuid::new_v4().simple().to_string()[..8];
                let path = real_root.join(format!("{dir_kind}-{issue_number}-{nonce}"));
                let branch = format!("{branch_name}-{nonce}");
                (fs::symlink_metadata(&path).is_err() && (!new_branch || !ref_exists(&branch)))
                    .then_some((path, branch))
            })
            .ok_or("Unable to allocate unique worktree branch/path")?;
        wt_path = suffix.0;
        if new_branch {
            branch_name = suffix.1;
        }
    }
    if wt_path.parent() != Some(real_root.as_path()) {
        return Err("Worktree path escaped worktreeRoot".to_string());
    }
    let wt_str = wt_path.to_string_lossy().into_owned();
    let args = if new_branch {
        vec!["worktree", "add", "-b", &branch_name, &wt_str, &base_sha]
    } else {
        vec!["worktree", "add", &wt_str, &branch_name]
    };
    run_git_env(&real_repo, &args, env)?;
    let final_wt = fs::canonicalize(&wt_path).unwrap_or(wt_path);

    let mut hook_result = None;
    if !after_create.is_empty() {
        let mut child_env = build_child_env(env, None, None);
        restrict_git_transport(&mut child_env, true);
        let hr = run_bounded_subprocess(
            "/bin/sh",
            &["-c".to_string(), after_create.to_string()],
            &final_wt,
            &child_env,
            "",
            60_000,
            Some(60_000),
            500,
            2 * 1024 * 1024,
            None,
            None,
        );
        let failed = hr.exit_code != Some(0)
            || hr.exit_signal.is_some()
            || hr.timed_out
            || hr.stalled
            || hr.output_limit_exceeded
            || hr.spawn_error.is_some();
        hook_result = Some(HookOutcome {
            exit_code: hr.exit_code,
            exit_signal: hr.exit_signal.clone(),
            timed_out: hr.timed_out,
            stalled: hr.stalled,
            stderr: redact_outbound(&hr.stderr, &[]),
        });
        if failed {
            let final_str = final_wt.to_string_lossy().into_owned();
            let _ = run_git_env(
                &real_repo,
                &["worktree", "remove", "--force", &final_str],
                env,
            );
            let _ = run_git_env(&real_repo, &["worktree", "prune"], env);
            if new_branch {
                let _ = run_git_env(&real_repo, &["branch", "-D", &branch_name], env);
            }
            return Err(redact_outbound(
                &format!(
                    "hooks.after_create failed: {}",
                    hr.spawn_error
                        .as_deref()
                        .or((!hr.stderr.trim().is_empty()).then_some(hr.stderr.trim()))
                        .unwrap_or("hook failed")
                ),
                &[],
            ));
        }
    }

    Ok(CreatedWorktree {
        worktree_path: final_wt,
        branch_name,
        base_sha,
        hook_result,
    })
}

pub fn remove_issue_worktree(
    repo_root: &Path,
    worktree_path: &Path,
    worktree_root: Option<&Path>,
    hooks: Option<&WorkflowHooks>,
    env: &BTreeMap<String, String>,
) -> Result<Option<HookOutcome>, String> {
    let real_repo =
        fs::canonicalize(repo_root).map_err(|_| "repoRoot does not exist".to_string())?;
    let wt_str = worktree_path.to_string_lossy();
    if wt_str.is_empty() || has_ctrl(&wt_str) {
        return Err("worktreePath must be a valid path".to_string());
    }
    let is_unsafe = |p: &Path| p == Path::new("/") || p == real_repo || real_repo.starts_with(p);
    if is_unsafe(worktree_path) {
        return Err("Refusing to remove unsafe worktree path".to_string());
    }
    let (exists, real_target) = match fs::symlink_metadata(worktree_path) {
        Ok(st) => {
            if st.file_type().is_symlink() || !st.is_dir() {
                return Err("Refusing to remove symlink or non-directory worktree".to_string());
            }
            let canon = fs::canonicalize(worktree_path).map_err(|e| e.to_string())?;
            if is_unsafe(&canon) {
                return Err("Resolved worktree target is unsafe".to_string());
            }
            (true, canon)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (false, worktree_path.to_path_buf()),
        Err(e) => return Err(e.to_string()),
    };
    if let Some(wr) = worktree_root {
        let real_root =
            fs::canonicalize(wr).map_err(|_| "worktreeRoot does not exist".to_string())?;
        if !real_target.starts_with(&real_root) || real_target == real_root {
            return Err("Worktree target lies outside worktreeRoot".to_string());
        }
    }
    let porcelain = run_git_env(&real_repo, &["worktree", "list", "--porcelain"], env)?;
    let mut linked: BTreeSet<PathBuf> = BTreeSet::new();
    for line in porcelain.lines() {
        if let Some(raw) = line.strip_prefix("worktree ") {
            let p = PathBuf::from(raw.trim());
            let canon = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
            if canon != real_repo {
                linked.insert(canon);
                linked.insert(p);
            }
        }
    }
    if !linked.contains(&real_target)
        && !linked.contains(worktree_path)
        && !(worktree_root.is_some() && !exists)
    {
        return Err("Target path is not a registered linked worktree".to_string());
    }
    let before_remove = hooks.map(|h| h.before_remove.trim()).unwrap_or("");
    if before_remove.contains('\0') {
        return Err("hooks.before_remove must not contain NUL bytes".to_string());
    }
    let mut hook_result = None;
    if !before_remove.is_empty() && exists {
        let mut child_env = build_child_env(env, None, None);
        restrict_git_transport(&mut child_env, true);
        let hr = run_bounded_subprocess(
            "/bin/sh",
            &["-c".to_string(), before_remove.to_string()],
            &real_target,
            &child_env,
            "",
            30_000,
            Some(30_000),
            500,
            2 * 1024 * 1024,
            None,
            None,
        );
        hook_result = Some(HookOutcome {
            exit_code: hr.exit_code,
            exit_signal: hr.exit_signal,
            timed_out: hr.timed_out,
            stalled: hr.stalled,
            stderr: redact_outbound(&hr.stderr, &[]),
        });
    }
    let real_str = real_target.to_string_lossy().into_owned();
    if let Err(err) = run_git_env(
        &real_repo,
        &["worktree", "remove", "--force", &real_str],
        env,
    ) {
        if exists && fs::symlink_metadata(&real_target).is_ok() {
            return Err(err);
        }
    }
    let _ = run_git_env(&real_repo, &["worktree", "prune"], env);
    Ok(hook_result)
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct FailureClassification {
    pub bucket: String,
    pub retryable: bool,
    pub reason: String,
}

#[allow(clippy::too_many_arguments)]
pub fn classify_runner_failure(
    exit_code: Option<i32>,
    exit_signal: Option<&str>,
    stderr: &str,
    error_code: Option<&str>,
    http_status: Option<u16>,
    timed_out: bool,
    stalled: bool,
    aborted: bool,
    output_limit_exceeded: bool,
    cap_exceeded: Option<&str>,
) -> FailureClassification {
    static ERRNO_RE: OnceLock<Regex> = OnceLock::new();
    static HTTP_RE: OnceLock<Regex> = OnceLock::new();
    static CODE_RE: OnceLock<Regex> = OnceLock::new();

    if let Some(cap) = cap_exceeded.map(str::trim).filter(|s| !s.is_empty()) {
        return FailureClassification {
            bucket: "cap".to_string(),
            retryable: false,
            reason: cap.to_string(),
        };
    }
    if output_limit_exceeded {
        return FailureClassification {
            bucket: "cap".to_string(),
            retryable: false,
            reason: "output_limit_exceeded".to_string(),
        };
    }
    if aborted {
        return FailureClassification {
            bucket: "cap".to_string(),
            retryable: false,
            reason: "aborted".to_string(),
        };
    }
    if stalled {
        return FailureClassification {
            bucket: "cap".to_string(),
            retryable: false,
            reason: "stalled".to_string(),
        };
    }
    if timed_out {
        return FailureClassification {
            bucket: "cap".to_string(),
            retryable: false,
            reason: "timeout".to_string(),
        };
    }
    if let Some(ec) = error_code {
        if OUTAGE_ERR_CODES.contains(&ec) {
            return FailureClassification {
                bucket: "outage".to_string(),
                retryable: true,
                reason: ec.to_string(),
            };
        }
    }
    if let Some(st) = http_status {
        if matches!(st, 401 | 403 | 429) || (500..=599).contains(&st) {
            return FailureClassification {
                bucket: "outage".to_string(),
                retryable: true,
                reason: format!("http_{st}"),
            };
        }
    }
    if matches!(exit_code, Some(126 | 127)) {
        return FailureClassification {
            bucket: "outage".to_string(),
            retryable: true,
            reason: format!("exit_{}", exit_code.unwrap()),
        };
    }
    let errno_re = ERRNO_RE.get_or_init(|| {
        Regex::new(r"\b(ECONNREFUSED|ECONNRESET|ETIMEDOUT|ENOTFOUND|EAI_AGAIN|EHOSTUNREACH|ENETUNREACH|ENOENT)\b")
            .expect("re")
    });
    if let Some(caps) = errno_re.captures(stderr) {
        return FailureClassification {
            bucket: "outage".to_string(),
            retryable: true,
            reason: caps[1].to_string(),
        };
    }
    let http_re = HTTP_RE.get_or_init(|| {
        Regex::new(r#"(?i)\b(?:HTTP(?:/[0-9.]+)?|status(?:\s+code)?)\s*[:=]?\s*(401|403|429|500|502|503|504|529)\b|"status"\s*:\s*(401|403|429|500|502|503|504|529)\b|\b(?:(401)\s+Unauthorized|(403)\s+Forbidden|(429)\s+Too\s+Many\s+Requests|(500)\s+Internal\s+Server\s+Error|(502)\s+Bad\s+Gateway|(503)\s+Service\s+Unavailable|(504)\s+Gateway\s+Timeout)\b"#)
            .expect("re")
    });
    if let Some(caps) = http_re.captures(stderr) {
        for i in 1..caps.len() {
            if let Some(m) = caps.get(i) {
                return FailureClassification {
                    bucket: "outage".to_string(),
                    retryable: true,
                    reason: format!("http_{}", m.as_str()),
                };
            }
        }
    }
    let code_re = CODE_RE.get_or_init(|| {
        Regex::new(r"(?i)\b(rate_limit_exceeded|insufficient_quota|overloaded_error|service_unavailable|authentication_error|authentication[\s_]+(?:failed|required)|invalid_api_key|token_expired|reauth_required|all_cooling|resource_exhausted)\b")
            .expect("re")
    });
    if let Some(caps) = code_re.captures(stderr) {
        let norm: String = caps[1]
            .to_ascii_lowercase()
            .split(|c: char| c.is_whitespace() || c == '_')
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join("_");
        return FailureClassification {
            bucket: "outage".to_string(),
            retryable: true,
            reason: norm,
        };
    }
    let fallback = if let Some(sig) = exit_signal.map(str::trim).filter(|s| !s.is_empty()) {
        format!("signal_{sig}")
    } else if let Some(code) = exit_code.filter(|&c| c != 0) {
        format!("exit_{code}")
    } else if let Some(ec) = error_code.filter(|s| !s.is_empty()) {
        ec.to_string()
    } else if exit_code == Some(0) {
        "ok".to_string()
    } else {
        "runner_error".to_string()
    };
    FailureClassification {
        bucket: "code".to_string(),
        retryable: false,
        reason: fallback,
    }
}

#[derive(Debug, Clone)]
pub struct StageRunResult {
    pub ok: bool,
    pub stage: String,
    pub provider: String,
    pub read_only: bool,
    pub exit_code: Option<i32>,
    pub exit_signal: Option<String>,
    pub timed_out: bool,
    pub stalled: bool,
    pub aborted: bool,
    pub output_limit_exceeded: bool,
    pub cap_exceeded: Option<String>,
    pub duration_ms: u64,
    pub parsed: Option<ParsedProviderOutput>,
    pub text: String,
    pub json: Option<Value>,
    pub stdout: String,
    pub stderr: String,
    pub error: Option<String>,
    pub failure: Option<FailureClassification>,
    pub skipped_credit_count: usize,
}

pub struct RunStageOptions<'a> {
    pub stage: &'a str,
    pub worktree_path: &'a Path,
    pub provider_name: &'a str,
    pub provider_config: &'a ProviderConfig,
    pub read_only: bool,
    pub prompt: &'a str,
    pub config: &'a WorkflowConfig,
    pub state_root: Option<&'a Path>,
    pub env: &'a BTreeMap<String, String>,
    pub model_override: Option<&'a str>,
    pub command_override: Option<&'a str>,
    pub effort: Option<&'a str>,
    pub accept_file_handoff: bool,
    pub bundle: Option<&'a RunBundle>,
    pub log_file_path: Option<&'a str>,
    pub timeout_ms_override: Option<u64>,
    pub stall_timeout_ms_override: Option<u64>,
    pub now_override_ms: Option<i64>,
}

fn remove_stage_handoff(path: &Path) -> Result<(), String> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!("Could not clear stage handoff: {error}")),
    }
}

pub fn run_stage_in_worktree(opts: &RunStageOptions<'_>) -> Result<StageRunResult, String> {
    if opts.stage.trim().is_empty() {
        return Err("stage must be a non-empty string".to_string());
    }
    let st = fs::symlink_metadata(opts.worktree_path)
        .map_err(|_| "worktreePath must be an existing non-symlink directory".to_string())?;
    if st.file_type().is_symlink() || !st.is_dir() {
        return Err("worktreePath must be an existing non-symlink directory".to_string());
    }
    register_env_secrets(opts.env, &[]);
    let state_root = opts
        .state_root
        .map(Path::to_path_buf)
        .unwrap_or_else(|| autopilot_state_root(opts.env));

    let max_turns = opts.config.max_turns.clamp(1, 1000);
    let timeout_ms = opts
        .timeout_ms_override
        .unwrap_or_else(|| (opts.config.timeout_minutes.clamp(1, 240) as u64) * 60_000)
        .clamp(10, 240 * 60_000);
    let stall_timeout_ms = opts
        .stall_timeout_ms_override
        .unwrap_or_else(|| timeout_ms.min(10 * 60_000))
        .clamp(10, timeout_ms);
    let max_cost_usd = opts.config.max_cost_usd.clamp(0.0001, 500.0);

    let mut provider_env = opts.env.clone();
    provider_env.remove("PDD_CODEX_GATEWAY_GRANT");
    let argv = if opts.read_only {
        &opts.provider_config.read_only_cmd
    } else {
        &opts.provider_config.cmd
    };
    let manages_login = opts.command_override.is_some()
        || unwrap_env_argv(argv, None).is_ok_and(|command| is_shipped_wrapper(&command.exe));
    let without_pool;
    let provider_config = if manages_login && !opts.provider_config.account_pool.is_empty() {
        let mut config = opts.provider_config.clone();
        config.account_pool.clear();
        without_pool = config;
        &without_pool
    } else {
        opts.provider_config
    };
    let mut account = acquire_provider_account(&AcquireProviderAccountOptions {
        provider_config,
        cwd: opts.worktree_path,
        env: &provider_env,
        state_root: Some(&state_root),
        pool_path: None,
        holder_id: "autopilot",
        now_override_ms: opts.now_override_ms,
        inline_accounts: None,
    })?;
    if account.status != "ok" && account.status != "none" {
        let failure = classify_runner_failure(
            None,
            None,
            "",
            Some(if account.status.is_empty() {
                "all_cooling"
            } else {
                &account.status
            }),
            None,
            false,
            false,
            false,
            false,
            None,
        );
        return Ok(StageRunResult {
            ok: false,
            stage: opts.stage.to_string(),
            provider: opts.provider_name.to_string(),
            read_only: opts.read_only,
            exit_code: None,
            exit_signal: None,
            timed_out: false,
            stalled: false,
            aborted: false,
            output_limit_exceeded: false,
            cap_exceeded: None,
            duration_ms: 0,
            parsed: None,
            text: String::new(),
            json: None,
            stdout: String::new(),
            stderr: String::new(),
            error: Some(redact_outbound(&failure.reason, &[])),
            failure: Some(failure),
            skipped_credit_count: account.skipped_credit_count,
        });
    }

    let pool_key = opts
        .provider_config
        .account_pool
        .trim()
        .to_ascii_lowercase();
    let known_scoped = ["codex", "claude", "gemini", "agy"];
    let prov_lo = opts.provider_name.trim().to_ascii_lowercase();
    let env_scope = if known_scoped.contains(&prov_lo.as_str()) {
        opts.provider_name
    } else if account.status == "ok" && known_scoped.contains(&pool_key.as_str()) {
        &pool_key
    } else {
        opts.provider_name
    };
    if let Some(account_env) = &account.env {
        provider_env.extend(account_env.clone());
    }
    // A custom provider can reuse a pool login directory but not its Codex grant.
    if prov_lo != "codex" {
        provider_env.remove("PDD_CODEX_GATEWAY_GRANT");
    }
    let mut child_env = build_child_env(opts.env, Some(&provider_env), Some(env_scope));
    register_env_secrets(&child_env, &[]);
    restrict_git_transport(&mut child_env, false);
    child_env.remove("PDD_AUTOPILOT_LOW_PRIORITY");
    if opts.config.os_low_priority {
        child_env.insert("PDD_AUTOPILOT_LOW_PRIORITY".into(), "1".into());
    }
    let extra_args = account.extra_args.clone();
    let started = std::time::Instant::now();
    let prompt = redact_outbound(opts.prompt, &[]);
    let execute = |effort, remaining, output_bytes| {
        let mut attempt_env = child_env.clone();
        let handoff = opts
            .accept_file_handoff
            .then(|| format!(".pdd-stage-{}.json", Uuid::new_v4().simple()));
        if let Some(relative) = &handoff {
            remove_stage_handoff(&opts.worktree_path.join(relative))?;
            attempt_env.insert("PDD_STAGE_OUT".into(), relative.clone());
        }
        let (inv, injected) = build_stage_invocation(
            &BuildInvocationOptions {
                provider_name: opts.provider_name,
                provider_config: opts.provider_config,
                read_only: opts.read_only,
                prompt: &prompt,
                prompt_file_path: None,
                temp_dir: None,
                model_override: opts.model_override,
                command_override: opts.command_override,
                log_file_path: opts.log_file_path,
                extra_args: &extra_args,
            },
            effort,
        )
        .map_err(|e| e.message)?;
        let mut full_argv = vec![inv.bin.clone()];
        full_argv.extend_from_slice(&inv.args);
        let proc = (|| {
            if let Some(bundle) = opts.bundle {
                bundle.append_event(
                    json!({"event":"provider-command", "stage":opts.stage, "argv":full_argv})
                        .as_object()
                        .unwrap()
                        .clone(),
                )?;
            }
            Ok::<_, String>(run_bounded_subprocess(
                &inv.bin,
                &inv.args,
                opts.worktree_path,
                &attempt_env,
                &inv.stdin_text,
                remaining,
                Some(stall_timeout_ms.min(remaining)),
                500,
                output_bytes,
                Some(max_turns),
                Some(max_cost_usd),
            ))
        })();
        if let Some(pf) = inv.prompt_file_to_cleanup {
            let _ = fs::remove_file(pf);
        }
        let proc = proc?;
        let exe = unwrap_env_argv(&full_argv, None)
            .map(|u| u.exe)
            .unwrap_or_default();
        let mut parsed = parse_provider_output(
            opts.provider_name,
            Some(&exe),
            &proc.stdout,
            &proc.stderr,
            proc.exit_code,
        );
        if let Some(relative) = handoff {
            let file_json = (proc.exit_code == Some(0))
                .then(|| read_safe_utf8(opts.worktree_path, &relative, MAX_OUTPUT_BYTES))
                .flatten()
                .and_then(|raw| parse_output_object(&raw));
            remove_stage_handoff(&opts.worktree_path.join(relative))?;
            if let Some(value) = file_json {
                parsed.json = Some(value);
            }
        }
        Ok::<_, String>((proc, parsed, injected))
    };

    static EFFORT_ERROR: OnceLock<Regex> = OnceLock::new();
    let result = execute(opts.effort, timeout_ms, MAX_OUTPUT_BYTES).and_then(|first| {
        let (proc, parsed, injected) = &first;
        let remaining = timeout_ms.saturating_sub(started.elapsed().as_millis() as u64);
        let bytes = MAX_OUTPUT_BYTES.saturating_sub(proc.stdout.len() + proc.stderr.len());
        let unsupported = EFFORT_ERROR.get_or_init(|| {
            Regex::new(r"(?ix)
                (?:unknown|unexpected|unrecognized)\s+(?:argument|option|flag)[^\r\n]*--effort
                | --effort\s+is\s+(?:not\s+supported|not\s+recognized)
                | invalid\s+model\s+selection[^\r\n]*--effort
                | (?:model_reasoning_effort|reasoning[.\x20_-]+effort)[^\r\n]*(?:invalid|unsupported|not\s+(?:supported|allowed)|unknown)
                | (?:invalid|unsupported|unknown|unrecognized|not\s+(?:supported|allowed)|does\s+not\s+support)[^\r\n]*(?:model_reasoning_effort|reasoning[.\x20_-]+effort)
            ").expect("effort error regex")
        });
        if *injected
            && proc.exit_code.is_some_and(|code| code != 0)
            && proc.cap_exceeded.is_none()
            && !proc.output_limit_exceeded
            && !proc.timed_out
            && !proc.stalled
            && parsed.json.is_none()
            && parsed.usage.is_none()
            && parsed.num_turns.unwrap_or(0) == 0
            && remaining >= 10
            && bytes > 0
            && (unsupported.is_match(&proc.stderr) || unsupported.is_match(&proc.stdout))
        {
            let warning = "Provider rejected the configured effort. Retrying with its default effort.";
            if let Some(bundle) = opts.bundle {
                bundle.append_event(
                    json!({"event":"provider-warning", "stage":opts.stage, "warning":warning})
                        .as_object().unwrap().clone(),
                )?;
            }
            let (proc, mut parsed, injected) = execute(None, remaining, bytes)?;
            parsed.warnings.push(warning.into());
            Ok((proc, parsed, injected))
        } else {
            Ok(first)
        }
    });
    let (proc, mut parsed, _) = match result {
        Ok(output) => output,
        Err(err) => {
            if let Some(ref mut lease) = account.lease {
                let _ = release_provider_account(lease, false, None, None, opts.now_override_ms);
            }
            return Err(redact_outbound(&err, &[]));
        }
    };
    let mut cap_exceeded = proc.cap_exceeded.clone();
    if cap_exceeded.is_none() && parsed.num_turns.is_some_and(|nt| nt > max_turns) {
        cap_exceeded = Some("max_turns".to_string());
    }
    if cap_exceeded.is_none()
        && parsed
            .usage
            .as_ref()
            .and_then(|u| u.cost_usd)
            .is_some_and(|c| c > max_cost_usd)
    {
        cap_exceeded = Some("max_cost_usd".to_string());
    }
    let ok = parsed.ok
        && proc.exit_code == Some(0)
        && proc.exit_signal.is_none()
        && !proc.output_limit_exceeded
        && !proc.timed_out
        && !proc.stalled
        && cap_exceeded.is_none()
        && proc.spawn_error.is_none();

    let diag_text = [
        proc.stderr.as_str(),
        if !parsed.ok {
            parsed.error.as_deref().unwrap_or("")
        } else {
            ""
        },
    ]
    .into_iter()
    .filter(|s| !s.is_empty())
    .collect::<Vec<_>>()
    .join("\n");

    let failure = if ok {
        None
    } else {
        Some(classify_runner_failure(
            proc.exit_code,
            proc.exit_signal.as_deref(),
            &diag_text,
            proc.spawn_error
                .as_ref()
                .map(|_| "provider_spawn_failed")
                .or_else(|| (!parsed.ok).then_some(parsed.status.as_str())),
            None,
            proc.timed_out,
            proc.stalled,
            false,
            proc.output_limit_exceeded,
            cap_exceeded.as_deref(),
        ))
    };

    static RL_RE: OnceLock<Regex> = OnceLock::new();
    let rl_re = RL_RE.get_or_init(|| {
        Regex::new(r"(?i)429|rate_limit|quota|all_cooling|resource_exhausted").expect("re")
    });
    let rate_limited = failure.as_ref().is_some_and(|f| {
        f.bucket == "outage" && rl_re.is_match(&format!("{} {diag_text}", f.reason))
    });
    let release_reason = if rate_limited {
        let s = redact_outbound(
            if !diag_text.is_empty() {
                &diag_text
            } else {
                failure.as_ref().map(|f| f.reason.as_str()).unwrap_or("")
            },
            &[],
        );
        Some(s.chars().take(500).collect::<String>())
    } else {
        None
    };

    if let Some(ref mut lease) = account.lease {
        let _ = release_provider_account(
            lease,
            rate_limited,
            release_reason.as_deref(),
            None,
            opts.now_override_ms,
        );
    }

    let redacted_text = redact_outbound(&parsed.text, &[]);
    let safe_json = parsed
        .json
        .as_ref()
        .and_then(|j| serde_json::from_str(&redact_json_line(j, &[])).ok());
    parsed.text = redacted_text.clone();
    parsed.json = safe_json.clone();
    let err_out = if ok {
        None
    } else {
        let raw = proc
            .spawn_error
            .or_else(|| {
                proc.timed_out
                    .then(|| format!("stage timed out after {timeout_ms}ms"))
            })
            .or_else(|| {
                proc.stalled
                    .then(|| format!("stage stalled after {stall_timeout_ms}ms"))
            })
            .or_else(|| cap_exceeded.as_ref().map(|c| format!("cap exceeded: {c}")))
            .or_else(|| {
                proc.exit_signal
                    .as_ref()
                    .map(|s| format!("terminated by signal {s}"))
            })
            .or_else(|| parsed.error.clone())
            .or_else(|| failure.as_ref().map(|f| f.reason.clone()))
            .unwrap_or_else(|| "stage failed".to_string());
        Some(redact_outbound(&raw, &[]))
    };

    Ok(StageRunResult {
        ok,
        stage: opts.stage.to_string(),
        provider: opts.provider_name.to_string(),
        read_only: opts.read_only,
        exit_code: proc.exit_code,
        exit_signal: proc.exit_signal,
        timed_out: proc.timed_out,
        stalled: proc.stalled,
        aborted: false,
        output_limit_exceeded: proc.output_limit_exceeded,
        cap_exceeded,
        duration_ms: started.elapsed().as_millis() as u64,
        parsed: Some(parsed),
        text: redacted_text,
        json: safe_json,
        stdout: redact_outbound(&proc.stdout, &[]),
        stderr: redact_outbound(&proc.stderr, &[]),
        error: err_out,
        failure,
        skipped_credit_count: account.skipped_credit_count,
    })
}

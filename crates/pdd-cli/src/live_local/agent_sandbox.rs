// Prompt: prompts/cli/live-local.prompt.md

//! Whole-agent sandbox wrapper for `pdd codex --agent-sandbox`,
//! `pdd claude --agent-sandbox`, and `pdd agy --agent-sandbox`.
//!
//! Executes the coding agent process inside PDD's verified throwaway OS or VM
//! sandbox against a disposable repository copy, recording active slot resources
//! for `kill -9` orphan sweeping, stripping host credentials, SSH keys, cloud
//! folders, Docker sockets, and real Git remotes.

use super::policy::{BLOCKED_BY_SANDBOX_LINE, BLOCKED_BY_VM_SANDBOX_LINE};
use super::sandbox::{PrepareFailure, SandboxMode, SandboxRunner};
use super::slots::LiveRunSlot;
use pdd_core::live_local::{detect_repo_trust, find_host_tool_outside_repo, RepoTrust};
use pdd_infra::git::git_root;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const DEFAULT_AGENT_TIMEOUT_MS: u64 = 600_000;

/// Resolve the agent binary strictly outside `repo_root`.
fn resolve_agent_binary(
    agent: &str,
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    #[cfg(any(test, debug_assertions))]
    if let Some(override_bin) = env
        .get("PDD_TEST_AGENT_SANDBOX_BIN")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        let p = PathBuf::from(override_bin);
        if p.is_absolute() && p.is_file() {
            return Some(p);
        }
    }

    let candidates: &[&str] = match agent {
        "agy" => &["agy", "antigravity"],
        "claude" => &["claude"],
        "codex" => &["codex"],
        other => {
            return find_host_tool_outside_repo(other, repo_root, env)
                .map(|i| PathBuf::from(i.path()));
        }
    };
    for bin in candidates {
        if let Some(ident) = find_host_tool_outside_repo(bin, repo_root, env) {
            return Some(PathBuf::from(ident.path()));
        }
    }
    None
}

/// Run a coding agent (`codex`, `claude`, or `agy`) inside PDD's throwaway sandbox boundary.
pub fn run_sandboxed_agent(
    agent: &str,
    forwarded_args: &[String],
    sandbox_mode_opt: Option<&str>,
    account_opt: Option<&str>,
    unsafe_no_sandbox: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    if unsafe_no_sandbox {
        write_stderr_safe("--agent-sandbox forbids --unsafe-no-sandbox.\n");
        return 2;
    }

    let trust = detect_repo_trust(env);
    let mode = match sandbox_mode_opt {
        None => {
            if trust == RepoTrust::Untrusted {
                SandboxMode::Vm
            } else {
                SandboxMode::Os
            }
        }
        Some("os") => {
            if trust == RepoTrust::Untrusted {
                write_stderr_safe(
                    "Untrusted repos require VM isolation; --sandbox os is forbidden.\n",
                );
                return 2;
            }
            SandboxMode::Os
        }
        Some("vm") => SandboxMode::Vm,
        Some(_) => {
            write_stderr_safe("--sandbox must be os or vm.\n");
            return 2;
        }
    };

    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let Some(agent_bin) = resolve_agent_binary(agent, &repo_root, env) else {
        write_stderr_safe(&format!(
            "Agent binary '{agent}' not found outside the repository. Run pdd doctor.\n"
        ));
        return 3;
    };

    let slot = match LiveRunSlot::acquire(env, None) {
        Ok(s) => s,
        Err(err) => {
            write_stderr_safe(&format!("{err}\n"));
            return 3;
        }
    };

    let mut extra_ro_dirs = Vec::new();
    if let Some(parent) = agent_bin.parent() {
        extra_ro_dirs.push(parent.to_path_buf());
    }

    let runner = match SandboxRunner::prepare_with_mode(
        slot.run_id(),
        &repo_root,
        env,
        &BTreeMap::new(),
        Vec::new(),
        extra_ro_dirs,
        mode,
        false,
    ) {
        Ok(r) => r,
        Err((PrepareFailure::VmUnavailable | PrepareFailure::VmSelfTestFailed, _)) => {
            write_stderr_safe(&format!("{BLOCKED_BY_VM_SANDBOX_LINE}\n"));
            return 3;
        }
        Err((PrepareFailure::Unavailable | PrepareFailure::SelfTestFailed, _)) => {
            write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
            return 3;
        }
    };
    slot.record_active_resources(runner.scratch_root(), &[]);

    let mut extra_env = BTreeMap::new();
    extra_env.insert("PDD_AGENT_SANDBOX".to_string(), "1".to_string());
    extra_env.insert(
        "PDD_AGENT_SANDBOX_MODE".to_string(),
        mode.as_str().to_string(),
    );
    if let Some(acct) = account_opt {
        extra_env.insert("PDD_AGENT_ACCOUNT".to_string(), acct.to_string());
    }

    let bin_str = agent_bin.to_string_lossy().into_owned();
    let exec = match runner.run_command(
        &bin_str,
        forwarded_args,
        &extra_env,
        DEFAULT_AGENT_TIMEOUT_MS,
    ) {
        Ok(out) => out,
        Err(_) => {
            let _ = runner.release();
            write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
            return 3;
        }
    };

    if !exec.stdout().is_empty() {
        let _ = write_stdout_epipe_safe(exec.stdout());
    }
    if !exec.stderr().is_empty() {
        write_stderr_safe(exec.stderr());
    }

    let release_ok = runner.release().is_ok();
    if exec.timed_out() || !release_ok {
        write_stderr_safe(&format!("{BLOCKED_BY_SANDBOX_LINE}\n"));
        return 3;
    }
    exec.exit_code().unwrap_or(1)
}

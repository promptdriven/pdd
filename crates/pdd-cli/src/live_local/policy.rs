// Prompt: prompts/cli/live-local.prompt.md

//! Local proof policy checks, interactive confirmations, unconditional
//! `--unsafe-no-sandbox` refusal, and exact diagnostic messages (P0 + P1 + P2).

use pdd_core::live_local::OwnerLiveLocalProfile;
use pdd_infra::subprocess::write_stderr_safe;
use std::collections::BTreeMap;
use std::io::{self, BufRead, IsTerminal};
use std::path::Path;

pub const NOT_READY_LINE: &str =
    "Local proof is not ready. Run pdd doctor, or pass --mock for simulated-only runs.";
pub const BLOCKED_BY_SANDBOX_LINE: &str = "Blocked by sandbox. Run pdd doctor.";
pub const BLOCKED_BY_VM_SANDBOX_LINE: &str = "Blocked by VM sandbox. Run pdd doctor.";
pub const QUEUED_FOR_APPROVAL_LINE: &str = "Queued for approval. Run pdd approvals.";
pub const UNTRUSTED_OS_FORBIDDEN_LINE: &str =
    "Untrusted repos require VM isolation; --sandbox os is forbidden.";
pub const APPROVE_REPO_PROMPT: &str = "Approve this repo for sandboxed local proof? [y/N]";
pub const ALLOW_WRITE_PROMPT: &str = "Allow this sandboxed write? [y/N]";

/// Context for evaluating whether `--unsafe-no-sandbox` is permitted.
#[derive(Debug, Clone, Copy)]
pub struct UnsafePolicyContext<'a> {
    pub is_prove_or_move_gate: bool,
    pub skip_mode: bool,
    pub agent_sandbox: bool,
    pub vm_mode: bool,
    pub has_non_local_needs: bool,
    pub profile: &'a OwnerLiveLocalProfile,
    pub home: &'a Path,
    pub env: &'a BTreeMap<String, String>,
}

/// Detect whether the host machine has SSH keys, cloud credentials, or
/// `gh`/`codex`/`claude` logins/tokens. Returns a list of sanitized reasons.
pub fn detect_host_credentials(home: &Path, env: &BTreeMap<String, String>) -> Vec<String> {
    let mut reasons = Vec::new();

    if env
        .get("SSH_AUTH_SOCK")
        .is_some_and(|v| !v.trim().is_empty())
    {
        reasons.push("SSH_AUTH_SOCK agent".to_string());
    }
    let ssh_dir = home.join(".ssh");
    if let Ok(entries) = std::fs::read_dir(&ssh_dir) {
        let has_ssh_key = entries.flatten().any(|e| {
            let name = e.file_name().to_string_lossy().to_ascii_lowercase();
            name.starts_with("id_")
                || name.ends_with(".pem")
                || name.ends_with(".key")
                || name == "config"
        });
        if has_ssh_key {
            reasons.push("~/.ssh keys".to_string());
        }
    }

    if home.join(".aws").exists()
        || [
            "AWS_ACCESS_KEY_ID",
            "AWS_SECRET_ACCESS_KEY",
            "AWS_SESSION_TOKEN",
        ]
        .iter()
        .any(|k| env.get(*k).is_some_and(|v| !v.trim().is_empty()))
    {
        reasons.push("AWS credentials".to_string());
    }
    if home.join(".config/gcloud").exists()
        || env
            .get("GOOGLE_APPLICATION_CREDENTIALS")
            .is_some_and(|v| !v.trim().is_empty())
    {
        reasons.push("Google Cloud credentials".to_string());
    }
    if home.join(".azure").exists()
        || env
            .get("AZURE_CLIENT_SECRET")
            .is_some_and(|v| !v.trim().is_empty())
    {
        reasons.push("Azure credentials".to_string());
    }

    let gh_hosts = env
        .get("GH_CONFIG_DIR")
        .filter(|s| !s.trim().is_empty())
        .map(|d| Path::new(d).join("hosts.yml"))
        .unwrap_or_else(|| home.join(".config/gh/hosts.yml"));
    if gh_hosts.exists()
        || ["GH_TOKEN", "GITHUB_TOKEN"]
            .iter()
            .any(|k| env.get(*k).is_some_and(|v| !v.trim().is_empty()))
    {
        reasons.push("gh login".to_string());
    }
    let codex_dir = env
        .get("CODEX_HOME")
        .filter(|s| !s.trim().is_empty())
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| home.join(".codex"));
    if codex_dir.join("auth.json").exists()
        || env
            .get("OPENAI_API_KEY")
            .is_some_and(|v| !v.trim().is_empty())
    {
        reasons.push("codex login".to_string());
    }
    let claude_dir = env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.trim().is_empty())
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| home.join(".claude"));
    if claude_dir.join(".credentials.json").exists()
        || home.join(".claude.json").exists()
        || env
            .get("ANTHROPIC_API_KEY")
            .is_some_and(|v| !v.trim().is_empty())
    {
        reasons.push("claude login".to_string());
    }

    reasons
}

/// Enforce the unconditional `--unsafe-no-sandbox` refusal policy matching
/// `prompts/cli/live-local.prompt.md` and `prompts/cli/live-local-sandbox.prompt.md`.
///
/// Rejects with an error (exit code 2, zero sandbox/approval calls) in EVERY mode
/// and whenever a profile attempts to persist `unsafe_no_sandbox`.
pub fn validate_unsafe_no_sandbox(
    requested: bool,
    ctx: &UnsafePolicyContext<'_>,
) -> Result<(), String> {
    if ctx.profile.has_forbidden_unsafe_setting() {
        return Err(
            "unsafe_no_sandbox cannot be set in a PDD profile; remove it from profile.toml."
                .to_string(),
        );
    }
    if !requested {
        return Ok(());
    }
    let _ = (
        ctx.is_prove_or_move_gate,
        ctx.skip_mode,
        ctx.agent_sandbox,
        ctx.vm_mode,
        ctx.has_non_local_needs,
        ctx.home,
        ctx.env,
    );
    Err(
        "--unsafe-no-sandbox is forbidden; local proof requires verified sandbox isolation."
            .to_string(),
    )
}

/// True when a standard CI environment variable marks this run as non-interactive.
pub fn is_ci_env(env: &BTreeMap<String, String>) -> bool {
    env.get("CI").is_some_and(|v| {
        let trimmed = v.trim();
        !trimmed.is_empty() && trimmed != "0" && !trimmed.eq_ignore_ascii_case("false")
    })
}

/// Check if stdin is an interactive terminal (CI always suppresses prompting; test override
/// `PDD_LIVE_LOCAL_INTERACTIVE` is compiled ONLY in test/debug builds).
pub fn is_interactive_terminal(env: &BTreeMap<String, String>) -> bool {
    if is_ci_env(env) {
        return false;
    }
    #[cfg(any(test, debug_assertions))]
    if let Some(val) = env.get("PDD_LIVE_LOCAL_INTERACTIVE") {
        return val == "1" || val.eq_ignore_ascii_case("true");
    }
    io::stdin().is_terminal()
}

/// Ask a fresh `[y/N]` question on stderr and read one line from stdin.
/// Accepts only trimmed `y` or `yes` (ASCII case-insensitive).
pub fn prompt_yes_no(prompt_line: &str) -> bool {
    write_stderr_safe(&format!("{prompt_line}\n"));
    let stdin = io::stdin();
    let mut line = String::new();
    match stdin.lock().read_line(&mut line) {
        Ok(n) if n > 0 => is_yes_answer(&line),
        _ => false,
    }
}

/// Parse a trimmed confirmation answer (`y` or `yes`, case-insensitive).
pub fn is_yes_answer(raw: &str) -> bool {
    let trimmed = raw.trim();
    trimmed.eq_ignore_ascii_case("y") || trimmed.eq_ignore_ascii_case("yes")
}

/// Format exact stderr line for a need excluded by `--command-manifest`.
pub fn format_manifest_excluded_line(is_spawn: bool, need_id: &str) -> String {
    let kind = if is_spawn { "service" } else { "tool" };
    format!("PDD blocked {kind} {need_id}: excluded by --command-manifest.")
}

/// Format exact stderr line for an unconfirmed sandboxed write command.
pub fn format_unconfirmed_write_line(cmd_id: &str) -> String {
    format!("PDD blocked tool {cmd_id}: sandboxed write requires fresh confirmation.")
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn unsafe_no_sandbox_is_unconditionally_rejected_even_on_clean_hosts() {
        let dir = tempdir().unwrap();
        let home = dir.path();
        let env = BTreeMap::new();
        let profile = OwnerLiveLocalProfile::default();

        let clean_ctx = UnsafePolicyContext {
            is_prove_or_move_gate: false,
            skip_mode: false,
            agent_sandbox: false,
            vm_mode: false,
            has_non_local_needs: false,
            profile: &profile,
            home,
            env: &env,
        };
        assert!(validate_unsafe_no_sandbox(false, &clean_ctx).is_ok());
        assert!(validate_unsafe_no_sandbox(true, &clean_ctx).is_err());

        let prove_ctx = UnsafePolicyContext {
            is_prove_or_move_gate: true,
            ..clean_ctx
        };
        assert!(validate_unsafe_no_sandbox(true, &prove_ctx).is_err());

        std::fs::create_dir_all(home.join(".ssh")).unwrap();
        std::fs::write(home.join(".ssh/id_ed25519"), "dummy").unwrap();
        assert!(!detect_host_credentials(home, &env).is_empty());
        assert!(validate_unsafe_no_sandbox(true, &clean_ctx).is_err());
    }

    #[test]
    fn yes_parser_accepts_only_y_or_yes() {
        assert!(is_yes_answer("y\n"));
        assert!(is_yes_answer(" YES "));
        assert!(!is_yes_answer(""));
        assert!(!is_yes_answer("no"));
        assert!(!is_yes_answer("yeah"));
    }
}

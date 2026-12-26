// Prompt: prompts/cli/live-local-access.prompt.md

//! P1/P2 outside-repo access, connection, and passkey-signed approval commands:
//! - `pdd connect <need> [--must-match REGEX] [--scoped-token|--separate-login]`
//! - `pdd auto-approve on --owner <owner>` / `pdd auto-approve off`
//! - `pdd approvals [--approve] [--json]`
//! - Fail-closed passkey / biometric verification helpers (never accepts stdin `y`;
//!   test-only hooks compiled strictly under `#[cfg(any(test, debug_assertions))]`).

use super::policy::is_interactive_terminal;
use crate::parser::OptionValue;
use pdd_core::live_local::{
    builtin_must_match_pattern, canonical_repo_identity, find_keychain_binding,
    load_approval_queue, load_auto_approve_policy, load_keychain_secret, now_secs,
    parse_live_local_declarations, save_approval_queue, save_auto_approve_policy,
    save_keychain_binding, save_real_grant, save_repo_approval, sha256_hex, ApprovalQueueItem,
    AutoApprovePolicy, KeychainBinding, NeedSpec, PatternSource, RealApprovalGrant,
    TestApiAuthMode, SIGNED_KEYCHAIN_HELPER,
};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_root;
#[cfg(any(test, debug_assertions))]
use pdd_infra::subprocess::run_direct_command;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use std::collections::BTreeMap;
use std::io::{self, BufRead, IsTerminal};
use std::path::Path;

const REAL_GRANT_TTL_SECS: u64 = 24 * 60 * 60;
const CONNECT_USAGE: &str = "Usage: pdd connect <need> [--must-match REGEX]";
const AUTO_APPROVE_USAGE: &str = "Usage: pdd auto-approve on --owner <owner>";

const FORBIDDEN_REPO_TEST_API_KEYS: &[&str] = &[
    "must_match",
    "key",
    "token",
    "secret",
    "headers",
    "approved",
];

const ALLOWED_TEST_API_KEYS: &[&str] = &["kind", "hosts", "limits", "human"];

/// Result of a server-signed passkey / Touch ID verification check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PasskeyVerification {
    pub verified: bool,
    pub server_signed: bool,
    pub token_id: Option<String>,
}

impl PasskeyVerification {
    pub const fn is_valid(&self) -> bool {
        self.verified && self.server_signed
    }
}

fn has_flag(options: &BTreeMap<String, OptionValue>, key: &str) -> bool {
    options.get(key).is_some_and(OptionValue::is_flag)
}

fn opt_str<'a>(options: &'a BTreeMap<String, OptionValue>, key: &str) -> Option<&'a str> {
    options.get(key).and_then(OptionValue::as_str)
}

/// Validate that an external `PDD_PASSKEY_HELPER` binary is strictly outside the repository,
/// not a symlink into the repository, executable, and not group/world-writable.
#[cfg(any(test, debug_assertions))]
fn validate_passkey_helper(helper: &str, repo_root: Option<&Path>) -> Option<std::path::PathBuf> {
    let raw = Path::new(helper);
    if !raw.is_absolute() {
        return None;
    }
    let canon = std::fs::canonicalize(raw).ok()?;
    if let Some(repo) = repo_root {
        let canon_repo = std::fs::canonicalize(repo).unwrap_or_else(|_| repo.to_path_buf());
        if canon.starts_with(&canon_repo) {
            return None;
        }
    }
    let meta = std::fs::metadata(&canon).ok()?;
    if !meta.is_file() {
        return None;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = meta.permissions().mode();
        // Must be executable and MUST NOT be group- or world-writable.
        if (mode & 0o111) == 0 || (mode & 0o022) != 0 {
            return None;
        }
    }
    Some(canon)
}

/// Verify a server-signed passkey / Touch ID challenge outside the repository.
///
/// Strictly fail-closed: local unsigned keys and plain stdin `y`/`yes` are NEVER accepted.
pub fn verify_passkey(
    action: &str,
    subject: &str,
    repo_root: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> PasskeyVerification {
    #[cfg(any(test, debug_assertions))]
    if let Some(raw) = env.get("PDD_TEST_PASSKEY_SIGNED") {
        let val = raw.trim();
        if val == "1" || val.eq_ignore_ascii_case("true") {
            let token = env
                .get("PDD_TEST_PASSKEY_TOKEN_ID")
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| {
                    let digest =
                        sha256_hex(format!("{action}:{subject}:{}", now_secs()).as_bytes());
                    format!("pk_{}", &digest[..16])
                });
            return PasskeyVerification {
                verified: true,
                server_signed: true,
                token_id: Some(token),
            };
        }
        if val.eq_ignore_ascii_case("unsigned") {
            return PasskeyVerification {
                verified: true,
                server_signed: false,
                token_id: Some("unsigned-local".to_string()),
            };
        }
        return PasskeyVerification {
            verified: false,
            server_signed: false,
            token_id: None,
        };
    }

    #[cfg(any(test, debug_assertions))]
    if let Some(helper) = env
        .get("PDD_PASSKEY_HELPER")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        if let Some(helper_path) = validate_passkey_helper(helper, repo_root) {
            let args = vec![
                "verify".to_string(),
                "--action".to_string(),
                action.to_string(),
                "--subject".to_string(),
                subject.to_string(),
            ];
            let cwd = helper_path.parent().unwrap_or_else(|| Path::new("/"));
            let res = run_direct_command(&helper_path.to_string_lossy(), &args, cwd, env, 30_000);
            if res.ok() {
                if let Ok(val) = serde_json::from_str::<serde_json::Value>(res.stdout().trim()) {
                    let verified = val
                        .get("verified")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let server_signed = val
                        .get("server_signed")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let token_id = val
                        .get("token_id")
                        .and_then(|v| v.as_str())
                        .map(String::from);
                    return PasskeyVerification {
                        verified,
                        server_signed,
                        token_id,
                    };
                }
            }
        }
    }

    #[cfg(not(any(test, debug_assertions)))]
    let _ = (action, subject, repo_root, env);

    PasskeyVerification {
        verified: false,
        server_signed: false,
        token_id: None,
    }
}

/// Verify fresh per-run human biometric/passkey approval for `--real <need>`.
///
/// Explicitly NEVER reads stdin `y`/`yes`! Fails closed unless a real server-signed
/// passkey/biometric helper (or debug/test hook) confirms this exact run.
pub fn verify_human_real_auth(
    need: &str,
    target: &str,
    max_calls_per_run: u64,
    max_calls_per_24h: Option<u64>,
    repo_root: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> bool {
    #[cfg(any(test, debug_assertions))]
    if let Some(raw) = env.get("PDD_TEST_HUMAN_AUTH_VERIFIED") {
        let val = raw.trim();
        return val == "1" || val.eq_ignore_ascii_case("true");
    }
    let summary = match max_calls_per_24h {
        Some(per_24h) => format!("{need}->{target} ({max_calls_per_run}/run,{per_24h}/24h)"),
        None => format!("{need}->{target} ({max_calls_per_run}/run)"),
    };
    verify_passkey("real_need_run", &summary, repo_root, env).is_valid()
}

/// Read a hidden secret without echoing it back to stdout or stderr.
fn read_hidden_secret(need: &str, env: &BTreeMap<String, String>) -> Option<String> {
    #[cfg(any(test, debug_assertions))]
    if let Some(val) = env.get("PDD_TEST_HIDDEN_SECRET") {
        return Some(val.trim_end_matches(&['\r', '\n'][..]).to_string());
    }
    #[cfg(not(any(test, debug_assertions)))]
    let _ = env;

    write_stderr_safe(&format!("Enter secret for {need} (input hidden): "));

    #[cfg(unix)]
    let echoed_off = disable_tty_echo_if_tty();
    #[cfg(not(unix))]
    let echoed_off = false;

    let mut line = String::new();
    let read_ok = io::stdin().lock().read_line(&mut line).is_ok();

    #[cfg(unix)]
    if echoed_off {
        restore_tty_echo();
        write_stderr_safe("\n");
    }
    #[cfg(not(unix))]
    let _ = echoed_off;

    if !read_ok {
        return None;
    }
    Some(line.trim_end_matches(&['\r', '\n'][..]).to_string())
}

#[cfg(unix)]
fn disable_tty_echo_if_tty() -> bool {
    if !io::stdin().is_terminal() {
        return false;
    }
    let stty = Path::new("/bin/stty");
    let stty_bin = if stty.is_file() {
        stty
    } else {
        Path::new("/usr/bin/stty")
    };
    if !stty_bin.is_file() {
        return false;
    }
    std::process::Command::new(stty_bin)
        .arg("-echo")
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

#[cfg(unix)]
fn restore_tty_echo() {
    let stty = Path::new("/bin/stty");
    let stty_bin = if stty.is_file() {
        stty
    } else {
        Path::new("/usr/bin/stty")
    };
    if stty_bin.is_file() {
        let _ = std::process::Command::new(stty_bin).arg("echo").status();
    }
}

/// Inspect raw `pdd.json` for a specific `test-api` need to produce exact diagnostic text.
fn inspect_raw_test_api_need(raw_pdd: &str, need: &str) -> Result<(), String> {
    let parsed: serde_json::Value =
        serde_json::from_str(raw_pdd).map_err(|_| format!("Invalid test-api need {need}."))?;
    let Some(need_val) = parsed
        .get("needs")
        .and_then(|v| v.as_object())
        .and_then(|m| m.get(need))
    else {
        return Err(format!("Unknown or non-test-api need: {need}."));
    };
    let Some(obj) = need_val.as_object() else {
        return Err(format!("Invalid test-api need {need}."));
    };
    if obj.get("kind").and_then(|v| v.as_str()) != Some("test-api") {
        return Err(format!("Unknown or non-test-api need: {need}."));
    }
    for forbidden in FORBIDDEN_REPO_TEST_API_KEYS {
        if obj.contains_key(*forbidden) {
            return Err(format!(
                "Invalid test-api need {need}: repo config cannot supply must_match or credentials."
            ));
        }
    }
    for key in obj.keys() {
        if !ALLOWED_TEST_API_KEYS.contains(&key.as_str()) {
            return Err(format!("Invalid test-api need {need}."));
        }
    }
    Ok(())
}

/// Execute `pdd connect <need> [--must-match REGEX] [--scoped-token|--separate-login]`.
pub fn run_connect(
    operands: &[String],
    options: &BTreeMap<String, OptionValue>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    let env_copy_host_auth = {
        #[cfg(any(test, debug_assertions))]
        {
            env.get("PDD_LIVE_LOCAL_COPY_HOST_AUTH")
                .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        }
        #[cfg(not(any(test, debug_assertions)))]
        {
            false
        }
    };
    if has_flag(options, "--copy-host-auth") || env_copy_host_auth {
        write_stderr_safe(
            "Refusing to copy host auth folders; use a separate scoped login or test token.\n",
        );
        return 2;
    }

    if operands.len() != 1 || operands[0].trim().is_empty() {
        write_stderr_safe(&format!("{CONNECT_USAGE}\n"));
        return 2;
    }
    let need = operands[0].trim();

    let owner_pattern = if options.contains_key("--must-match") {
        let Some(pat) = opt_str(options, "--must-match")
            .map(str::trim)
            .filter(|s| !s.is_empty())
        else {
            write_stderr_safe(&format!("{CONNECT_USAGE}\n"));
            return 2;
        };
        Some(pat.to_string())
    } else {
        None
    };

    if has_flag(options, "--scoped-token") && has_flag(options, "--separate-login") {
        write_stderr_safe(&format!("{CONNECT_USAGE}\n"));
        return 2;
    }

    let repo_root = git_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let Some(raw_pdd) = read_safe_utf8(&repo_root, "pdd.json", DEFAULT_MAX_FILE_BYTES) else {
        write_stderr_safe(&format!("Unknown or non-test-api need: {need}.\n"));
        return 2;
    };

    if let Err(msg) = inspect_raw_test_api_need(&raw_pdd, need) {
        write_stderr_safe(&format!("{msg}\n"));
        return 2;
    }

    let decl = parse_live_local_declarations(&raw_pdd);
    if !decl.is_valid() {
        write_stderr_safe(&format!("Invalid test-api need {need}.\n"));
        return 2;
    }

    let Some(NeedSpec::TestApi {
        hosts,
        limits,
        human,
    }) = decl.needs().get(need)
    else {
        write_stderr_safe(&format!("Unknown or non-test-api need: {need}.\n"));
        return 2;
    };

    let _ = write_stdout_epipe_safe(&format!("{human}\n"));

    let skip = {
        #[cfg(any(test, debug_assertions))]
        {
            env.get("PDD_LIVE_LOCAL_SKIP")
                .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        }
        #[cfg(not(any(test, debug_assertions)))]
        {
            false
        }
    };
    if !is_interactive_terminal(env) || skip {
        write_stderr_safe("Connect requires an interactive terminal.\n");
        return 3;
    }

    let (compiled_patterns, pattern_source) = if let Some(ref owner_pat) = owner_pattern {
        let Ok(re) = Regex::new(owner_pat) else {
            write_stderr_safe("Invalid --must-match regular expression.\n");
            return 2;
        };
        (vec![re], PatternSource::Owner)
    } else {
        let mut patterns = Vec::new();
        for host in hosts {
            let Some(pat) = builtin_must_match_pattern(host) else {
                write_stderr_safe(&format!(
                    "No trusted must_match pattern for {need}; supply --must-match.\n"
                ));
                return 2;
            };
            let Ok(re) = Regex::new(pat) else {
                write_stderr_safe(&format!(
                    "No trusted must_match pattern for {need}; supply --must-match.\n"
                ));
                return 2;
            };
            patterns.push(re);
        }
        (patterns, PatternSource::Builtin)
    };

    let auth_mode = if has_flag(options, "--separate-login") {
        TestApiAuthMode::SeparateLogin
    } else if has_flag(options, "--scoped-token") || hosts.iter().any(|h| h == "api.github.com") {
        TestApiAuthMode::ScopedToken
    } else {
        TestApiAuthMode::Key
    };

    let secret = read_hidden_secret(need, env).unwrap_or_default();
    if secret.trim().is_empty() || !compiled_patterns.iter().all(|re| re.is_match(&secret)) {
        write_stderr_safe(&format!(
            "Secret rejected for {need}: value does not match trusted pattern.\n"
        ));
        return 1;
    }

    let repo = canonical_repo_identity(&repo_root);
    let verification = verify_passkey("connect", &format!("{need}:{repo}"), Some(&repo_root), env);
    if !verification.is_valid() {
        write_stderr_safe("Connect requires a server-signed passkey verification.\n");
        return 3;
    }

    #[cfg(any(test, debug_assertions))]
    if env
        .get("PDD_TEST_KEYCHAIN_FAIL")
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    {
        write_stderr_safe(&format!(
            "Failed to store secret in signed OS keychain helper for {need}.\n"
        ));
        return 3;
    }

    let token_id = verification.token_id.unwrap_or_else(|| {
        let digest = sha256_hex(format!("{repo}:{need}:{}", now_secs()).as_bytes());
        format!("tok_{}", &digest[..16])
    });

    let binding = KeychainBinding {
        need: need.to_string(),
        repo: repo.clone(),
        hosts: hosts.clone(),
        approved_limits: *limits,
        auth_mode,
        pattern_source,
        server_signed: true,
        token_id,
        helper: SIGNED_KEYCHAIN_HELPER.to_string(),
    };

    if save_keychain_binding(&binding, &secret, env).is_err() {
        write_stderr_safe(&format!(
            "Failed to store secret in signed OS keychain helper for {need}.\n"
        ));
        return 3;
    }

    let _ = write_stdout_epipe_safe(&format!(
        "Connected {need} for repo {repo} via signed OS keychain helper ({}).\n",
        auth_mode.as_str()
    ));
    0
}

/// Execute `pdd auto-approve on --owner <owner>` or `pdd auto-approve off`.
pub fn run_auto_approve(
    operands: &[String],
    options: &BTreeMap<String, OptionValue>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    if has_flag(options, "--unsafe-no-sandbox") {
        write_stderr_safe("Auto-approve forbids --unsafe-no-sandbox.\n");
        return 2;
    }

    let Some(action) = operands.first().map(|s| s.trim()) else {
        write_stderr_safe(&format!("{AUTO_APPROVE_USAGE}\n"));
        return 2;
    };
    if operands.len() != 1 {
        write_stderr_safe(&format!("{AUTO_APPROVE_USAGE}\n"));
        return 2;
    }

    match action {
        "on" => {
            let Some(owner) = opt_str(options, "--owner")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            else {
                write_stderr_safe(&format!("{AUTO_APPROVE_USAGE}\n"));
                return 2;
            };
            let owner_norm = owner.to_ascii_lowercase();
            let repo_root = git_root(cwd);
            let verification =
                verify_passkey("auto_approve_on", &owner_norm, repo_root.as_deref(), env);
            if !verification.is_valid() {
                write_stderr_safe("Auto-approve requires a server-signed passkey verification.\n");
                return 3;
            }
            let mut policy = load_auto_approve_policy(env);
            policy.enabled = true;
            policy.owner = Some(owner_norm.clone());
            policy.approved_owners.insert(owner_norm.clone());
            policy.server_signed = true;
            policy.path_independent = true;
            policy.token_id = verification.token_id;
            if let Err(err) = save_auto_approve_policy(&policy, env) {
                write_stderr_safe(&format!("Failed to save auto-approve policy: {err}\n"));
                return 3;
            }
            let _ = write_stdout_epipe_safe(&format!(
                "Auto-approve enabled for owner {owner_norm} (server-signed, path-independent).\n"
            ));
            0
        }
        "off" => {
            if options.contains_key("--owner") {
                write_stderr_safe("Usage: pdd auto-approve off\n");
                return 2;
            }
            let disabled = AutoApprovePolicy {
                enabled: false,
                owner: None,
                approved_owners: Default::default(),
                server_signed: false,
                path_independent: false,
                token_id: None,
            };
            if let Err(err) = save_auto_approve_policy(&disabled, env) {
                write_stderr_safe(&format!("Failed to disable auto-approve policy: {err}\n"));
                return 3;
            }
            let _ = write_stdout_epipe_safe("Auto-approve disabled.\n");
            0
        }
        _ => {
            write_stderr_safe(&format!("{AUTO_APPROVE_USAGE}\n"));
            2
        }
    }
}

/// Apply one approved queue item to the owner's outside-repo approval stores.
///
/// Approving a queued `"owner"` item with a valid server-signed passkey activates
/// the server-signed `AutoApprovePolicy` for that owner AND saves the repo approval!
fn apply_approved_queue_item(
    item: &ApprovalQueueItem,
    token_id: Option<&str>,
    env: &BTreeMap<String, String>,
) {
    match item.kind.as_str() {
        "owner" => {
            if let Some(ref owner) = item.owner {
                let owner_norm = owner.trim().to_ascii_lowercase();
                if !owner_norm.is_empty() {
                    let mut policy = load_auto_approve_policy(env);
                    policy.enabled = true;
                    policy.server_signed = true;
                    policy.path_independent = true;
                    if policy.owner.is_none() {
                        policy.owner = Some(owner_norm.clone());
                    }
                    policy.approved_owners.insert(owner_norm);
                    if let Some(tid) = token_id {
                        policy.token_id = Some(tid.to_string());
                    }
                    let _ = save_auto_approve_policy(&policy, env);
                }
            }
            if let Some(ref repo) = item.repo {
                let _ = save_repo_approval(repo, env);
            }
        }
        "host" => {
            if let (Some(ref repo), Some(ref need), Some(ref host)) =
                (&item.repo, &item.need, &item.host)
            {
                if let Some(mut binding) = find_keychain_binding(repo, need, env) {
                    if let Some(secret) = load_keychain_secret(&binding.token_id, env) {
                        if !binding.hosts.contains(host) {
                            binding.hosts.push(host.clone());
                            binding.hosts.sort();
                        }
                        let _ = save_keychain_binding(&binding, &secret, env);
                    }
                }
            }
        }
        "higher_cap" => {
            if let (Some(ref repo), Some(ref need), Some(limits)) =
                (&item.repo, &item.need, item.limits)
            {
                if let Some(mut binding) = find_keychain_binding(repo, need, env) {
                    if let Some(secret) = load_keychain_secret(&binding.token_id, env) {
                        binding.approved_limits = limits;
                        let _ = save_keychain_binding(&binding, &secret, env);
                    }
                }
            }
        }
        "real" => {
            if let (Some(ref repo), Some(ref need), Some(ref target)) =
                (&item.repo, &item.need, &item.target)
            {
                let (per_run, per_24h) = match item.limits {
                    Some(l) => (l.max_calls_per_run, Some(l.max_calls_per_24h)),
                    None => (1, Some(10)),
                };
                let grant = RealApprovalGrant {
                    need: need.clone(),
                    repo: repo.clone(),
                    target: target.clone(),
                    max_calls_per_run: per_run,
                    max_calls_per_24h: per_24h,
                    expires_at_secs: now_secs().saturating_add(REAL_GRANT_TTL_SECS),
                };
                let _ = save_real_grant(&grant, env);
            }
        }
        _ => {}
    }
}

/// Execute `pdd approvals [--approve] [--json]`.
pub fn run_approvals(
    options: &BTreeMap<String, OptionValue>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    let approve = has_flag(options, "--approve");
    let json = has_flag(options, "--json");
    let queue = load_approval_queue(env);

    if !approve {
        if json {
            let payload = serde_json::json!({
                "pending": queue,
                "count": queue.len(),
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else if queue.is_empty() {
            let _ = write_stdout_epipe_safe("No pending approvals.\n");
        } else {
            for item in &queue {
                let _ = write_stdout_epipe_safe(&format!(
                    "{}: {} - {}\n",
                    item.id, item.kind, item.detail
                ));
            }
        }
        return 0;
    }

    if queue.is_empty() {
        if json {
            let _ = write_stdout_epipe_safe("{\"approved\":0,\"pending\":[]}\n");
        } else {
            let _ = write_stdout_epipe_safe("No pending approvals.\n");
        }
        return 0;
    }

    let ids: Vec<String> = queue.iter().map(|item| item.id.clone()).collect();
    let repo_root = git_root(cwd);
    let verification = verify_passkey("approve_queue", &ids.join(","), repo_root.as_deref(), env);
    if !verification.is_valid() {
        write_stderr_safe("Approval requires a server-signed passkey verification.\n");
        return 3;
    }

    for item in &queue {
        apply_approved_queue_item(item, verification.token_id.as_deref(), env);
    }
    if let Err(err) = save_approval_queue(&[], env) {
        write_stderr_safe(&format!("Failed to clear approval queue: {err}\n"));
        return 3;
    }

    if json {
        let payload = serde_json::json!({
            "approved": ids.len(),
            "ids": ids,
        });
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else {
        let _ = write_stdout_epipe_safe(&format!("Approved {} queued items.\n", ids.len()));
    }
    0
}

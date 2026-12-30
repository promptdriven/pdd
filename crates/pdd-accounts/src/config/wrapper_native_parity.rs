// Prompt: prompts/cli/wrapper-native-parity.prompt.md

//! Pure, deterministic native-parity launch and enrollment policies for
//! Codex `0.178.0` (`pdd codex`) and Claude Code `v2.1.349` (`pdd claude`).
//!
//! Zero file, network, process, or clock I/O.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// All 11 modern Claude Code `v2.1.349` conflicting routing/auth override env vars
/// that must be scrubbed from child environments in canonical order.
pub const MODERN_CLAUDE_STRIPPED_ENV_VARS: [&str; 11] = [
    "CLAUDE_CODE_USE_MANTLE",
    "CLAUDE_CODE_USE_GATEWAY",
    "CLAUDE_CODE_USE_ANTHROPIC_AWS",
    "CLAUDE_CODE_USE_ANTHROPIC_GOOGLE_CLOUD",
    "ANTHROPIC_UNIX_SOCKET",
    "ANTHROPIC_CUSTOM_HEADERS",
    "CLAUDE_CODE_OAUTH_REFRESH_TOKEN",
    "CLAUDE_CODE_OAUTH_TOKEN_FILE_DESCRIPTOR",
    "CLAUDE_CODE_API_KEY_FILE_DESCRIPTOR",
    "CLAUDE_CODE_HOST_CREDS_FILE",
    "CLAUDE_CODE_API_BASE_URL",
];

/// Single-line interactive stderr notice explaining why Codex connected apps are
/// disabled on borrowed seats (`is_owner == false`).
pub const CODEX_BORROWED_APPS_DISABLED_NOTICE: &str =
    "pdd-codex: connected apps are off on this borrowed seat (they stay private to the seat owner).";

pub const CODEX_POLICY_GLOBAL_VALUE_FLAGS: &[&str] = &[
    "-c",
    "--config",
    "--enable",
    "--disable",
    "--remote",
    "--remote-auth-token-env",
    "-i",
    "--image",
    "-m",
    "--model",
    "--local-provider",
    "-p",
    "--profile",
    "-s",
    "--sandbox",
    "-C",
    "--cd",
    "--add-dir",
    "-a",
    "--ask-for-approval",
    "--color",
    "--env",
];

const CODEX_OFFLINE_PASSTHROUGH_SUBCOMMANDS: &[&str] =
    &["help", "completion", "update", "sandbox", "app"];

const CODEX_OFFLINE_CONFIG_MIRROR_SUBCOMMANDS: &[&str] = &[
    "features",
    "apply",
    "a",
    "archive",
    "unarchive",
    "delete",
    "migrate-rollouts",
    "migrate-nfs-db",
];

const CODEX_LOCAL_MCP_SUBCOMMANDS: &[&str] = &["add", "remove", "list", "get"];

const CODEX_QUIET_NOTICE_SUBCOMMANDS: &[&str] = &[
    "plugin",
    "remote-control",
    "exec",
    "e",
    "review",
    "mcp",
    "app-server",
    "mcp-server",
    "exec-server",
];

const CLAUDE_POLICY_VALUE_FLAGS: &[&str] = &[
    "--add-dir",
    "--agent",
    "--agents",
    "--allowedTools",
    "--allowed-tools",
    "--disallowedTools",
    "--disallowed-tools",
    "--append-system-prompt",
    "--append-system-prompt-file",
    "--autocompact",
    "--betas",
    "--debug-file",
    "--effort",
    "--environment",
    "--fallback-model",
    "--file",
    "--input-format",
    "--json-schema",
    "--max-budget-usd",
    "--mcp-config",
    "--model",
    "-n",
    "--name",
    "--output-format",
    "--permission-mode",
    "--permission-prompts",
    "--permission-prompt-tool",
    "--plugin-dir",
    "--plugin-url",
    "--remote-control-session-name-prefix",
    "--session-id",
    "--setting-sources",
    "--settings",
    "--system-prompt",
    "--system-prompt-file",
    "--system-prompt-snapshot",
    "--tools",
];

const CLAUDE_POLICY_VARIADIC_VALUE_FLAGS: &[&str] = &[
    "--add-dir",
    "--allowedTools",
    "--allowed-tools",
    "--disallowedTools",
    "--disallowed-tools",
    "--betas",
    "--file",
    "--mcp-config",
    "--tools",
];

const CLAUDE_POLICY_OPTIONAL_VALUE_FLAGS: &[&str] = &[
    "--cloud",
    "-d",
    "--debug",
    "--from-pr",
    "--prompt-suggestions",
    "-r",
    "--rc",
    "--remote-control",
    "--resume",
    "--teleport",
    "-w",
    "--worktree",
];

const CLAUDE_POLICY_SESSION_ONLY_FLAGS: &[&str] = &[
    "--agent",
    "--agents",
    "--allow-account-switch",
    "--allow-dangerously-skip-permissions",
    "--allowedTools",
    "--allowed-tools",
    "--append-system-prompt",
    "--append-system-prompt-file",
    "--autocompact",
    "--bare",
    "--betas",
    "--bg",
    "--background",
    "-c",
    "--cloud",
    "--continue",
    "--chrome",
    "--no-chrome",
    "--dangerously-skip-permissions",
    "--desktop",
    "--disallowedTools",
    "--disallowed-tools",
    "--effort",
    "--fallback-model",
    "--file",
    "--fork-session",
    "--input-format",
    "--json-schema",
    "--max-budget-usd",
    "--mcp-config",
    "--model",
    "-n",
    "--name",
    "--no-session-persistence",
    "--output-format",
    "-p",
    "--print",
    "--permission-mode",
    "--permission-prompts",
    "--permission-prompt-tool",
    "-r",
    "--rc",
    "--remote-control",
    "--resume",
    "--restricted",
    "--safe-mode",
    "--session-id",
    "--strict-mcp-config",
    "--system-prompt",
    "--system-prompt-file",
    "--teleport",
    "--tools",
    "-w",
    "--worktree",
];

const CLAUDE_OFFLINE_PASSTHROUGH_SUBCOMMANDS: &[&str] = &[
    "mcp",
    "plugin",
    "plugins",
    "doctor",
    "auto-mode",
    "update",
    "upgrade",
    "install",
    "import",
    "purge",
    "agents",
    "attach",
    "logs",
    "stop",
    "kill",
    "rm",
    "respawn",
    "gateway",
    "accept-program",
];

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct CodexLaunchPolicyInput {
    #[serde(default)]
    pub argv: Vec<String>,
    pub is_owner: bool,
    pub auto_rotate: bool,
    #[serde(default)]
    pub lease_id: String,
    #[serde(default)]
    pub gateway_base_url: String,
    pub is_tty: bool,
    pub has_user_color_flag: bool,
    pub is_json_output: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct CodexMirrorPolicy {
    pub symlink_sqlite: bool,
    pub preserve_lock_siblings: bool,
    pub preserve_new_user_files: bool,
    pub preserve_config_comments: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct CodexLaunchPolicy {
    pub route: String,
    pub features_apps: bool,
    pub apps_disabled_notice: Option<String>,
    pub shell_snapshot: bool,
    pub preserve_user_openai_api_key: bool,
    pub refresh_token_url_override: Option<String>,
    pub suppress_seat_notice: bool,
    pub color_mode: String,
    pub mirror_policy: CodexMirrorPolicy,
}

/// Computes the route, feature flags, live TUI refresh hook, notice suppression,
/// TTY color handling, and runtime mirror policy for a `pdd codex` launch after
/// leading PDD wrapper flags have been stripped.
pub fn resolve_codex_launch_policy(input: &CodexLaunchPolicyInput) -> CodexLaunchPolicy {
    let mut first_pos: Option<&str> = None;
    let mut second_pos: Option<&str> = None;
    let mut has_help_or_version = false;
    let mut has_json_flag = false;

    let mut i = 0usize;
    while i < input.argv.len() {
        let token = input.argv[i].as_str();
        if token == "--" {
            break;
        }
        if matches!(token, "--help" | "-h" | "--version" | "-V") {
            has_help_or_version = true;
            i += 1;
            continue;
        }
        if matches!(token, "--json" | "--experimental-json") {
            has_json_flag = true;
            i += 1;
            continue;
        }
        if let Some((flag, _)) = token.split_once('=') {
            if flag.starts_with('-') {
                i += 1;
                continue;
            }
        }
        if CODEX_POLICY_GLOBAL_VALUE_FLAGS.contains(&token) {
            // Skip spaced flag value unless the next token is `--`.
            if input.argv.get(i + 1).is_some_and(|next| next == "--") {
                break;
            }
            i += 2;
            continue;
        }
        if token.starts_with('-') {
            i += 1;
            continue;
        }
        if first_pos.is_none() {
            first_pos = Some(token);
        } else if second_pos.is_none() {
            second_pos = Some(token);
        }
        i += 1;
    }

    let route = if has_help_or_version
        || first_pos.is_some_and(|s| CODEX_OFFLINE_PASSTHROUGH_SUBCOMMANDS.contains(&s))
        || (first_pos == Some("mcp") && matches!(second_pos, None | Some("help")))
    {
        "offline_passthrough"
    } else if first_pos == Some("login") {
        "login_help"
    } else if first_pos == Some("logout") {
        "logout"
    } else if (first_pos == Some("plugin") && second_pos == Some("marketplace"))
        || (first_pos == Some("mcp")
            && second_pos.is_some_and(|s| CODEX_LOCAL_MCP_SUBCOMMANDS.contains(&s)))
        || first_pos.is_some_and(|s| CODEX_OFFLINE_CONFIG_MIRROR_SUBCOMMANDS.contains(&s))
    {
        "offline_config_mirror"
    } else if matches!(first_pos, Some("exec" | "e" | "review")) {
        "leased_exec"
    } else {
        "leased_interactive"
    };

    let is_leased = matches!(route, "leased_interactive" | "leased_exec");
    // Borrowed-seat privacy guard (#4771): enable Codex connected apps (`features.apps`)
    // only when the caller owns the leased seat (both pinned and auto-rotating). Borrowed
    // seats (`is_owner == false`) disable `features.apps` so Codex does not call the
    // owner's blocked `/ps/mcp` connected apps and spam gateway 403s.
    let _ = input.auto_rotate;
    let features_apps = is_leased && input.is_owner;
    let refresh_token_url_override = if is_leased {
        let trimmed = input.gateway_base_url.trim().trim_end_matches('/');
        if trimmed.is_empty() {
            None
        } else {
            Some(format!("{trimmed}/oauth/token"))
        }
    } else {
        None
    };

    let suppress_seat_notice = !input.is_tty
        || input.is_json_output
        || route != "leased_interactive"
        || first_pos.is_some_and(|s| CODEX_QUIET_NOTICE_SUBCOMMANDS.contains(&s))
        || has_json_flag;

    let apps_disabled_notice =
        if route == "leased_interactive" && !input.is_owner && !suppress_seat_notice {
            Some(CODEX_BORROWED_APPS_DISABLED_NOTICE.to_string())
        } else {
            None
        };

    let color_mode = if input.has_user_color_flag {
        "user_override"
    } else if route == "leased_exec" && input.is_tty {
        "always"
    } else {
        "auto"
    };

    CodexLaunchPolicy {
        route: route.to_string(),
        features_apps,
        apps_disabled_notice,
        shell_snapshot: true,
        preserve_user_openai_api_key: true,
        refresh_token_url_override,
        suppress_seat_notice,
        color_mode: color_mode.to_string(),
        mirror_policy: CodexMirrorPolicy {
            symlink_sqlite: false,
            preserve_lock_siblings: true,
            preserve_new_user_files: true,
            preserve_config_comments: true,
        },
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct ClaudeLaunchPolicyInput {
    #[serde(default)]
    pub argv: Vec<String>,
    #[serde(default)]
    pub env_keys: Vec<String>,
    pub is_owner: bool,
    pub auto_rotate: bool,
    #[serde(default)]
    pub lease_id: String,
    #[serde(default)]
    pub pddg_grant: String,
    #[serde(default)]
    pub gateway_origin: String,
    #[serde(default)]
    pub rate_limit_tier: Option<String>,
    #[serde(default)]
    pub seat_label: Option<String>,
    #[serde(default)]
    pub owner_login: Option<String>,
    pub has_bare_flag: bool,
    pub has_print_flag: bool,
    #[serde(default)]
    pub output_format: Option<String>,
    pub inject_effort_opt_in: bool,
    pub is_window_1_with_replaced_cache: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct ClaudeLaunchPolicy {
    pub route: String,
    pub auth_env_mode: Option<String>,
    pub gateway_env: BTreeMap<String, String>,
    pub stripped_env_vars: Vec<String>,
    pub mutate_json_stdout: bool,
    pub keep_heartbeat_alive: bool,
}

/// Computes the route, auth environment mode, root-origin gateway variables,
/// scrubbed modern conflicting env keys, stdout JSON mutation rule, and
/// heartbeat continuity flag for a `pdd claude` launch after leading PDD flags
/// have been stripped.
pub fn resolve_claude_launch_policy(input: &ClaudeLaunchPolicyInput) -> ClaudeLaunchPolicy {
    let mut first_pos: Option<&str> = None;
    let mut second_pos: Option<&str> = None;
    let mut has_bg = false;
    let mut has_help_or_version = false;
    let mut has_session_only_before_subcmd = false;
    let mut has_any_session_only = false;

    let mut i = 0usize;
    while i < input.argv.len() {
        let token = input.argv[i].as_str();
        if token == "--" {
            break;
        }
        if matches!(token, "--bg" | "--background") {
            has_bg = true;
            has_any_session_only = true;
            if first_pos.is_none() {
                has_session_only_before_subcmd = true;
            }
            i += 1;
            continue;
        }
        if matches!(token, "--help" | "-h" | "--version" | "-v") {
            has_help_or_version = true;
            i += 1;
            continue;
        }
        if let Some((flag_name, _)) = token.split_once('=').filter(|_| token.starts_with('-')) {
            if CLAUDE_POLICY_SESSION_ONLY_FLAGS.contains(&flag_name) {
                has_any_session_only = true;
                if first_pos.is_none() {
                    has_session_only_before_subcmd = true;
                }
            }
            i += 1;
            continue;
        }
        if CLAUDE_POLICY_SESSION_ONLY_FLAGS.contains(&token) {
            has_any_session_only = true;
            if first_pos.is_none() {
                has_session_only_before_subcmd = true;
            }
        }
        if CLAUDE_POLICY_VARIADIC_VALUE_FLAGS.contains(&token) {
            if input.argv.get(i + 1).is_some_and(|next| next == "--") {
                break;
            }
            if i + 1 < input.argv.len() {
                i += 1;
                while i + 1 < input.argv.len()
                    && input.argv[i + 1] != "--"
                    && !input.argv[i + 1].starts_with('-')
                {
                    i += 1;
                }
            }
            i += 1;
            continue;
        }
        if CLAUDE_POLICY_VALUE_FLAGS.contains(&token) {
            if input.argv.get(i + 1).is_some_and(|next| next == "--") {
                break;
            }
            i += 2;
            continue;
        }
        if CLAUDE_POLICY_OPTIONAL_VALUE_FLAGS.contains(&token) {
            if let Some(next) = input.argv.get(i + 1) {
                if next != "--" && !next.starts_with('-') {
                    i += 1;
                }
            }
            i += 1;
            continue;
        }
        if token.starts_with('-') {
            i += 1;
            continue;
        }
        if first_pos.is_none() {
            first_pos = Some(token);
        } else if second_pos.is_none() {
            second_pos = Some(token);
        }
        i += 1;
    }

    let route = if has_bg {
        "refuse_detached"
    } else if has_help_or_version {
        "offline_passthrough"
    } else if !has_session_only_before_subcmd
        && first_pos == Some("auth")
        && second_pos == Some("status")
    {
        "auth_status_pdd"
    } else if !has_session_only_before_subcmd
        && (matches!(first_pos, Some("login" | "setup-token"))
            || (first_pos == Some("auth") && second_pos == Some("login")))
    {
        "login_help"
    } else if !has_session_only_before_subcmd
        && (first_pos == Some("logout")
            || (first_pos == Some("auth") && second_pos == Some("logout")))
    {
        "logout"
    } else if !has_any_session_only
        && (first_pos.is_some_and(|s| CLAUDE_OFFLINE_PASSTHROUGH_SUBCOMMANDS.contains(&s))
            || first_pos == Some("auth"))
    {
        "offline_passthrough"
    } else {
        "leased"
    };

    let stripped_env_vars: Vec<String> = MODERN_CLAUDE_STRIPPED_ENV_VARS
        .iter()
        .filter(|&&key| input.env_keys.iter().any(|ek| ek == key))
        .map(|&key| key.to_string())
        .collect();

    let is_leased = route == "leased";
    let (auth_env_mode, gateway_env) = if is_leased {
        let origin = input
            .gateway_origin
            .trim()
            .trim_end_matches('/')
            .to_string();
        let mut env_map = BTreeMap::new();
        env_map.insert("ANTHROPIC_BASE_URL".to_string(), origin.clone());
        env_map.insert("CLAUDE_CODE_API_BASE_URL".to_string(), origin.clone());
        env_map.insert("CLAUDE_CODE_GB_BASE_URL".to_string(), origin);
        env_map.insert(
            "CLAUDE_CODE_ENDPOINT_SERVES_WEB_SEARCH".to_string(),
            "1".to_string(),
        );
        env_map.insert("DISABLE_LOGIN_COMMAND".to_string(), "1".to_string());
        env_map.insert("DISABLE_LOGOUT_COMMAND".to_string(), "1".to_string());
        env_map.insert("ANTHROPIC_AUTH_TOKEN".to_string(), String::new());
        if let Some(tier) = input
            .rate_limit_tier
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            env_map.insert("CLAUDE_CODE_RATE_LIMIT_TIER".to_string(), tier.to_string());
        }
        if let Some(seat) = input
            .seat_label
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            env_map.insert("PDD_ACTIVE_SEAT".to_string(), seat.to_string());
        }
        if let Some(owner) = input
            .owner_login
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            env_map.insert("PDD_ACTIVE_ACCOUNT_OWNER".to_string(), owner.to_string());
        }
        let mode = if input.has_bare_flag {
            env_map.insert("ANTHROPIC_API_KEY".to_string(), input.pddg_grant.clone());
            "api_key"
        } else {
            env_map.insert(
                "CLAUDE_CODE_OAUTH_TOKEN".to_string(),
                input.pddg_grant.clone(),
            );
            env_map.insert("ANTHROPIC_API_KEY".to_string(), String::new());
            "oauth_token"
        };
        (Some(mode.to_string()), env_map)
    } else {
        (None, BTreeMap::new())
    };

    let output_is_json = input
        .output_format
        .as_deref()
        .is_some_and(|fmt| fmt.trim().eq_ignore_ascii_case("json"));
    let mutate_json_stdout = input.has_print_flag && output_is_json && input.inject_effort_opt_in;
    // Window 1 keeps heartbeating its own lease even if Window 2 replaced v2/lease.json.
    let _ = input.is_window_1_with_replaced_cache;
    let keep_heartbeat_alive = is_leased;

    ClaudeLaunchPolicy {
        route: route.to_string(),
        auth_env_mode,
        gateway_env,
        stripped_env_vars,
        mutate_json_stdout,
        keep_heartbeat_alive,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct ClaudeEnrollmentInput {
    pub mode: String,
    #[serde(default)]
    pub access_token: Option<String>,
    #[serde(default)]
    pub has_refresh_token: bool,
    #[serde(default)]
    pub scopes: Option<Vec<String>>,
    #[serde(default)]
    pub subscription_type: Option<String>,
    #[serde(default)]
    pub rate_limit_tier: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct ClaudeEnrollmentClassification {
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inference_only: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub has_refresh_token: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scopes: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub subscription_type: Option<Option<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rate_limit_tier: Option<Option<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

impl ClaudeEnrollmentClassification {
    fn err(code: &str) -> Self {
        Self {
            ok: false,
            mode: None,
            inference_only: None,
            has_refresh_token: None,
            scopes: None,
            subscription_type: None,
            rate_limit_tier: None,
            error: Some(code.to_string()),
        }
    }
}

fn normalize_optional_string(raw: Option<&str>) -> Option<String> {
    raw.map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

/// Validates and classifies a Claude credential enrollment payload (`full_oauth`
/// or legacy `setup_token` / `setup-token`).
pub fn classify_claude_enrollment(input: &ClaudeEnrollmentInput) -> ClaudeEnrollmentClassification {
    let normalized_mode = match input.mode.trim().to_ascii_lowercase().as_str() {
        "full_oauth" => "full_oauth",
        "setup_token" | "setup-token" => "setup_token",
        _ => return ClaudeEnrollmentClassification::err("invalid_mode"),
    };

    if normalize_optional_string(input.access_token.as_deref()).is_none() {
        return ClaudeEnrollmentClassification::err("missing_access_token");
    }

    let subscription_type = normalize_optional_string(input.subscription_type.as_deref());
    let rate_limit_tier = normalize_optional_string(input.rate_limit_tier.as_deref());

    if normalized_mode == "full_oauth" {
        if !input.has_refresh_token {
            return ClaudeEnrollmentClassification::err("missing_refresh_token");
        }
        let mut seen = BTreeSet::new();
        let mut scopes = Vec::new();
        if let Some(raw_scopes) = &input.scopes {
            for scope in raw_scopes {
                let trimmed = scope.trim();
                if !trimmed.is_empty() && seen.insert(trimmed.to_string()) {
                    scopes.push(trimmed.to_string());
                }
            }
        }
        return ClaudeEnrollmentClassification {
            ok: true,
            mode: Some("full_oauth".to_string()),
            inference_only: Some(false),
            has_refresh_token: Some(true),
            scopes: Some(scopes),
            subscription_type: Some(subscription_type),
            rate_limit_tier: Some(rate_limit_tier),
            error: None,
        };
    }

    ClaudeEnrollmentClassification {
        ok: true,
        mode: Some("setup_token".to_string()),
        inference_only: Some(true),
        has_refresh_token: Some(false),
        scopes: Some(vec!["user:inference".to_string()]),
        subscription_type: Some(subscription_type),
        rate_limit_tier: Some(rate_limit_tier),
        error: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;
    use std::path::Path;

    fn run_runtime_scenario(rel_path: &str) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let raw = std::fs::read_to_string(root.join(rel_path)).expect("read scenario json");
        let doc: Value = serde_json::from_str(&raw).expect("parse scenario json");
        let steps = doc["steps"].as_array().expect("steps array");
        for step in steps {
            let id = step["id"].as_str().unwrap_or("<unnamed>");
            let op = step["op"].as_str().expect("op");
            let result = match op {
                "resolve_codex_launch_policy" => {
                    let input: CodexLaunchPolicyInput =
                        serde_json::from_value(step["input"].clone()).expect("codex input");
                    serde_json::to_value(resolve_codex_launch_policy(&input)).unwrap()
                }
                "resolve_claude_launch_policy" => {
                    let input: ClaudeLaunchPolicyInput =
                        serde_json::from_value(step["input"].clone()).expect("claude input");
                    serde_json::to_value(resolve_claude_launch_policy(&input)).unwrap()
                }
                "classify_claude_enrollment" => {
                    let input: ClaudeEnrollmentInput =
                        serde_json::from_value(step["input"].clone()).expect("enroll input");
                    serde_json::to_value(classify_claude_enrollment(&input)).unwrap()
                }
                other => panic!("unexpected op {other} in {id}"),
            };
            let checks = step["checks"].as_object().expect("checks map");
            for (ac, assertions) in checks {
                for assertion in assertions.as_array().expect("assertions array") {
                    let arr = assertion.as_array().expect("assertion tuple");
                    assert_eq!(arr[0].as_str(), Some("result"));
                    let pointer = arr[1].as_str().expect("pointer");
                    let operator = arr[2].as_str().expect("operator");
                    let expected = &arr[3];
                    let actual = result.pointer(pointer);
                    match operator {
                        "=" => assert_eq!(
                            actual,
                            Some(expected),
                            "step={id} ac={ac} ptr={pointer} result={result}"
                        ),
                        "exists" => assert_eq!(
                            actual.is_some(),
                            expected.as_bool().expect("bool"),
                            "step={id} ac={ac} ptr={pointer} result={result}"
                        ),
                        "count" => {
                            let len = actual
                                .and_then(Value::as_array)
                                .map(Vec::len)
                                .expect("array for count");
                            assert_eq!(
                                len as u64,
                                expected.as_u64().expect("u64"),
                                "step={id} ac={ac} ptr={pointer} result={result}"
                            );
                        }
                        other => panic!("unsupported operator {other}"),
                    }
                }
            }
        }
    }

    #[test]
    fn replays_codex_native_parity_runtime_scenarios() {
        run_runtime_scenario("test/runtime/codex-native-parity.json");
    }

    #[test]
    fn replays_claude_native_parity_runtime_scenarios() {
        run_runtime_scenario("test/runtime/claude-native-parity.json");
    }

    #[test]
    fn classify_claude_enrollment_normalizes_modes_and_dedups_scopes() {
        let hyphen = classify_claude_enrollment(&ClaudeEnrollmentInput {
            mode: "  SETUP-TOKEN ".into(),
            access_token: Some("tok-1".into()),
            has_refresh_token: false,
            scopes: None,
            subscription_type: Some(" pro ".into()),
            rate_limit_tier: Some("   ".into()),
        });
        assert!(hyphen.ok);
        assert_eq!(hyphen.mode.as_deref(), Some("setup_token"));
        assert_eq!(hyphen.inference_only, Some(true));
        assert_eq!(hyphen.scopes, Some(vec!["user:inference".to_string()]));
        assert_eq!(hyphen.subscription_type, Some(Some("pro".to_string())));
        assert_eq!(hyphen.rate_limit_tier, Some(None));

        let invalid = classify_claude_enrollment(&ClaudeEnrollmentInput {
            mode: "api_key".into(),
            access_token: Some("tok-1".into()),
            has_refresh_token: true,
            scopes: None,
            subscription_type: None,
            rate_limit_tier: None,
        });
        assert!(!invalid.ok);
        assert_eq!(invalid.error.as_deref(), Some("invalid_mode"));

        let dedup = classify_claude_enrollment(&ClaudeEnrollmentInput {
            mode: "full_oauth".into(),
            access_token: Some("tok-2".into()),
            has_refresh_token: true,
            scopes: Some(vec![
                " user:profile ".into(),
                "".into(),
                "user:inference".into(),
                "user:profile".into(),
            ]),
            subscription_type: None,
            rate_limit_tier: None,
        });
        assert!(dedup.ok);
        assert_eq!(
            dedup.scopes,
            Some(vec![
                "user:profile".to_string(),
                "user:inference".to_string()
            ])
        );
    }
}

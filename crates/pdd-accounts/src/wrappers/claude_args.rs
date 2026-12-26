// Prompt: prompts/cli/pdd-claude.prompt.md

//! Claude CLI flag tables, `--settings` extraction/merging, `--` arg splicing,
//! and invocation classification matching `src/accounts/claude-args.mjs` and `src/pdd-claude.mjs`.

use super::session::{parse_wrapper_leading_args, WrapperInvocation};
use crate::core::types::CloudAccountsError;
use serde_json::{Map, Value};
use std::fs;
use std::path::Path;

pub const CLAUDE_VALUE_FLAGS: &[&str] = &[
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

pub const CLAUDE_VARIADIC_VALUE_FLAGS: &[&str] = &[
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

pub const CLAUDE_OPTIONAL_VALUE_FLAGS: &[&str] = &[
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

pub const CLAUDE_BOOL_FLAGS: &[&str] = &[
    "--allow-account-switch",
    "--allow-dangerously-skip-permissions",
    "--ax-screen-reader",
    "--bare",
    "--bg",
    "--background",
    "--brief",
    "-c",
    "--continue",
    "--chrome",
    "--no-chrome",
    "--dangerously-skip-permissions",
    "--desktop",
    "--disable-slash-commands",
    "--exclude-dynamic-system-prompt-sections",
    "--fork-session",
    "--forward-subagent-text",
    "--ide",
    "--no-ide",
    "--include-hook-events",
    "--include-partial-messages",
    "--no-session-persistence",
    "-p",
    "--print",
    "--replay-user-messages",
    "--restricted",
    "--safe-mode",
    "--strict-mcp-config",
    "--tmux",
    "--verbose",
];

pub const CLAUDE_SESSION_ONLY_FLAGS: &[&str] = &[
    "--agent",
    "--agents",
    "--allow-account-switch",
    "--allow-dangerously-skip-permissions",
    "--autocompact",
    "--cloud",
    "--desktop",
    "--effort",
    "--model",
    "--rc",
    "--remote-control",
    "--teleport",
    "--allowedTools",
    "--allowed-tools",
    "--append-system-prompt",
    "--append-system-prompt-file",
    "--bare",
    "--betas",
    "--bg",
    "--background",
    "-c",
    "--continue",
    "--chrome",
    "--no-chrome",
    "--dangerously-skip-permissions",
    "--disallowedTools",
    "--disallowed-tools",
    "--fallback-model",
    "--file",
    "--fork-session",
    "--input-format",
    "--json-schema",
    "--max-budget-usd",
    "--mcp-config",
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
    "--resume",
    "--restricted",
    "--safe-mode",
    "--session-id",
    "--strict-mcp-config",
    "--system-prompt",
    "--system-prompt-file",
    "--tools",
    "-w",
    "--worktree",
];

const NO_LEASE_TOP_FLAGS: &[&str] = &["--version", "-v", "--help", "-h"];
const PASS_THROUGH_SUBCOMMANDS: &[&str] = &[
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

fn is_known_claude_or_wrapper_option(token: &str) -> bool {
    if token.is_empty() {
        return false;
    }
    if token == "--"
        || token == "--account"
        || token.starts_with("--account=")
        || token == "--allow-credits"
        || token == "--no-credits"
        || token == "--pdd-help"
    {
        return true;
    }
    let flag_name = if token.starts_with("--") {
        token.split('=').next().unwrap_or(token)
    } else {
        token
    };
    NO_LEASE_TOP_FLAGS.contains(&flag_name)
        || CLAUDE_VALUE_FLAGS.contains(&flag_name)
        || CLAUDE_OPTIONAL_VALUE_FLAGS.contains(&flag_name)
        || CLAUDE_BOOL_FLAGS.contains(&flag_name)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedClaudeArgs {
    preferred_account: Option<String>,
    allow_paid_credits: Option<bool>,
    show_pdd_help: bool,
    claude_args: Vec<String>,
    misplaced_wrapper_flag: Option<&'static str>,
}

impl ParsedClaudeArgs {
    pub fn preferred_account(&self) -> Option<&str> {
        self.preferred_account.as_deref()
    }

    pub fn allow_paid_credits(&self) -> Option<bool> {
        self.allow_paid_credits
    }

    pub fn show_pdd_help(&self) -> bool {
        self.show_pdd_help
    }

    pub fn claude_args(&self) -> &[String] {
        &self.claude_args
    }

    pub fn misplaced_wrapper_flag(&self) -> Option<&'static str> {
        self.misplaced_wrapper_flag
    }
}

pub fn parse_pdd_claude_args(argv: &[String]) -> Result<ParsedClaudeArgs, CloudAccountsError> {
    parse_claude_args(argv, WrapperInvocation::Standalone)
}

pub(super) fn parse_claude_args(
    argv: &[String],
    invocation: WrapperInvocation,
) -> Result<ParsedClaudeArgs, CloudAccountsError> {
    let usage = "Missing value for --account. Usage: pdd-claude --account <label> [CLAUDE_ARGS...]";
    let parsed = parse_wrapper_leading_args(
        argv,
        is_known_claude_or_wrapper_option,
        usage,
        usage,
        "invalid_args",
        2,
        invocation,
    )?;
    let allow_paid_credits = parsed.allow_paid_credits();
    let misplaced_wrapper_flag = parsed.misplaced_wrapper_flag();
    let (preferred_account, show_pdd_help, claude_args) = parsed.into_parts();
    Ok(ParsedClaudeArgs {
        preferred_account,
        allow_paid_credits,
        show_pdd_help,
        claude_args,
        misplaced_wrapper_flag,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClaudeInvocation {
    mode: &'static str,
    subcommand: Option<String>,
    subcommand_arg: Option<String>,
    has_bare_flag: bool,
    has_background_flag: bool,
    has_print_flag: bool,
    has_print_format_flag: bool,
    has_no_session_persistence_flag: bool,
    output_format: Option<String>,
    effort: Option<String>,
    pub(super) resume_id: Option<String>,
}

impl ClaudeInvocation {
    pub fn mode(&self) -> &'static str {
        self.mode
    }

    pub fn subcommand(&self) -> Option<&str> {
        self.subcommand.as_deref()
    }

    pub fn subcommand_arg(&self) -> Option<&str> {
        self.subcommand_arg.as_deref()
    }

    pub fn has_bare_flag(&self) -> bool {
        self.has_bare_flag
    }

    pub fn has_background_flag(&self) -> bool {
        self.has_background_flag
    }

    pub fn has_print_flag(&self) -> bool {
        self.has_print_flag
    }

    pub fn has_no_session_persistence_flag(&self) -> bool {
        self.has_no_session_persistence_flag
    }

    pub fn allows_herdr_resume_reporting(&self) -> bool {
        !self.has_print_flag
            && !self.has_print_format_flag
            && !self.has_no_session_persistence_flag
            && !self.has_bare_flag
    }

    pub(super) fn output_format(&self) -> Option<&str> {
        self.output_format.as_deref()
    }

    pub(super) fn effort(&self) -> Option<&str> {
        self.effort.as_deref()
    }
}

pub fn inspect_claude_invocation(claude_args: &[String]) -> ClaudeInvocation {
    let mut subcommand: Option<String> = None;
    let mut subcommand_arg: Option<String> = None;
    let mut has_help_or_version = false;
    let mut saw_bare_flag = false;
    let mut saw_background_flag = false;
    let mut has_print_flag = false;
    let mut has_print_format_flag = false;
    let mut has_no_session_persistence_flag = false;
    let mut has_session_only_before_subcmd = false;
    let mut has_any_session_only = false;
    let mut output_format = None;
    let mut effort = None;
    let mut resume_id = None;

    let mut i = 0usize;
    while i < claude_args.len() {
        let token = &claude_args[i];
        if token == "--" {
            break;
        }
        if NO_LEASE_TOP_FLAGS.contains(&token.as_str()) {
            has_help_or_version = true;
            i += 1;
            continue;
        }
        if token == "--bare" {
            has_any_session_only = true;
            if subcommand.is_none() {
                has_session_only_before_subcmd = true;
            }
            saw_bare_flag = true;
            i += 1;
            continue;
        }
        if token == "--bg" || token == "--background" {
            has_any_session_only = true;
            if subcommand.is_none() {
                has_session_only_before_subcmd = true;
            }
            saw_background_flag = true;
            i += 1;
            continue;
        }
        if let Some(value) = token.strip_prefix("-r=") {
            has_any_session_only = true;
            if subcommand.is_none() {
                has_session_only_before_subcmd = true;
            }
            if !value.is_empty() {
                resume_id = Some(value.to_string());
            }
            i += 1;
            continue;
        }
        if let Some((flag_name, value)) = token.split_once('=').filter(|_| token.starts_with("--"))
        {
            if CLAUDE_SESSION_ONLY_FLAGS.contains(&flag_name) {
                has_any_session_only = true;
                if subcommand.is_none() {
                    has_session_only_before_subcmd = true;
                }
            }
            match flag_name {
                "--output-format" => {
                    has_print_format_flag = true;
                    output_format = Some(value.to_string());
                }
                "--input-format" => {
                    has_print_format_flag = true;
                }
                "--effort" => effort = Some(value.to_string()),
                "--resume" if !value.is_empty() => {
                    resume_id = Some(value.to_string());
                }
                "--no-session-persistence" if value != "false" => {
                    has_no_session_persistence_flag = true;
                }
                "--print" if !value.eq_ignore_ascii_case("false") => {
                    has_print_flag = true;
                }
                "--bare" if !value.eq_ignore_ascii_case("false") => {
                    saw_bare_flag = true;
                }
                _ => {}
            }
            i += 1;
            continue;
        }
        if CLAUDE_SESSION_ONLY_FLAGS.contains(&token.as_str()) {
            has_any_session_only = true;
            if subcommand.is_none() {
                has_session_only_before_subcmd = true;
            }
        }
        if CLAUDE_VARIADIC_VALUE_FLAGS.contains(&token.as_str()) {
            if claude_args.get(i + 1).is_some_and(|next| next == "--") {
                break;
            }
            if i + 1 < claude_args.len() {
                i += 1;
                while i + 1 < claude_args.len()
                    && claude_args[i + 1] != "--"
                    && !claude_args[i + 1].starts_with('-')
                {
                    i += 1;
                }
            }
            i += 1;
            continue;
        }
        if CLAUDE_VALUE_FLAGS.contains(&token.as_str()) {
            let value = claude_args.get(i + 1);
            if value.is_some_and(|next| next == "--") {
                break;
            }
            match token.as_str() {
                "--output-format" => {
                    has_print_format_flag = true;
                    output_format = value.cloned();
                }
                "--input-format" => {
                    has_print_format_flag = true;
                }
                "--effort" => effort = value.cloned(),
                _ => {}
            }
            i += 2;
            continue;
        }
        if CLAUDE_OPTIONAL_VALUE_FLAGS.contains(&token.as_str()) {
            if let Some(next) = claude_args.get(i + 1) {
                if next != "--" && !next.starts_with('-') {
                    if matches!(token.as_str(), "--resume" | "-r") {
                        resume_id = Some(next.clone());
                    }
                    i += 1;
                }
            }
            i += 1;
            continue;
        }
        if matches!(token.as_str(), "-p" | "--print") {
            has_print_flag = true;
            has_any_session_only = true;
            if subcommand.is_none() {
                has_session_only_before_subcmd = true;
            }
            i += 1;
            continue;
        }
        if token == "--no-session-persistence" {
            has_no_session_persistence_flag = true;
            has_any_session_only = true;
            if subcommand.is_none() {
                has_session_only_before_subcmd = true;
            }
            i += 1;
            continue;
        }
        if token.starts_with('-') && !token.starts_with("--") && token.len() > 2 {
            let cluster = &token[1..];
            // Only recognize clusters composed exclusively of Claude top-level short flags
            // (`-p`, `-c`, `-v`, `-h`, optionally terminated by a value-taking short option
            // `-r`, `-d`, `-w`, `-n` whose attached value may contain `=`, e.g. `-pnjob=nightly`)
            // so subcommand attached values like `mcp add -sproject` or `-thttp` and malformed
            // `-p=foo` tokens are never misclassified as `--print`.
            let mut saw_p = false;
            let mut valid_cluster = true;
            let mut trailing_value_opt: Option<char> = None;
            let mut chars = cluster.chars().peekable();
            while let Some(ch) = chars.next() {
                match ch {
                    'p' => saw_p = true,
                    'c' | 'v' | 'h' => {}
                    'r' | 'd' | 'w' | 'n' => {
                        if chars.peek().is_none() {
                            trailing_value_opt = Some(ch);
                        }
                        break;
                    }
                    _ => {
                        valid_cluster = false;
                        break;
                    }
                }
            }
            if valid_cluster {
                if saw_p {
                    has_print_flag = true;
                    has_any_session_only = true;
                    if subcommand.is_none() {
                        has_session_only_before_subcmd = true;
                    }
                }
                if let Some(opt) = trailing_value_opt {
                    if let Some(next) = claude_args.get(i + 1).map(String::as_str) {
                        if next == "--" {
                            break;
                        }
                        // `-n` takes a required operand; `-r`, `-d`, `-w` take optional operands
                        // and must NOT swallow a subsequent flag such as `-cd --print` or `-cr -p`.
                        let consumes_next = opt == 'n' || !next.starts_with('-');
                        if consumes_next {
                            if opt == 'r' && !next.is_empty() {
                                resume_id = Some(next.to_string());
                            }
                            i += 2;
                            continue;
                        }
                    }
                }
            }
            i += 1;
            continue;
        }
        if CLAUDE_BOOL_FLAGS.contains(&token.as_str()) || token.starts_with('-') {
            i += 1;
            continue;
        }
        if subcommand.is_none() {
            subcommand = Some(token.clone());
        } else if subcommand_arg.is_none() {
            subcommand_arg = Some(token.clone());
        }
        i += 1;
    }

    let mode = if has_help_or_version {
        "pass_through"
    } else if !has_session_only_before_subcmd
        && (subcommand.as_deref() == Some("logout")
            || (subcommand.as_deref() == Some("auth")
                && subcommand_arg.as_deref() == Some("logout")))
    {
        "logout"
    } else if !has_session_only_before_subcmd
        && subcommand.as_deref() == Some("auth")
        && subcommand_arg.as_deref() == Some("status")
    {
        "auth_status_pdd"
    } else if !has_session_only_before_subcmd
        && (matches!(subcommand.as_deref(), Some("login" | "setup-token"))
            || (subcommand.as_deref() == Some("auth")
                && subcommand_arg.as_deref() == Some("login")))
    {
        "login_hint"
    } else if !has_any_session_only
        && (subcommand.as_deref() == Some("auth")
            || subcommand
                .as_deref()
                .is_some_and(|s| PASS_THROUGH_SUBCOMMANDS.contains(&s)))
    {
        "pass_through"
    } else {
        "leased"
    };

    let has_bare_flag = saw_bare_flag && mode == "leased";
    let has_background_flag = saw_background_flag && mode == "leased";

    ClaudeInvocation {
        mode,
        subcommand,
        subcommand_arg,
        has_bare_flag,
        has_background_flag,
        has_print_flag,
        has_print_format_flag,
        has_no_session_persistence_flag,
        output_format,
        effort,
        resume_id,
    }
}

pub fn find_claude_double_dash_index(claude_args: &[String]) -> Option<usize> {
    let mut i = 0;
    while i < claude_args.len() {
        let token = &claude_args[i];
        if token == "--" {
            return Some(i);
        }
        if token.starts_with("--") && token.contains('=') {
            i += 1;
            continue;
        }
        if CLAUDE_VALUE_FLAGS.contains(&token.as_str()) {
            i += 2;
            continue;
        }
        i += 1;
    }
    None
}

pub fn splice_claude_extra_args(args: &[String], extra_args: &[String]) -> Vec<String> {
    if extra_args.is_empty() {
        return args.to_vec();
    }
    match find_claude_double_dash_index(args) {
        None => {
            let mut out = args.to_vec();
            out.extend_from_slice(extra_args);
            out
        }
        Some(dd) => {
            let mut out = Vec::with_capacity(args.len() + extra_args.len());
            out.extend_from_slice(&args[..dd]);
            out.extend_from_slice(extra_args);
            out.extend_from_slice(&args[dd..]);
            out
        }
    }
}

#[derive(Debug, Clone)]
pub struct ExtractedClaudeSettings {
    stripped_args: Vec<String>,
    user_settings: Option<Map<String, Value>>,
}

impl ExtractedClaudeSettings {
    pub fn stripped_args(&self) -> &[String] {
        &self.stripped_args
    }

    pub fn user_settings(&self) -> Option<&Map<String, Value>> {
        self.user_settings.as_ref()
    }
}

pub fn extract_and_parse_user_claude_settings(
    claude_args: &[String],
    cwd: &Path,
) -> Result<ExtractedClaudeSettings, CloudAccountsError> {
    let mut stripped_args = Vec::with_capacity(claude_args.len());
    let mut last_raw_settings: Option<String> = None;
    let mut saw_double_dash = false;

    let mut i = 0usize;
    while i < claude_args.len() {
        let token = &claude_args[i];
        if saw_double_dash {
            stripped_args.push(token.clone());
            i += 1;
            continue;
        }
        if token == "--" {
            saw_double_dash = true;
            stripped_args.push(token.clone());
            i += 1;
            continue;
        }
        if token == "--settings" {
            let Some(next) = claude_args.get(i + 1) else {
                return Err(CloudAccountsError::new(
                    "Missing value for --settings.",
                    "invalid_settings",
                )
                .with_exit_code(2));
            };
            last_raw_settings = Some(next.clone());
            i += 2;
            continue;
        }
        if let Some(rest) = token.strip_prefix("--settings=") {
            last_raw_settings = Some(rest.to_string());
            i += 1;
            continue;
        }
        if !token.contains('=') && CLAUDE_VALUE_FLAGS.contains(&token.as_str()) {
            stripped_args.push(token.clone());
            if let Some(next) = claude_args.get(i + 1) {
                stripped_args.push(next.clone());
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        stripped_args.push(token.clone());
        i += 1;
    }

    let Some(raw_val) = last_raw_settings else {
        return Ok(ExtractedClaudeSettings {
            stripped_args,
            user_settings: None,
        });
    };

    let trimmed = raw_val.trim();
    if trimmed.is_empty() {
        return Err(CloudAccountsError::new(
            "Empty value provided to --settings.",
            "invalid_settings",
        )
        .with_exit_code(2));
    }

    let parsed: Value = if trimmed.starts_with('{') || trimmed.starts_with('[') {
        serde_json::from_str(trimmed).map_err(|err| {
            CloudAccountsError::new(
                format!("Invalid JSON passed to --settings: {err}"),
                "invalid_settings",
            )
            .with_exit_code(2)
        })?
    } else {
        let target_path = cwd.join(trimmed);
        let raw_text = fs::read_to_string(&target_path).map_err(|err| {
            CloudAccountsError::new(
                format!("Could not read --settings file \"{trimmed}\": {err}"),
                "invalid_settings",
            )
            .with_exit_code(2)
        })?;
        serde_json::from_str(&raw_text).map_err(|err| {
            CloudAccountsError::new(
                format!("Invalid JSON in --settings file \"{trimmed}\": {err}"),
                "invalid_settings",
            )
            .with_exit_code(2)
        })?
    };

    let Some(obj) = parsed.as_object() else {
        return Err(CloudAccountsError::new(
            "--settings must resolve to a JSON object.",
            "invalid_settings",
        )
        .with_exit_code(2));
    };

    Ok(ExtractedClaudeSettings {
        stripped_args,
        user_settings: Some(obj.clone()),
    })
}

pub fn inject_claude_settings_arg(stripped_args: &[String], settings_path: &Path) -> Vec<String> {
    let mut out = Vec::with_capacity(stripped_args.len() + 2);
    out.push("--settings".to_string());
    out.push(settings_path.to_string_lossy().into_owned());
    out.extend_from_slice(stripped_args);
    out
}

#[cfg(test)]
mod tests {
    use super::inspect_claude_invocation;

    fn args(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn inspect_tracks_last_effort_and_output_format_before_double_dash() {
        let inv = inspect_claude_invocation(&args(&[
            "-p",
            "hi",
            "--output-format",
            "text",
            "--effort=low",
            "--output-format=json",
            "--effort",
            "max",
            "--",
            "--effort",
            "ignored",
            "--output-format",
            "stream-json",
        ]));
        assert_eq!(inv.mode(), "leased");
        assert_eq!(inv.output_format(), Some("json"));
        assert_eq!(inv.effort(), Some("max"));
    }

    #[test]
    fn inspect_ignores_effort_inside_value_and_variadic_flags_and_respects_override() {
        let inv = inspect_claude_invocation(&args(&[
            "--output-format=json",
            "--system-prompt",
            "--effort=max",
            "--add-dir",
            "dir1",
            "dir2",
        ]));
        assert_eq!(inv.output_format(), Some("json"));
        assert_eq!(inv.effort(), None);

        let inv_after_variadic = inspect_claude_invocation(&args(&[
            "--add-dir",
            "dir1",
            "dir2",
            "--effort",
            "high",
            "--output-format",
            "json",
            "--output-format",
            "stream-json",
        ]));
        assert_eq!(inv_after_variadic.effort(), Some("high"));
        assert_eq!(inv_after_variadic.output_format(), Some("stream-json"));

        let inv_double_dash_after_flag = inspect_claude_invocation(&args(&[
            "--output-format",
            "json",
            "--effort",
            "--",
            "--effort",
            "max",
        ]));
        assert_eq!(inv_double_dash_after_flag.output_format(), Some("json"));
        assert_eq!(inv_double_dash_after_flag.effort(), None);
    }

    #[test]
    fn offline_subcommand_attached_short_values_stay_pass_through() {
        for argv in [
            vec![
                "mcp".to_string(),
                "add".to_string(),
                "-sproject".to_string(),
                "demo".to_string(),
                "npx".to_string(),
                "pkg".to_string(),
            ],
            vec![
                "mcp".to_string(),
                "add".to_string(),
                "-thttp".to_string(),
                "demo".to_string(),
                "https://example.com".to_string(),
            ],
        ] {
            let insp = inspect_claude_invocation(&argv);
            assert!(
                !insp.has_print_flag,
                "attached subcommand short value must not trigger has_print_flag for {argv:?}"
            );
            assert_eq!(
                insp.mode(),
                "pass_through",
                "offline mcp command must remain pass_through for {argv:?}"
            );
        }
        // Combined print + value-taking short option whose attached value contains `=`
        // (e.g. `-pnjob=nightly --resume sess-42`) must still detect `-p` and suppress Herdr.
        let combined_eq = inspect_claude_invocation(&[
            "-pnjob=nightly".to_string(),
            "--resume".to_string(),
            "sess-42".to_string(),
        ]);
        assert!(combined_eq.has_print_flag);
        assert!(!combined_eq.allows_herdr_resume_reporting());
        // Malformed `-p=foo` is not a valid combined boolean cluster.
        assert!(!inspect_claude_invocation(&["-p=foo".to_string()]).has_print_flag);
        // Clusters ending in a value-taking short option (`-cn`, `-pn`, `-cr`) consume their
        // separated operand so a literal name like `--resume=fake` is never mistaken for `--resume`.
        let cn_fake = inspect_claude_invocation(&["-cn".to_string(), "--resume=fake".to_string()]);
        assert_eq!(cn_fake.resume_id.as_deref(), None);
        assert!(cn_fake.allows_herdr_resume_reporting());
        let pn_fake = inspect_claude_invocation(&["-pn".to_string(), "--resume=fake".to_string()]);
        assert!(pn_fake.has_print_flag);
        assert_eq!(pn_fake.resume_id.as_deref(), None);
        assert!(!pn_fake.allows_herdr_resume_reporting());
        let cr_resume = inspect_claude_invocation(&["-cr".to_string(), "sess-77".to_string()]);
        assert_eq!(cr_resume.resume_id.as_deref(), Some("sess-77"));
        assert!(cr_resume.allows_herdr_resume_reporting());
        // Optional-value cluster tails (`-cd`, `-cr`, `-cw`) must NOT swallow a following `-p`/`--print`.
        let cd_print = inspect_claude_invocation(&[
            "-cd".to_string(),
            "--print".to_string(),
            "hello".to_string(),
        ]);
        assert!(cd_print.has_print_flag);
        assert!(!cd_print.allows_herdr_resume_reporting());
        let cr_print =
            inspect_claude_invocation(&["-cr".to_string(), "-p".to_string(), "hello".to_string()]);
        assert!(cr_print.has_print_flag);
        assert_eq!(cr_print.resume_id.as_deref(), None);
        assert!(!cr_print.allows_herdr_resume_reporting());
        let cw_print = inspect_claude_invocation(&[
            "-cw".to_string(),
            "--print".to_string(),
            "hello".to_string(),
        ]);
        assert!(cw_print.has_print_flag);
        assert!(!cw_print.allows_herdr_resume_reporting());
    }

    #[test]
    fn post_subcommand_session_flags_route_to_leased_matching_policy() {
        let args = |parts: &[&str]| parts.iter().map(|s| s.to_string()).collect::<Vec<_>>();

        // Post-subcommand session flags override offline passthrough subcommands (P1-6)
        let update_model = inspect_claude_invocation(&args(&["update", "--model", "sonnet"]));
        assert_eq!(update_model.mode(), "leased");

        let mcp_print = inspect_claude_invocation(&args(&["mcp", "-p", "explain mcp"]));
        assert_eq!(mcp_print.mode(), "leased");
        assert!(mcp_print.has_print_flag());

        let update_bare = inspect_claude_invocation(&args(&["update", "--bare"]));
        assert_eq!(update_bare.mode(), "leased");
        assert!(update_bare.has_bare_flag());

        // Pure passthrough subcommands without session-only flags stay pass_through
        assert_eq!(
            inspect_claude_invocation(&args(&["update"])).mode(),
            "pass_through"
        );
        assert_eq!(
            inspect_claude_invocation(&args(&["mcp", "list"])).mode(),
            "pass_through"
        );
    }

    #[test]
    fn inspect_captures_short_and_long_resume_flags_for_herdr() {
        assert_eq!(
            inspect_claude_invocation(&args(&["-r", "sess-short-1"]))
                .resume_id
                .as_deref(),
            Some("sess-short-1")
        );
        assert_eq!(
            inspect_claude_invocation(&args(&["-r=sess-eq-2"]))
                .resume_id
                .as_deref(),
            Some("sess-eq-2")
        );
        assert_eq!(
            inspect_claude_invocation(&args(&["--resume", "sess-long-3"]))
                .resume_id
                .as_deref(),
            Some("sess-long-3")
        );
        assert_eq!(
            inspect_claude_invocation(&args(&["--resume=sess-long-eq-4"]))
                .resume_id
                .as_deref(),
            Some("sess-long-eq-4")
        );
        assert_eq!(
            inspect_claude_invocation(&args(&["-r", "--model", "opus"])).resume_id,
            None
        );
        assert_eq!(
            inspect_claude_invocation(&args(&["--", "-r", "ignored"])).resume_id,
            None
        );
    }
}

#[cfg(test)]
mod herdr_ephemeral_tests {
    use super::*;

    fn sv(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn excludes_print_no_session_persistence_and_bare_from_herdr_reporting() {
        for args in [
            sv(&["-p", "hi"]),
            sv(&["--print", "hi"]),
            sv(&["--no-session-persistence"]),
            sv(&["--no-session-persistence=true"]),
            sv(&["--no-session-persistence=FALSE"]),
            sv(&["--bare"]),
            sv(&["-p", "--no-session-persistence", "--resume", "c-42"]),
            sv(&["--print=true", "--resume", "c-42"]),
            sv(&["--bare=true"]),
            sv(&["-pc"]),
            sv(&["-cp"]),
            sv(&["--input-format", "stream-json"]),
            sv(&["--input-format=stream-json"]),
            sv(&["--output-format", "json"]),
            sv(&["--output-format=stream-json"]),
        ] {
            let inv = inspect_claude_invocation(&args);
            assert!(!inv.allows_herdr_resume_reporting(), "{args:?}");
        }
        for args in [
            sv(&[]),
            sv(&["--resume", "c-42"]),
            sv(&["--no-session-persistence=false"]),
            sv(&["--", "-p", "--no-session-persistence"]),
        ] {
            let inv = inspect_claude_invocation(&args);
            assert!(inv.allows_herdr_resume_reporting(), "{args:?}");
        }
    }
}

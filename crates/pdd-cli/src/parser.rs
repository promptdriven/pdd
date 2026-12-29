// Prompt: prompts/cli/argument-parser.prompt.md

//! CLI argument parser matching `prompts/cli/argument-parser.prompt.md`.

use crate::catalog::{
    public_command_routes, OperandType, OptionKind, OptionSpec, RouteSpec, REMOVED_COMMANDS,
};
use pdd_core::project_entry::ProjectEntryResolution;
use regex::Regex;
use std::collections::{BTreeMap, HashSet};
use std::sync::OnceLock;

const HELP_WORDS: &[&str] = &["--help", "-h", "-help"];
const DIRECT_TRAILING_OPTIONS: &[&str] = &[
    "--tab",
    "--new",
    "--fresh",
    "--command-manifest",
    "--allow-live-writes",
    "--unsafe-no-sandbox",
    "--dangerously-skip-permissions",
    "--real",
    "--sandbox",
    "--agent-sandbox",
    "--page",
    "--cli",
    "--shell",
    "--no-jit",
    "--interpreter-only",
    "--dev",
    "--serve",
    "--host-mode",
    "--surfaces",
    "--allow-origins",
    "--trust-proxy",
    "--serve-token",
    "--serve-header",
    "--auto-rollover",
    "--max-calls",
    "--maintenance-timeout",
    "--fail-fast",
    "--no-open",
    "--no-repo-metadata",
    "--direct",
    "--stop",
    "--no-wait",
];
const DIRECT_SESSION_CONTROL_OPTIONS: &[&str] = &["--stop", "--save-last", "--product"];
/// Removed direct-run options that were read after a prompt file, each with one value. After the
/// file they say no instead of reaching the program as arguments.
const RETIRED_DIRECT_TRAILING_OPTIONS: &[&str] = &["--agent", "--app-map"];
/// Removed boolean direct-run flags that say no after a prompt file instead of passing through.
const RETIRED_DIRECT_TRAILING_FLAGS: &[&str] = &["--live-local"];
pub const REMOVED_LIVE_LOCAL_MESSAGE: &str = "--live-local was removed. Real local execution is now the default when pdd.json declares local needs; pass --mock for simulated-only runs.";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandInputError {
    pub message: String,
    pub exit_code: i32,
}

impl CommandInputError {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            exit_code: 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptionValue {
    Flag,
    Text(String),
    List(Vec<String>),
}

impl OptionValue {
    pub fn as_str(&self) -> Option<&str> {
        match self {
            OptionValue::Flag => None,
            OptionValue::Text(s) => Some(s.as_str()),
            OptionValue::List(items) => items.first().map(String::as_str),
        }
    }

    pub fn as_list(&self) -> Option<&[String]> {
        match self {
            OptionValue::List(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn is_flag(&self) -> bool {
        matches!(self, OptionValue::Flag)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedPlan {
    pub command_id: String,
    pub local: String,
    pub operands: Vec<String>,
    pub options: BTreeMap<String, OptionValue>,
    pub help_prefix: Vec<String>,
    pub topic: Option<String>,
    pub show_all: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedDirectTarget {
    pub kind: String,
    pub operand: String,
}

fn fail() -> CommandInputError {
    CommandInputError::new(
        "Unsupported command or options in pdd. Run pdd --help for local authoring tools.",
    )
}

fn sanitize_token(word: &str) -> String {
    word.chars()
        .map(|c| {
            let code = c as u32;
            if code <= 0x1f || (0x7f..=0x9f).contains(&code) {
                ' '
            } else {
                c
            }
        })
        .take(64)
        .collect()
}

fn split_option_token(word: &str) -> (&str, Option<&str>) {
    if word.starts_with("--") && word.len() > 2 {
        if let Some((name, value)) = word.split_once('=') {
            return (name, Some(value));
        }
    }
    (word, None)
}

fn route_cmd_name(route: &RouteSpec) -> String {
    if route.prefix.is_empty() {
        "pdd".to_string()
    } else {
        format!("pdd {}", route.prefix.join(" "))
    }
}

fn route_help_cmd(route: &RouteSpec) -> String {
    if route.prefix.is_empty() {
        "pdd . --help".to_string()
    } else if route.prefix[0].starts_with('-') {
        "pdd --help".to_string()
    } else {
        format!("pdd {} --help", route.prefix.join(" "))
    }
}

fn fail_unknown_option(route: &RouteSpec, word: &str) -> CommandInputError {
    let (opt_name, _) = split_option_token(word);
    if route.prefix == ["test"] && opt_name == "--bind-criteria" {
        return CommandInputError::new(
            "--bind-criteria was removed. Use named Story criteria instead.".to_string(),
        );
    }
    if opt_name == "--live-local"
        && (route.prefix == ["test"]
            || route.prefix == ["prove"]
            || route.prefix == ["prove", "contrast"]
            || route.prefix.is_empty())
    {
        return CommandInputError::new(REMOVED_LIVE_LOCAL_MESSAGE.to_string());
    }
    let clean = sanitize_token(opt_name);
    if route.prefix.is_empty() {
        return CommandInputError::new(format!(
            "Unsupported command or options in pdd: unknown option \"{clean}\". Run pdd --help."
        ));
    }
    let cmd = route_cmd_name(route);
    let help = route_help_cmd(route);
    CommandInputError::new(format!(
        "Unsupported command or options in pdd: unknown option \"{clean}\" for {cmd}. Run {help}."
    ))
}

fn fail_duplicate_option(route: &RouteSpec, opt_name: &str) -> CommandInputError {
    let cmd = route_cmd_name(route);
    let help = route_help_cmd(route);
    CommandInputError::new(format!(
        "Option {opt_name} was passed more than once for {cmd}. Run {help}."
    ))
}

fn fail_flag_unexpected_value(route: &RouteSpec, opt_name: &str) -> CommandInputError {
    let help = route_help_cmd(route);
    CommandInputError::new(format!(
        "Option {opt_name} does not take a value. Run {help}."
    ))
}

fn fail_option_value(
    route: &RouteSpec,
    option: &OptionSpec,
    raw_val: Option<&str>,
) -> CommandInputError {
    let name = option.name;
    let help = route_help_cmd(route);
    let expected = match option.kind {
        OptionKind::Value(choices) => format!("Expected: {}", choices.join(", ")),
        OptionKind::Integer { min, max } | OptionKind::OptionalInteger { min, max } => {
            if max == i64::MAX {
                if min == 0 {
                    "Expected a nonnegative integer".to_string()
                } else {
                    format!("Expected an integer >= {min}")
                }
            } else {
                format!("Expected integer {min}..{max}")
            }
        }
        OptionKind::Uuid => "Expected a UUID".to_string(),
        OptionKind::UuidOrBatch => "Expected a UUID or batch ID (YYYYMMDD-HHMMSS-xxxx)".to_string(),
        OptionKind::Text | OptionKind::RepeatText | OptionKind::OptionalText => {
            if name == "--surfaces" {
                "Expected a non-empty comma-separated list of surface names with no empty items"
                    .to_string()
            } else {
                String::new()
            }
        }
        OptionKind::Flag => return fail_flag_unexpected_value(route, name),
    };
    let msg = match raw_val {
        None => {
            if expected.is_empty() {
                format!("Missing value for {name}. Run {help}.")
            } else {
                format!("Missing value for {name}. {expected}. Run {help}.")
            }
        }
        Some(v) if v.trim().is_empty() && expected.is_empty() => {
            format!("Invalid empty value for {name}. Run {help}.")
        }
        Some(v) => {
            let clean = sanitize_token(v);
            if expected.is_empty() {
                format!("Invalid value \"{clean}\" for {name}. Run {help}.")
            } else {
                format!("Invalid value \"{clean}\" for {name}. {expected}. Run {help}.")
            }
        }
    };
    CommandInputError::new(msg)
}

fn subcommands_for(parent: &str) -> Vec<&'static str> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for route in public_command_routes() {
        if route.prefix.len() >= 2
            && route.prefix[0] == parent
            && !route.prefix[1].starts_with('-')
            && seen.insert(route.prefix[1])
        {
            out.push(route.prefix[1]);
        }
    }
    out
}

fn fail_unknown_subcommand(parent: &str, bad: &str) -> CommandInputError {
    let subs = subcommands_for(parent);
    let clean = sanitize_token(bad);
    let list_part = if subs.is_empty() {
        String::new()
    } else {
        format!(" Valid subcommands: {}.", subs.join(", "))
    };
    let kind = if bad.starts_with('-') {
        "Unknown option"
    } else {
        "Unknown subcommand"
    };
    CommandInputError::new(format!(
        "{kind} \"{clean}\" for pdd {parent}.{list_part} Run pdd {parent} --help."
    ))
}

fn fail_missing_operands(route: &RouteSpec, provided: usize) -> CommandInputError {
    let cmd = route_cmd_name(route);
    let help = route_help_cmd(route);
    let required: Vec<&crate::catalog::OperandSpec> = route
        .operands
        .iter()
        .filter(|op| !op.optional)
        .skip(provided)
        .collect();
    if let [single] = required.as_slice() {
        if let OperandType::Choice(choices) = single.ty {
            return CommandInputError::new(format!(
                "{cmd}: missing required argument <{}> ({}). Run {help}.",
                single.name,
                choices.join(", ")
            ));
        }
    }
    let placeholders: Vec<String> = required
        .iter()
        .map(|op| {
            let dots = if op.repeat { "..." } else { "" };
            format!("<{}{dots}>", op.name)
        })
        .collect();
    let arg_label = if placeholders.is_empty() {
        "argument".to_string()
    } else {
        placeholders.join(" ")
    };
    if let Some(first_form) = route.forms.first() {
        CommandInputError::new(format!(
            "{cmd}: missing required argument {arg_label}. Usage: {}. Run {help}.",
            first_form.form
        ))
    } else {
        CommandInputError::new(format!(
            "{cmd}: missing required argument {arg_label}. Run {help}."
        ))
    }
}

fn fail_extra_operand(route: &RouteSpec, extra: &str) -> CommandInputError {
    if route.operands.is_empty()
        && route.prefix.len() == 1
        && !subcommands_for(route.prefix[0]).is_empty()
    {
        return fail_unknown_subcommand(route.prefix[0], extra);
    }
    let cmd = route_cmd_name(route);
    let help = route_help_cmd(route);
    let clean = sanitize_token(extra);
    if route.operands.is_empty() {
        CommandInputError::new(format!(
            "Unexpected argument \"{clean}\" for {cmd}. Run {help}."
        ))
    } else {
        CommandInputError::new(format!(
            "Too many arguments for {cmd}: unexpected \"{clean}\". Run {help}."
        ))
    }
}

fn fail_invalid_operand(
    route: &RouteSpec,
    spec: &crate::catalog::OperandSpec,
    word: &str,
) -> CommandInputError {
    let cmd = route_cmd_name(route);
    let help = route_help_cmd(route);
    let clean = sanitize_token(word);
    match spec.ty {
        OperandType::Choice(choices) => CommandInputError::new(format!(
            "Invalid value \"{clean}\" for <{}> in {cmd}. Expected: {}. Run {help}.",
            spec.name,
            choices.join(", ")
        )),
        OperandType::Issue => CommandInputError::new(format!(
            "Invalid issue \"{clean}\" for {cmd}. Expected an issue number, owner/repo#N, or GitHub issue URL. Run {help}."
        )),
        _ => CommandInputError::new(format!(
            "Invalid argument \"{clean}\" for {cmd}. Run {help}."
        )),
    }
}

fn explicit_routes_sorted() -> Vec<&'static RouteSpec> {
    let mut list: Vec<&'static RouteSpec> = public_command_routes()
        .iter()
        .filter(|r| !r.prefix.is_empty())
        .collect();
    list.sort_by_key(|a| std::cmp::Reverse(a.prefix.len()));
    list
}

fn direct_route() -> Option<&'static RouteSpec> {
    public_command_routes().iter().find(|r| r.id == "try")
}

fn matches_prefix(route: &RouteSpec, words: &[String]) -> bool {
    words.len() >= route.prefix.len()
        && route
            .prefix
            .iter()
            .enumerate()
            .all(|(i, tok)| words[i] == *tok)
}

fn find_route(words: &[String]) -> Option<&'static RouteSpec> {
    explicit_routes_sorted()
        .into_iter()
        .find(|r| matches_prefix(r, words))
}

fn help_plan(prefix: &[String], topic: Option<String>) -> ParsedPlan {
    help_plan_ext(prefix, topic, false)
}

fn help_plan_ext(prefix: &[String], topic: Option<String>, show_all: bool) -> ParsedPlan {
    ParsedPlan {
        command_id: "help".to_string(),
        local: "help".to_string(),
        operands: Vec::new(),
        options: BTreeMap::new(),
        help_prefix: prefix.to_vec(),
        topic,
        show_all,
    }
}

fn help_topics() -> &'static [&'static str] {
    public_command_routes()
        .iter()
        .find(|r| r.id == "help")
        .map(|r| r.topics)
        .unwrap_or(&[])
}

fn refuse_removed(input: &[String]) -> Result<(), CommandInputError> {
    let at = if input.first().map(String::as_str) == Some("help") {
        1
    } else {
        0
    };
    let Some(head) = input.get(at) else {
        return Ok(());
    };
    let rest = &input[at + 1..];
    let rest_before_dd = match rest.iter().position(|w| w == "--") {
        Some(pos) => &rest[..pos],
        None => rest,
    };
    for retired in REMOVED_COMMANDS {
        let is_flag_form =
            retired.words.len() >= 2 && retired.words[1..].iter().all(|w| w.starts_with('-'));
        let matched = if is_flag_form {
            head == retired.words[0]
                && retired.words[1..]
                    .iter()
                    .all(|flag| rest_before_dd.iter().any(|w| w == flag))
        } else {
            input.len() >= at + retired.words.len()
                && retired
                    .words
                    .iter()
                    .enumerate()
                    .all(|(i, w)| input[at + i] == *w)
        };
        if matched {
            return Err(CommandInputError::new(retired.message));
        }
    }
    Ok(())
}

fn expand_quiet(argv: &[String], at: usize) -> Vec<String> {
    for route in explicit_routes_sorted() {
        if !route.quiet.is_empty()
            && argv.len() >= at + route.quiet.len()
            && route
                .quiet
                .iter()
                .enumerate()
                .all(|(i, w)| argv[at + i] == *w)
        {
            let mut out = Vec::with_capacity(argv.len() + route.prefix.len());
            out.extend_from_slice(&argv[..at]);
            out.extend(route.prefix.iter().map(|s| (*s).to_string()));
            out.extend_from_slice(&argv[at + route.quiet.len()..]);
            return out;
        }
    }
    argv.to_vec()
}

fn help_for(words: &[String], show_all: bool) -> Result<ParsedPlan, CommandInputError> {
    if words.is_empty() {
        return Ok(help_plan_ext(&[], None, show_all));
    }
    if words.len() == 1 && words[0] == "." {
        return Ok(help_plan_ext(&[".".to_string()], None, show_all));
    }
    if let Some(route) = find_route(words) {
        if route.prefix.len() == words.len() {
            return Ok(help_plan_ext(words, None, show_all));
        }
    }
    if words.len() == 1
        && explicit_routes_sorted()
            .iter()
            .any(|r| r.prefix.first().copied() == Some(words[0].as_str()))
    {
        return Ok(help_plan_ext(words, None, show_all));
    }
    Err(CommandInputError::new(format!(
        "Unknown help command \"{}\". Run pdd --help to see the commands.",
        sanitize_token(&words.join(" "))
    )))
}

fn is_valid_integer_in_range(val: &str, min: i64, max: i64) -> bool {
    !val.is_empty()
        && val.bytes().all(|byte| byte.is_ascii_digit())
        && (val == "0" || !val.starts_with('0'))
        && val.parse::<i64>().is_ok_and(|n| (min..=max).contains(&n))
}

fn is_valid_surface_id(val: &str) -> bool {
    !val.is_empty()
        && val.len() <= 128
        && val.as_bytes()[0].is_ascii_alphanumeric()
        && val
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn is_valid_surfaces_csv(val: &str) -> bool {
    !val.trim().is_empty() && val.split(',').all(|part| is_valid_surface_id(part.trim()))
}

fn valid_option_value(spec: &OptionSpec, value: Option<&str>) -> bool {
    static UUID_RE: OnceLock<Regex> = OnceLock::new();
    static BATCH_RE: OnceLock<Regex> = OnceLock::new();

    let Some(val) = value else {
        return false;
    };
    match spec.kind {
        OptionKind::Integer { min, max } => is_valid_integer_in_range(val, min, max),
        OptionKind::Uuid => UUID_RE
            .get_or_init(|| {
                Regex::new(r"(?i)^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$")
                    .expect("re")
            })
            .is_match(val),
        OptionKind::UuidOrBatch => {
            let uuid_ok = UUID_RE
                .get_or_init(|| {
                    Regex::new(
                        r"(?i)^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$",
                    )
                    .expect("re")
                })
                .is_match(val);
            let batch_ok = BATCH_RE
                .get_or_init(|| Regex::new(r"^\d{8}-\d{6}-[a-z0-9]{4}$").expect("re"))
                .is_match(val);
            uuid_ok || batch_ok
        }
        OptionKind::Text | OptionKind::RepeatText => {
            if spec.name == "--surfaces" {
                is_valid_surfaces_csv(val)
            } else {
                !val.trim().is_empty()
            }
        }
        OptionKind::Value(choices) => choices.contains(&val),
        _ => false,
    }
}

fn consume_option(
    route: &RouteSpec,
    options: &mut BTreeMap<String, OptionValue>,
    words: &[String],
    index: usize,
    speculative: bool,
) -> Result<Option<usize>, CommandInputError> {
    let word = &words[index];
    let (opt_name, inline_val) = split_option_token(word);
    let Some(option) = route.options.iter().find(|o| o.name == opt_name) else {
        return if speculative {
            Ok(None)
        } else {
            Err(fail_unknown_option(route, word))
        };
    };
    let is_repeat = matches!(option.kind, OptionKind::RepeatText);
    if options.contains_key(opt_name) && !is_repeat {
        return if speculative {
            Ok(None)
        } else {
            Err(fail_duplicate_option(route, opt_name))
        };
    }
    match option.kind {
        OptionKind::Flag => {
            if inline_val.is_some() {
                return if speculative {
                    Ok(None)
                } else {
                    Err(fail_flag_unexpected_value(route, opt_name))
                };
            }
            options.insert(opt_name.to_string(), OptionValue::Flag);
            Ok(Some(index))
        }
        OptionKind::OptionalInteger { min, max } => {
            if let Some(val) = inline_val {
                if !is_valid_integer_in_range(val, min, max) {
                    return if speculative {
                        Ok(None)
                    } else {
                        Err(fail_option_value(route, option, Some(val)))
                    };
                }
                options.insert(opt_name.to_string(), OptionValue::Text(val.to_string()));
                return Ok(Some(index));
            }
            let next = words.get(index + 1).map(String::as_str);
            if let Some(n_str) =
                next.filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            {
                if !is_valid_integer_in_range(n_str, min, max) {
                    return if speculative {
                        Ok(None)
                    } else {
                        Err(fail_option_value(route, option, Some(n_str)))
                    };
                }
                options.insert(opt_name.to_string(), OptionValue::Text(n_str.to_string()));
                Ok(Some(index + 1))
            } else {
                options.insert(opt_name.to_string(), OptionValue::Flag);
                Ok(Some(index))
            }
        }
        OptionKind::OptionalText => {
            if let Some(val) = inline_val {
                if val.trim().is_empty() {
                    return if speculative {
                        Ok(None)
                    } else {
                        Err(fail_option_value(route, option, Some(val)))
                    };
                }
                options.insert(opt_name.to_string(), OptionValue::Text(val.to_string()));
                return Ok(Some(index));
            }
            if let Some(next) = words.get(index + 1).filter(|s| !s.starts_with('-')) {
                if next.trim().is_empty() {
                    return if speculative {
                        Ok(None)
                    } else {
                        Err(fail_option_value(route, option, Some(next)))
                    };
                }
                options.insert(opt_name.to_string(), OptionValue::Text(next.clone()));
                Ok(Some(index + 1))
            } else {
                options.insert(opt_name.to_string(), OptionValue::Flag);
                Ok(Some(index))
            }
        }
        OptionKind::RepeatText => {
            let (next_val, next_index) = match inline_val {
                Some(v) => (Some(v), index),
                None => (words.get(index + 1).map(String::as_str), index + 1),
            };
            if !valid_option_value(option, next_val) {
                return if speculative {
                    Ok(None)
                } else {
                    Err(fail_option_value(route, option, next_val))
                };
            }
            let val = next_val.unwrap_or("").to_string();
            match options.get_mut(opt_name) {
                Some(OptionValue::List(items)) => items.push(val),
                _ => {
                    options.insert(opt_name.to_string(), OptionValue::List(vec![val]));
                }
            }
            Ok(Some(next_index))
        }
        _ => {
            let (next_val, next_index) = match inline_val {
                Some(v) => (Some(v), index),
                None => {
                    let candidate = words.get(index + 1).map(String::as_str);
                    if (opt_name == "--host-mode" || opt_name == "--surfaces")
                        && candidate.is_some_and(|s| s.starts_with('-'))
                    {
                        // Missing value followed by another option: never echo the following
                        // option (which could carry a secret such as --serve-token=...) to stderr.
                        return if speculative {
                            Ok(None)
                        } else {
                            Err(fail_option_value(route, option, None))
                        };
                    }
                    (candidate, index + 1)
                }
            };
            if !valid_option_value(option, next_val) {
                return if speculative {
                    Ok(None)
                } else {
                    Err(fail_option_value(route, option, next_val))
                };
            }
            options.insert(
                opt_name.to_string(),
                OptionValue::Text(next_val.unwrap_or("").to_string()),
            );
            Ok(Some(next_index))
        }
    }
}

fn is_direct_prompt_target(word: &str) -> bool {
    if word.is_empty() || word.starts_with('-') {
        return false;
    }
    let base = word.rsplit(['/', '\\']).next().unwrap_or(word);
    base.strip_suffix(".prompt.md")
        .is_some_and(|stem| !stem.trim().is_empty())
}

fn is_retired_app_map_target(word: &str) -> bool {
    if word.is_empty() || word.starts_with('-') {
        return false;
    }
    word.rsplit(['/', '\\']).next().unwrap_or(word) == "app-map.json"
}

fn fail_removed_app_map() -> CommandInputError {
    CommandInputError::new(
        "app-map.json was removed. Run a .prompt.md file, Story, or `.` instead.",
    )
}

/// Returns the refused optional-integer error and step increment when the optional-integer option
/// at `index` (such as `--serve`) receives an invalid inline value or digits outside its range
/// (such as `--serve 070` or `--serve=070`).
fn refused_optional_integer(
    route: &RouteSpec,
    words: &[String],
    index: usize,
) -> Option<(CommandInputError, usize)> {
    let (opt_name, inline_val) = split_option_token(&words[index]);
    let option = route.options.iter().find(|o| o.name == opt_name)?;
    let OptionKind::OptionalInteger { min, max } = option.kind else {
        return None;
    };
    if let Some(val) = inline_val {
        return (!is_valid_integer_in_range(val, min, max))
            .then(|| (fail_option_value(route, option, Some(val)), 1));
    }
    words
        .get(index + 1)
        .filter(|s| {
            !s.is_empty()
                && (s.bytes().all(|b| b.is_ascii_digit())
                    || (s.starts_with('-')
                        && s.len() > 1
                        && s[1..].bytes().all(|b| b.is_ascii_digit())))
        })
        .and_then(|digits| {
            (!is_valid_integer_in_range(digits, min, max))
                .then(|| (fail_option_value(route, option, Some(digits)), 2))
        })
}

/// Returns the refused error and step increment when `--host-mode` or `--surfaces` after a prompt
/// file is duplicated, missing a value (including when followed by another `-` flag), or given an
/// invalid value, so bad managed-serve flags are rejected locally instead of leaking as program
/// operands or echoing following flag tokens (such as `--serve-token=...`) to stderr.
fn refused_managed_serve_option(
    route: &RouteSpec,
    words: &[String],
    index: usize,
    prefix_options: &BTreeMap<String, OptionValue>,
    trailing: &BTreeMap<String, OptionValue>,
) -> Option<(CommandInputError, usize)> {
    let (opt_name, inline_val) = split_option_token(&words[index]);
    if opt_name != "--host-mode" && opt_name != "--surfaces" {
        return None;
    }
    let option = route.options.iter().find(|o| o.name == opt_name)?;
    if prefix_options.contains_key(opt_name) || trailing.contains_key(opt_name) {
        let step = if inline_val.is_some()
            || words
                .get(index + 1)
                .is_none_or(|next| next.starts_with('-'))
        {
            1
        } else {
            2
        };
        return Some((fail_duplicate_option(route, opt_name), step));
    }
    if let Some(val) = inline_val {
        return (!valid_option_value(option, Some(val)))
            .then(|| (fail_option_value(route, option, Some(val)), 1));
    }
    match words.get(index + 1).map(String::as_str) {
        None => Some((fail_option_value(route, option, None), 1)),
        Some(next) if next.starts_with('-') => Some((fail_option_value(route, option, None), 1)),
        Some(next) if !valid_option_value(option, Some(next)) => {
            Some((fail_option_value(route, option, Some(next)), 2))
        }
        _ => None,
    }
}

fn tail_activates_call_mode(direct: &RouteSpec, tail: &[String]) -> bool {
    let mut i = 0usize;
    while i < tail.len() {
        let word = &tail[i];
        if !word.starts_with('-') {
            return false;
        }
        let (opt_name, inline_val) = split_option_token(word);
        if opt_name == "--call" {
            return true;
        }
        let Some(opt) = direct.options.iter().find(|o| o.name == opt_name) else {
            return false;
        };
        if inline_val.is_some() {
            i += 1;
            continue;
        }
        i += match opt.kind {
            OptionKind::Flag => 1,
            OptionKind::OptionalInteger { .. } => {
                if tail
                    .get(i + 1)
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                {
                    2
                } else {
                    1
                }
            }
            OptionKind::OptionalText => {
                if tail.get(i + 1).is_some_and(|s| !s.starts_with('-')) {
                    2
                } else {
                    1
                }
            }
            _ => 2,
        };
    }
    false
}

fn direct_help_tail_show_all(tail: &[String]) -> Option<bool> {
    match tail {
        [a] if HELP_WORDS.contains(&a.as_str()) => Some(false),
        [a, b] if HELP_WORDS.contains(&a.as_str()) && b == "--all" => Some(true),
        [a, b] if a == "--all" && HELP_WORDS.contains(&b.as_str()) => Some(true),
        _ => None,
    }
}

fn direct_help_prefix(direct: &RouteSpec) -> Vec<String> {
    if direct.prefix.is_empty() {
        vec![".".to_string()]
    } else {
        direct.prefix.iter().map(|s| (*s).to_string()).collect()
    }
}

fn parse_direct_file(
    direct: &RouteSpec,
    file: &str,
    tail: &[String],
    prefix_options: BTreeMap<String, OptionValue>,
) -> Result<ParsedPlan, CommandInputError> {
    if tail.is_empty() {
        return Ok(ParsedPlan {
            command_id: direct.id.to_string(),
            local: direct.local.to_string(),
            operands: vec![file.to_string()],
            options: prefix_options,
            help_prefix: Vec::new(),
            topic: None,
            show_all: false,
        });
    }
    if tail[0] == "--" {
        let mut operands = vec![file.to_string()];
        operands.extend_from_slice(&tail[1..]);
        return Ok(ParsedPlan {
            command_id: direct.id.to_string(),
            local: direct.local.to_string(),
            operands,
            options: prefix_options,
            help_prefix: Vec::new(),
            topic: None,
            show_all: false,
        });
    }
    if let Some(show_all) = direct_help_tail_show_all(tail) {
        return Ok(help_plan_ext(&direct_help_prefix(direct), None, show_all));
    }
    let call_mode = prefix_options.contains_key("--call") || tail_activates_call_mode(direct, tail);
    if call_mode {
        let mut merged = prefix_options;
        let mut i = 0usize;
        while i < tail.len() {
            if let Some(show_all) = direct_help_tail_show_all(&tail[i..]) {
                return Ok(help_plan_ext(&direct_help_prefix(direct), None, show_all));
            }
            let word = &tail[i];
            if !word.starts_with('-') {
                return Err(CommandInputError::new(format!(
                    "Unexpected argument \"{}\" for {}. Run {}.",
                    sanitize_token(word),
                    route_cmd_name(direct),
                    route_help_cmd(direct)
                )));
            }
            if let Some((err, _)) = refused_optional_integer(direct, tail, i) {
                return Err(err);
            }
            i = consume_option(direct, &mut merged, tail, i, false)?.ok_or_else(fail)? + 1;
        }
        return Ok(ParsedPlan {
            command_id: direct.id.to_string(),
            local: direct.local.to_string(),
            operands: vec![file.to_string()],
            options: merged,
            help_prefix: Vec::new(),
            topic: None,
            show_all: false,
        });
    }
    let trailing_set: HashSet<&str> = DIRECT_TRAILING_OPTIONS.iter().copied().collect();
    let mut trailing = BTreeMap::new();
    let mut all_trailing = true;
    let mut help_show_all: Option<bool> = None;
    // A removed option or a refused `--serve` port only says no when every trailing word is a
    // pdd option; any program word keeps the whole tail as program arguments.
    let mut refused = None;
    let mut hard_managed_refusal = None;
    let mut saw_managed_option = false;
    let mut i = 0usize;
    while i < tail.len() {
        if let Some(show_all) = direct_help_tail_show_all(&tail[i..]) {
            help_show_all = Some(show_all);
            break;
        }
        let word = &tail[i];
        let (opt_name, inline_val) = split_option_token(word);
        let managed_active = saw_managed_option
            || prefix_options.contains_key("--host-mode")
            || prefix_options.contains_key("--surfaces");
        if RETIRED_DIRECT_TRAILING_OPTIONS.contains(&opt_name) {
            let err = fail_unknown_option(direct, opt_name);
            if managed_active {
                return Err(err);
            }
            refused.get_or_insert(err);
            i += if inline_val.is_some() { 1 } else { 2 };
            continue;
        }
        if RETIRED_DIRECT_TRAILING_FLAGS.contains(&opt_name) {
            let err = fail_unknown_option(direct, opt_name);
            if managed_active {
                return Err(err);
            }
            refused.get_or_insert(err);
            i += 1;
            continue;
        }
        if let Some((err, step)) =
            refused_managed_serve_option(direct, tail, i, &prefix_options, &trailing)
        {
            hard_managed_refusal.get_or_insert_with(|| err.clone());
            refused.get_or_insert(err);
            i += step;
            continue;
        }
        let is_repeat = direct
            .options
            .iter()
            .find(|o| o.name == opt_name)
            .is_some_and(|o| matches!(o.kind, OptionKind::RepeatText));
        if !word.starts_with('-')
            || !trailing_set.contains(opt_name)
            || (!is_repeat
                && (prefix_options.contains_key(opt_name) || trailing.contains_key(opt_name)))
        {
            if managed_active {
                if word.starts_with('-') {
                    if !is_repeat
                        && (prefix_options.contains_key(opt_name)
                            || trailing.contains_key(opt_name))
                    {
                        return Err(fail_duplicate_option(direct, opt_name));
                    }
                    return Err(fail_unknown_option(direct, opt_name));
                }
                return Err(CommandInputError::new(format!(
                    "Unexpected argument \"{word}\" with managed preview options. Run pdd . --help."
                )));
            }
            all_trailing = false;
            break;
        }
        if let Some((err, step)) = refused_optional_integer(direct, tail, i) {
            if managed_active {
                return Err(err);
            }
            refused.get_or_insert(err);
            i += step;
            continue;
        }
        match consume_option(direct, &mut trailing, tail, i, !managed_active) {
            Ok(Some(next_idx)) => {
                if matches!(opt_name, "--host-mode" | "--surfaces") {
                    saw_managed_option = true;
                }
                i = next_idx + 1;
            }
            Err(err) => return Err(err),
            Ok(None) => {
                if managed_active {
                    return Err(fail_unknown_option(direct, opt_name));
                }
                all_trailing = false;
                break;
            }
        }
    }
    if let Some(err) = hard_managed_refusal {
        return Err(err);
    }
    if all_trailing {
        if let Some(err) = refused {
            return Err(err);
        }
        if let Some(show_all) = help_show_all {
            return Ok(help_plan_ext(&direct_help_prefix(direct), None, show_all));
        }
        let mut merged = prefix_options;
        for (key, value) in trailing {
            match (merged.get_mut(&key), value) {
                (Some(OptionValue::List(existing)), OptionValue::List(extra)) => {
                    existing.extend(extra);
                }
                (_, val) => {
                    merged.insert(key, val);
                }
            }
        }
        return Ok(ParsedPlan {
            command_id: direct.id.to_string(),
            local: direct.local.to_string(),
            operands: vec![file.to_string()],
            options: merged,
            help_prefix: Vec::new(),
            topic: None,
            show_all: false,
        });
    }
    let mut operands = vec![file.to_string()];
    operands.extend_from_slice(tail);
    Ok(ParsedPlan {
        command_id: direct.id.to_string(),
        local: direct.local.to_string(),
        operands,
        options: prefix_options,
        help_prefix: Vec::new(),
        topic: None,
        show_all: false,
    })
}

fn parse_direct_tail(
    direct: &RouteSpec,
    words: &[String],
    initial_options: BTreeMap<String, OptionValue>,
    max_operands: usize,
) -> Result<ParsedPlan, CommandInputError> {
    let mut options = initial_options;
    let mut operands = Vec::new();
    let mut operands_before_sep = 0usize;
    let mut literal = false;
    let mut help_requested = false;
    let mut help_show_all = false;
    let mut index = 0usize;
    while index < words.len() {
        let word = &words[index];
        if !literal && HELP_WORDS.contains(&word.as_str()) {
            if index + 1 == words.len() {
                help_requested = true;
                index += 1;
                continue;
            }
            if index + 2 == words.len() && words[index + 1] == "--all" {
                help_requested = true;
                help_show_all = true;
                index += 2;
                continue;
            }
        }
        if !literal
            && word == "--all"
            && index + 2 == words.len()
            && HELP_WORDS.contains(&words[index + 1].as_str())
        {
            help_requested = true;
            help_show_all = true;
            index += 2;
            continue;
        }
        if word == "--" && max_operands > 0 && !literal {
            literal = true;
            index += 1;
            continue;
        }
        if !literal && word.starts_with('-') {
            index =
                consume_option(direct, &mut options, words, index, false)?.ok_or_else(fail)? + 1;
        } else {
            if !literal {
                operands_before_sep += 1;
            }
            operands.push(word.clone());
            index += 1;
        }
    }
    if operands_before_sep > max_operands {
        let extra = operands.get(max_operands).map(String::as_str).unwrap_or("");
        return Err(CommandInputError::new(format!(
            "Unexpected argument \"{}\" for {}. Run {}.",
            sanitize_token(extra),
            route_cmd_name(direct),
            route_help_cmd(direct)
        )));
    }
    if help_requested {
        let help_prefix = if direct.prefix.is_empty() {
            vec![".".to_string()]
        } else {
            direct.prefix.iter().map(|s| (*s).to_string()).collect()
        };
        return Ok(help_plan_ext(&help_prefix, None, help_show_all));
    }
    Ok(ParsedPlan {
        command_id: direct.id.to_string(),
        local: direct.local.to_string(),
        operands,
        options,
        help_prefix: Vec::new(),
        topic: None,
        show_all: false,
    })
}

fn apply_project_entry(
    mut plan: ParsedPlan,
    project_entry: Option<&ProjectEntryResolution>,
) -> Result<ParsedPlan, CommandInputError> {
    if plan.local != "runtime-try"
        || !plan.operands.is_empty()
        || plan.options.contains_key("--call")
        || DIRECT_SESSION_CONTROL_OPTIONS
            .iter()
            .any(|flag| plan.options.contains_key(*flag))
    {
        return Ok(plan);
    }
    if let Some(pe) = project_entry.filter(|p| p.present) {
        if !pe.valid {
            return Err(CommandInputError::new(
                pe.error
                    .clone()
                    .unwrap_or_else(|| "Invalid pdd.json \"entry\".".to_string()),
            ));
        }
        if let Some(entry) = pe.entry.as_ref() {
            plan.operands.push(entry.clone());
        }
    }
    Ok(plan)
}

fn parse_direct_leading_options<F>(
    direct: &RouteSpec,
    argv: &[String],
    resolve_target: &F,
) -> Result<ParsedPlan, CommandInputError>
where
    F: Fn(&str) -> Option<ResolvedDirectTarget>,
{
    let help_prefix = if direct.prefix.is_empty() {
        vec![".".to_string()]
    } else {
        direct.prefix.iter().map(|s| (*s).to_string()).collect()
    };
    if HELP_WORDS.contains(&argv[0].as_str()) {
        let show_all = argv.get(1).map(String::as_str) == Some("--all");
        return Ok(help_plan_ext(&help_prefix, None, show_all));
    }
    let (first_opt_name, _) = split_option_token(&argv[0]);
    if !direct.options.iter().any(|o| o.name == first_opt_name) {
        return Err(fail_unknown_option(direct, &argv[0]));
    }
    let mut prefix_options = BTreeMap::new();
    let mut index = 0usize;
    while index < argv.len() && argv[index].starts_with('-') {
        let word = &argv[index];
        if HELP_WORDS.contains(&word.as_str()) {
            let show_all = argv.get(index + 1).map(String::as_str) == Some("--all");
            return Ok(help_plan_ext(&help_prefix, None, show_all));
        }
        if word == "--" {
            break;
        }
        index =
            consume_option(direct, &mut prefix_options, argv, index, false)?.ok_or_else(fail)? + 1;
    }
    if index == argv.len() {
        return Ok(ParsedPlan {
            command_id: direct.id.to_string(),
            local: direct.local.to_string(),
            operands: Vec::new(),
            options: prefix_options,
            help_prefix: Vec::new(),
            topic: None,
            show_all: false,
        });
    }
    let next = &argv[index];
    if next != "--" && is_retired_app_map_target(next) {
        return Err(fail_removed_app_map());
    }
    let session_control = DIRECT_SESSION_CONTROL_OPTIONS
        .iter()
        .any(|flag| prefix_options.contains_key(*flag));
    if session_control {
        return parse_direct_tail(direct, &argv[index..], prefix_options, 1);
    }
    if next != "--" && is_direct_prompt_target(next) {
        return parse_direct_file(direct, next, &argv[index + 1..], prefix_options);
    }
    if next == "." {
        return parse_direct_tail(direct, &argv[index + 1..], prefix_options, 0);
    }
    if next != "--" {
        if let Some(resolved) = resolve_target(next) {
            if resolved.kind == "prompt" {
                return parse_direct_file(
                    direct,
                    &resolved.operand,
                    &argv[index + 1..],
                    prefix_options,
                );
            }
            if resolved.kind == "story" {
                let mut words = vec![resolved.operand];
                words.extend_from_slice(&argv[index + 1..]);
                return parse_direct_tail(direct, &words, prefix_options, 1);
            }
        }
    }
    parse_direct_tail(direct, &argv[index..], prefix_options, 1)
}

fn parse_route(
    route: &'static RouteSpec,
    words: &[String],
    allow_help: bool,
    show_all: bool,
) -> Result<ParsedPlan, CommandInputError> {
    static ISSUE_RE: OnceLock<Regex> = OnceLock::new();
    if route.passthrough {
        if route.local == "tool" {
            // Scan leading PDD wrapper flags in ANY order; commit them into `options`
            // ONLY when `--agent-sandbox` appears among the leading tokens (otherwise
            // forward every original token verbatim so stock `codex --sandbox ...` stays intact!).
            let mut saw_agent_sandbox = false;
            let mut tentative_options = BTreeMap::new();
            let mut tentative_missing_sandbox_val = false;
            let mut idx = 0usize;
            while idx < words.len() {
                match words[idx].as_str() {
                    "--agent-sandbox" => {
                        saw_agent_sandbox = true;
                        tentative_options.insert("--agent-sandbox".to_string(), OptionValue::Flag);
                        idx += 1;
                    }
                    "--unsafe-no-sandbox" => {
                        tentative_options
                            .insert("--unsafe-no-sandbox".to_string(), OptionValue::Flag);
                        idx += 1;
                    }
                    "--sandbox" => {
                        if let Some(val) = words.get(idx + 1) {
                            tentative_options
                                .insert("--sandbox".to_string(), OptionValue::Text(val.clone()));
                            idx += 2;
                        } else {
                            tentative_missing_sandbox_val = true;
                            idx += 1;
                            break;
                        }
                    }
                    w if w.starts_with("--sandbox=") => {
                        let val = &w["--sandbox=".len()..];
                        tentative_options
                            .insert("--sandbox".to_string(), OptionValue::Text(val.to_string()));
                        idx += 1;
                    }
                    "--account" => {
                        if let Some(val) = words.get(idx + 1) {
                            tentative_options
                                .insert("--account".to_string(), OptionValue::Text(val.clone()));
                            idx += 2;
                        } else {
                            break;
                        }
                    }
                    w if w.starts_with("--account=") => {
                        let val = &w["--account=".len()..];
                        tentative_options
                            .insert("--account".to_string(), OptionValue::Text(val.to_string()));
                        idx += 1;
                    }
                    "--pdd-help" => {
                        idx += 1;
                    }
                    _ => break,
                }
            }
            if saw_agent_sandbox {
                if tentative_missing_sandbox_val {
                    return Err(CommandInputError::new("--sandbox requires os or vm."));
                }
                return Ok(ParsedPlan {
                    command_id: route.id.to_string(),
                    local: route.local.to_string(),
                    operands: words[idx..].to_vec(),
                    options: tentative_options,
                    help_prefix: Vec::new(),
                    topic: None,
                    show_all: false,
                });
            }
            return Ok(ParsedPlan {
                command_id: route.id.to_string(),
                local: route.local.to_string(),
                operands: words.to_vec(),
                options: BTreeMap::new(),
                help_prefix: Vec::new(),
                topic: None,
                show_all: false,
            });
        }
        let forwarded = if words.first().map(String::as_str) == Some("--") {
            words[1..].to_vec()
        } else {
            words.to_vec()
        };
        return Ok(ParsedPlan {
            command_id: route.id.to_string(),
            local: route.local.to_string(),
            operands: forwarded,
            options: BTreeMap::new(),
            help_prefix: Vec::new(),
            topic: None,
            show_all: false,
        });
    }
    let mut options = BTreeMap::new();
    let mut operands = Vec::new();
    let mut literal = false;
    let mut help_requested = false;
    let last_is_text = route
        .operands
        .last()
        .is_some_and(|op| matches!(op.ty, OperandType::Text | OperandType::TextWithChoices(_)));
    let mut index = 0usize;
    while index < words.len() {
        let word = &words[index];
        if allow_help && !literal && index + 1 == words.len() && HELP_WORDS.contains(&word.as_str())
        {
            help_requested = true;
            index += 1;
            continue;
        }
        if word == "--" && last_is_text && !literal {
            literal = true;
            index += 1;
            continue;
        }
        if !literal && word.starts_with('-') {
            index = consume_option(route, &mut options, words, index, false)?.ok_or_else(fail)? + 1;
        } else {
            if !literal && route.id == "autopilot.preflight" {
                return Err(CommandInputError::new(
                    "Use -- before the worker command. Run pdd autopilot preflight --help.",
                ));
            }
            operands.push(word.clone());
            index += 1;
        }
    }
    let minimum = route.operands.iter().filter(|op| !op.optional).count();
    let repeats = route.operands.last().is_some_and(|op| op.repeat);
    if operands.len() < minimum {
        return Err(fail_missing_operands(route, operands.len()));
    }
    if !repeats && operands.len() > route.operands.len() {
        return Err(fail_extra_operand(route, &operands[route.operands.len()]));
    }
    let issue_re = ISSUE_RE.get_or_init(|| {
        Regex::new(r"^(?:[1-9][0-9]*|[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9_.-]+#[1-9][0-9]*|https://github\.com/[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9_.-]+/issues/[1-9][0-9]*/?)$").expect("re")
    });
    for (idx, word) in operands.iter().enumerate() {
        let spec = &route.operands[idx.min(route.operands.len() - 1)];
        let valid = match spec.ty {
            OperandType::Text | OperandType::TextWithChoices(_) => true,
            OperandType::Issue => issue_re.is_match(word),
            OperandType::Choice(choices) => choices.contains(&word.as_str()),
        };
        if !valid {
            return Err(fail_invalid_operand(route, spec, word));
        }
    }
    if help_requested {
        let prefix: Vec<String> = route.prefix.iter().map(|s| (*s).to_string()).collect();
        return Ok(help_plan_ext(&prefix, None, show_all));
    }
    let mut final_opts = BTreeMap::new();
    for flag in route.implies {
        final_opts.insert((*flag).to_string(), OptionValue::Flag);
    }
    final_opts.extend(options);
    Ok(ParsedPlan {
        command_id: route.id.to_string(),
        local: route.local.to_string(),
        operands,
        options: final_opts,
        help_prefix: Vec::new(),
        topic: None,
        show_all: false,
    })
}

pub fn parse_argv<F>(input: &[String], resolve_target: F) -> Result<ParsedPlan, CommandInputError>
where
    F: Fn(&str) -> Option<ResolvedDirectTarget>,
{
    parse_argv_with_entry(input, None, resolve_target)
}

pub fn parse_argv_with_entry<F>(
    input: &[String],
    project_entry: Option<&ProjectEntryResolution>,
    resolve_target: F,
) -> Result<ParsedPlan, CommandInputError>
where
    F: Fn(&str) -> Option<ResolvedDirectTarget>,
{
    refuse_removed(input)?;
    if input.iter().any(|w| w.contains('\0')) {
        return Err(fail());
    }
    let at = if input.first().map(String::as_str) == Some("help") {
        1
    } else {
        0
    };
    let argv = expand_quiet(input, at);
    if argv.is_empty() {
        if let Some(pe) = project_entry.filter(|p| p.present) {
            if !pe.valid {
                return Err(CommandInputError::new(
                    pe.error
                        .clone()
                        .unwrap_or_else(|| "Invalid pdd.json \"entry\".".to_string()),
                ));
            }
            if let (Some(direct), Some(entry)) = (direct_route(), pe.entry.as_ref()) {
                return Ok(ParsedPlan {
                    command_id: direct.id.to_string(),
                    local: direct.local.to_string(),
                    operands: vec![entry.clone()],
                    options: BTreeMap::new(),
                    help_prefix: Vec::new(),
                    topic: None,
                    show_all: false,
                });
            }
        }
        return Ok(help_plan(&[], None));
    }
    if argv.len() == 1 && HELP_WORDS.contains(&argv[0].as_str()) {
        return Ok(help_plan(&[], None));
    }
    if argv.len() == 2
        && ((HELP_WORDS.contains(&argv[0].as_str()) && argv[1] == "--all")
            || (argv[0] == "--all" && HELP_WORDS.contains(&argv[1].as_str())))
    {
        return Ok(help_plan_ext(&[], None, true));
    }
    if argv[0] == "help" {
        if let Some(topic) = argv.get(1) {
            if help_topics().contains(&topic.as_str()) {
                return if argv.len() == 2 {
                    Ok(help_plan(&[], Some(topic.clone())))
                } else {
                    Err(CommandInputError::new(format!(
                        "pdd help {topic} takes no extra arguments. Run pdd --help."
                    )))
                };
            }
        }
        let tail = &argv[1..];
        if tail.len() == 1 && HELP_WORDS.contains(&tail[0].as_str()) {
            return Ok(help_plan(&[], None));
        }
        if tail.len() == 1 && tail[0] == "all" {
            return Ok(help_plan_ext(&[], None, true));
        }
        if tail.len() > 1 && tail[0] == "all" {
            return Err(CommandInputError::new(
                "pdd help all takes no extra arguments. Run pdd --help.",
            ));
        }
        if tail.last().map(String::as_str) == Some("--all") {
            return help_for(&tail[..tail.len() - 1], true);
        }
        return help_for(tail, false);
    }

    let matched = find_route(&argv);
    if let Some(route) = matched.filter(|r| r.local == "tool") {
        return parse_route(route, &argv[route.prefix.len()..], false, false);
    }
    if let Some(route) = matched.filter(|r| r.passthrough) {
        if argv.len() == route.prefix.len() + 1
            && argv
                .last()
                .is_some_and(|w| HELP_WORDS.contains(&w.as_str()))
        {
            let prefix: Vec<String> = route.prefix.iter().map(|s| (*s).to_string()).collect();
            return Ok(help_plan(&prefix, None));
        }
        if argv.len() == route.prefix.len() + 2 {
            let a = argv[argv.len() - 2].as_str();
            let b = argv[argv.len() - 1].as_str();
            if (HELP_WORDS.contains(&a) && b == "--all")
                || (a == "--all" && HELP_WORDS.contains(&b))
            {
                let prefix: Vec<String> = route.prefix.iter().map(|s| (*s).to_string()).collect();
                return Ok(help_plan_ext(&prefix, None, true));
            }
        }
        return parse_route(route, &argv[route.prefix.len()..], false, false);
    }
    if matched.is_some()
        || explicit_routes_sorted()
            .iter()
            .any(|c| c.prefix.first().copied() == Some(argv[0].as_str()))
    {
        let passthrough_text = matched.is_some_and(|r| {
            r.operands.last().is_some_and(|op| {
                matches!(op.ty, OperandType::Text | OperandType::TextWithChoices(_))
            })
        }) && argv.iter().any(|w| w == "--");
        if !passthrough_text
            && argv.len() >= 2
            && argv[argv.len() - 1] == "--all"
            && HELP_WORDS.contains(&argv[argv.len() - 2].as_str())
        {
            let words = &argv[..argv.len() - 2];
            let route = find_route(words);
            if route.is_none_or(|r| r.prefix.len() == words.len()) {
                return help_for(words, true);
            }
            let r = route.expect("checked");
            let mut sub: Vec<String> = argv[r.prefix.len()..argv.len() - 2].to_vec();
            sub.push(argv[argv.len() - 2].clone());
            return parse_route(r, &sub, true, true);
        }
        let last_is_help = argv
            .last()
            .is_some_and(|w| HELP_WORDS.contains(&w.as_str()));
        if !passthrough_text && last_is_help {
            if argv.len() >= 2 && argv[argv.len() - 2] == "--all" {
                let words_without_all = &argv[..argv.len() - 2];
                let route_without_all = find_route(words_without_all);
                if route_without_all.is_none_or(|r| r.prefix.len() == words_without_all.len()) {
                    return help_for(words_without_all, true);
                }
            }
            let words = &argv[..argv.len() - 1];
            let route = find_route(words);
            if route.is_none_or(|r| r.prefix.len() == words.len()) {
                return help_for(words, false);
            }
            let r = route.expect("checked");
            return parse_route(r, &argv[r.prefix.len()..], true, false);
        }
        let Some(route) = matched else {
            if argv.len() == 1 && matches!(argv[0].as_str(), "jit" | "vector") {
                return Ok(help_plan(&[argv[0].clone()], None));
            }
            if let Some(sub) = argv.get(1) {
                return Err(fail_unknown_subcommand(&argv[0], sub));
            }
            let subs = subcommands_for(&argv[0]);
            return Err(CommandInputError::new(format!(
                "pdd {}: missing subcommand. Valid subcommands: {}. Run pdd {} --help.",
                sanitize_token(&argv[0]),
                subs.join(", "),
                sanitize_token(&argv[0])
            )));
        };
        return parse_route(route, &argv[route.prefix.len()..], false, false);
    }

    if let Some(direct) = direct_route() {
        if is_retired_app_map_target(&argv[0]) {
            return Err(fail_removed_app_map());
        }
        if is_direct_prompt_target(&argv[0]) {
            return parse_direct_file(direct, &argv[0], &argv[1..], BTreeMap::new());
        }
        if argv[0] == "." {
            if argv.len() == 3
                && ((HELP_WORDS.contains(&argv[1].as_str()) && argv[2] == "--all")
                    || (argv[1] == "--all" && HELP_WORDS.contains(&argv[2].as_str())))
            {
                return Ok(help_plan_ext(&[".".to_string()], None, true));
            }
            let plan = parse_direct_tail(direct, &argv[1..], BTreeMap::new(), 0)?;
            return apply_project_entry(plan, project_entry);
        }
        if argv[0].starts_with('-') {
            let plan = parse_direct_leading_options(direct, &argv, &resolve_target)?;
            return apply_project_entry(plan, project_entry);
        }
        if let Some(resolved) = resolve_target(&argv[0]) {
            if resolved.kind == "prompt" {
                return parse_direct_file(direct, &resolved.operand, &argv[1..], BTreeMap::new());
            }
            if resolved.kind == "story" {
                let mut words = vec![resolved.operand];
                words.extend_from_slice(&argv[1..]);
                return parse_direct_tail(direct, &words, BTreeMap::new(), 1);
            }
        }
    }

    if !argv[0].starts_with('-') {
        return Err(CommandInputError::new(format!(
            "Unknown command \"{}\". Run pdd --help to see the commands.",
            sanitize_token(&argv[0])
        )));
    }
    Err(fail())
}

#[cfg(test)]
mod direct_help_tests {
    use super::*;

    fn args(words: &[&str]) -> Vec<String> {
        words.iter().map(|w| (*w).to_string()).collect()
    }

    fn resolve(word: &str) -> Option<ResolvedDirectTarget> {
        match word {
            "todo" => Some(ResolvedDirectTarget {
                kind: "prompt".into(),
                operand: "prompts/todo.prompt.md".into(),
            }),
            "my-story" => Some(ResolvedDirectTarget {
                kind: "story".into(),
                operand: "my-story".into(),
            }),
            _ => None,
        }
    }

    #[test]
    fn prompt_and_story_help_before_double_dash_dispatches_to_cli_help() {
        for (words, expect_all) in [
            (&["prompts/app.prompt.md", "--help"][..], false),
            (&["prompts/app.prompt.md", "-h"][..], false),
            (&["prompts/app.prompt.md", "-help"][..], false),
            (&["prompts/app.prompt.md", "--help", "--all"][..], true),
            (&["prompts/app.prompt.md", "--all", "--help"][..], true),
            (&["--fresh", "prompts/app.prompt.md", "--help"][..], false),
            (&["prompts/app.prompt.md", "--page", "--help"][..], false),
            (
                &["prompts/app.prompt.md", "--call", "main", "--help"][..],
                false,
            ),
            (&["todo", "--help"][..], false),
            (&["todo", "-h"][..], false),
            (&["my-story", "--help"][..], false),
            (&["my-story", "-h"][..], false),
            (&["my-story", "--help", "--all"][..], true),
            (
                &[
                    "prompts/app.prompt.md",
                    "--real",
                    "a",
                    "--real",
                    "b",
                    "--help",
                ][..],
                false,
            ),
            (
                &[
                    "--real",
                    "a",
                    "prompts/app.prompt.md",
                    "--real",
                    "b",
                    "--help",
                ][..],
                false,
            ),
        ] {
            let plan = parse_argv(&args(words), resolve)
                .unwrap_or_else(|e| panic!("{words:?} failed: {}", e.message));
            assert_eq!(plan.local, "help", "{words:?}");
            assert_eq!(plan.help_prefix, vec![".".to_string()], "{words:?}");
            assert_eq!(plan.show_all, expect_all, "{words:?}");
        }
    }

    #[test]
    fn help_after_double_dash_forwards_to_program_and_refused_opts_never_hide_behind_help() {
        for (words, expected_operands) in [
            (
                &["prompts/app.prompt.md", "--", "--help"][..],
                vec!["prompts/app.prompt.md", "--help"],
            ),
            (
                &["prompts/app.prompt.md", "--", "-h"][..],
                vec!["prompts/app.prompt.md", "-h"],
            ),
            (
                &["--fresh", "prompts/app.prompt.md", "--", "--help"][..],
                vec!["prompts/app.prompt.md", "--help"],
            ),
            (
                &["todo", "--", "--help"][..],
                vec!["prompts/todo.prompt.md", "--help"],
            ),
            (
                &["my-story", "--", "--help"][..],
                vec!["my-story", "--help"],
            ),
        ] {
            let plan = parse_argv(&args(words), resolve)
                .unwrap_or_else(|e| panic!("{words:?} failed: {}", e.message));
            assert_eq!(plan.local, "runtime-try", "{words:?}");
            assert_eq!(plan.operands, expected_operands, "{words:?}");
        }

        // Retired or invalid PDD options before `--help` still exit 2 instead of silently showing help.
        for bad in [
            &["prompts/app.prompt.md", "--agent", "codex", "--help"][..],
            &["prompts/app.prompt.md", "--live-local", "--help"][..],
            &["prompts/app.prompt.md", "--serve", "070", "--help"][..],
        ] {
            let err = parse_argv(&args(bad), resolve).expect_err(&format!("{bad:?} must fail"));
            assert_eq!(err.exit_code, 2, "{bad:?}");
        }

        // Repeatable `--real` options merge cleanly across prefix and trailing positions.
        let plan = parse_argv(
            &args(&[
                "--real",
                "a",
                "prompts/app.prompt.md",
                "--real",
                "b",
                "--real",
                "c",
            ]),
            resolve,
        )
        .expect("repeatable --real options must merge");
        assert_eq!(plan.local, "runtime-try");
        assert_eq!(plan.operands, vec!["prompts/app.prompt.md"]);
        assert_eq!(
            plan.options.get("--real"),
            Some(&OptionValue::List(vec![
                "a".to_string(),
                "b".to_string(),
                "c".to_string(),
            ]))
        );
    }
}

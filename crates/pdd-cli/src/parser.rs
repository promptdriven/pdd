// Prompt: prompts/cli/argument-parser.prompt.md

//! CLI argument parser matching `prompts/cli/argument-parser.prompt.md`.

use crate::catalog::{
    public_command_routes, OperandType, OptionKind, OptionSpec, RouteSpec, REMOVED_COMMANDS,
};
use regex::Regex;
use std::collections::{BTreeMap, HashSet};
use std::sync::OnceLock;

const HELP_WORDS: &[&str] = &["--help", "-h", "-help"];
const DIRECT_TRAILING_OPTIONS: &[&str] = &[
    "--tab",
    "--new",
    "--fresh",
    "--live-local",
    "--command-manifest",
    "--allow-live-writes",
    "--page",
    "--cli",
    "--shell",
    "--serve",
    "--allow-origins",
    "--trust-proxy",
    "--serve-token",
    "--serve-header",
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
/// Removed `pdd run` options that were read after a prompt file, each with one value. After the
/// file they say no instead of reaching the program as arguments.
const RETIRED_DIRECT_TRAILING_OPTIONS: &[&str] = &["--agent", "--app-map"];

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

fn fail_unknown_option(route: &RouteSpec, word: &str) -> CommandInputError {
    if route.prefix == ["test"] && word == "--bind-criteria" {
        return CommandInputError::new(
            "--bind-criteria was removed. Run pdd migrate instead.".to_string(),
        );
    }
    if route.prefix.is_empty() || route.prefix[0].starts_with('-') {
        return fail();
    }
    let cmd = format!("pdd {}", route.prefix.join(" "));
    CommandInputError::new(format!(
        "Unsupported command or options in pdd: unknown option \"{}\" for {cmd}. Run {cmd} --help.",
        sanitize_token(word)
    ))
}

fn explicit_routes_sorted() -> Vec<&'static RouteSpec> {
    let mut list: Vec<&'static RouteSpec> = public_command_routes()
        .iter()
        .filter(|r| !r.prefix.is_empty())
        .collect();
    list.sort_by_key(|a| std::cmp::Reverse(a.prefix.len()));
    list
}

fn run_route() -> Option<&'static RouteSpec> {
    public_command_routes().iter().find(|r| r.id == "run")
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
    let mut removed_routes: Vec<&'static RouteSpec> = public_command_routes()
        .iter()
        .filter(|r| !r.removed.is_empty())
        .collect();
    removed_routes.sort_by_key(|a| std::cmp::Reverse(a.removed.len()));
    for route in removed_routes {
        let word = route.removed[0];
        let flags = &route.removed[1..];
        if head == word && flags.iter().all(|f| rest.iter().any(|w| w == f)) {
            return Err(CommandInputError::new(format!(
                "pdd {} was removed. Use pdd {}.",
                route.removed.join(" "),
                route.prefix.join(" ")
            )));
        }
    }
    for retired in REMOVED_COMMANDS {
        if input.len() >= at + retired.words.len()
            && retired
                .words
                .iter()
                .enumerate()
                .all(|(i, w)| input[at + i] == *w)
        {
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
    Err(fail())
}

fn valid_option_value(spec: &OptionSpec, value: Option<&str>) -> bool {
    static UUID_RE: OnceLock<Regex> = OnceLock::new();
    static BATCH_RE: OnceLock<Regex> = OnceLock::new();

    let Some(val) = value else {
        return false;
    };
    match spec.kind {
        OptionKind::Integer { min, max } => {
            val.bytes().all(|byte| byte.is_ascii_digit())
                && (val == "0" || !val.starts_with('0'))
                && val.parse::<i64>().is_ok_and(|n| n >= min && n <= max)
        }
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
        OptionKind::Text | OptionKind::RepeatText => !val.trim().is_empty(),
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
    let Some(option) = route.options.iter().find(|o| o.name == word) else {
        return if speculative {
            Ok(None)
        } else {
            Err(fail_unknown_option(route, word))
        };
    };
    let is_repeat = matches!(option.kind, OptionKind::RepeatText);
    if options.contains_key(word) && !is_repeat {
        return if speculative { Ok(None) } else { Err(fail()) };
    }
    match option.kind {
        OptionKind::Flag => {
            options.insert(word.clone(), OptionValue::Flag);
            Ok(Some(index))
        }
        OptionKind::OptionalInteger { min, max } => {
            let next = words.get(index + 1).map(String::as_str);
            if let Some(n_str) =
                next.filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            {
                if n_str.len() > 1 && n_str.starts_with('0') {
                    return if speculative { Ok(None) } else { Err(fail()) };
                }
                let Ok(n) = n_str.parse::<i64>() else {
                    return if speculative { Ok(None) } else { Err(fail()) };
                };
                if n < min || n > max {
                    return if speculative { Ok(None) } else { Err(fail()) };
                }
                options.insert(word.clone(), OptionValue::Text(n_str.to_string()));
                Ok(Some(index + 1))
            } else {
                options.insert(word.clone(), OptionValue::Flag);
                Ok(Some(index))
            }
        }
        OptionKind::OptionalText => {
            if let Some(next) = words.get(index + 1).filter(|s| !s.starts_with('-')) {
                if next.trim().is_empty() {
                    return if speculative { Ok(None) } else { Err(fail()) };
                }
                options.insert(word.clone(), OptionValue::Text(next.clone()));
                Ok(Some(index + 1))
            } else {
                options.insert(word.clone(), OptionValue::Flag);
                Ok(Some(index))
            }
        }
        OptionKind::RepeatText => {
            let next_val = words.get(index + 1).map(String::as_str);
            if !valid_option_value(option, next_val) {
                return if speculative { Ok(None) } else { Err(fail()) };
            }
            let val = next_val.unwrap_or("").to_string();
            match options.get_mut(word) {
                Some(OptionValue::List(items)) => items.push(val),
                _ => {
                    options.insert(word.clone(), OptionValue::List(vec![val]));
                }
            }
            Ok(Some(index + 1))
        }
        _ => {
            let next_val = words.get(index + 1).map(String::as_str);
            if !valid_option_value(option, next_val) {
                return if speculative { Ok(None) } else { Err(fail()) };
            }
            options.insert(
                word.clone(),
                OptionValue::Text(next_val.unwrap_or("").to_string()),
            );
            Ok(Some(index + 1))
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

/// True when the optional-integer option at `index` (such as `--serve`) is followed by digits that
/// it refuses: a leading zero or a number outside its range, such as `--serve 070`.
fn has_refused_optional_integer(route: &RouteSpec, words: &[String], index: usize) -> bool {
    let Some(option) = route.options.iter().find(|o| o.name == words[index]) else {
        return false;
    };
    let OptionKind::OptionalInteger { min, max } = option.kind else {
        return false;
    };
    words
        .get(index + 1)
        .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        .is_some_and(|digits| {
            (digits.len() > 1 && digits.starts_with('0'))
                || !digits
                    .parse::<i64>()
                    .is_ok_and(|n| (min..=max).contains(&n))
        })
}

fn tail_activates_call_mode(direct: &RouteSpec, tail: &[String]) -> bool {
    let mut i = 0usize;
    while i < tail.len() {
        let word = &tail[i];
        if !word.starts_with('-') {
            return false;
        }
        if word == "--call" {
            return true;
        }
        let Some(opt) = direct.options.iter().find(|o| o.name == word) else {
            return false;
        };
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
    let call_mode = prefix_options.contains_key("--call") || tail_activates_call_mode(direct, tail);
    if call_mode {
        let mut merged = prefix_options;
        let mut i = 0usize;
        while i < tail.len() {
            let word = &tail[i];
            if !word.starts_with('-') {
                return Err(fail());
            }
            if has_refused_optional_integer(direct, tail, i) {
                return Err(fail());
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
    // A removed option or a refused `--serve` port only says no when every trailing word is a
    // pdd option; any program word keeps the whole tail as program arguments.
    let mut refused = None;
    let mut i = 0usize;
    while i < tail.len() {
        let word = &tail[i];
        if RETIRED_DIRECT_TRAILING_OPTIONS.contains(&word.as_str()) {
            refused.get_or_insert_with(|| fail_unknown_option(direct, word));
            i += 2;
            continue;
        }
        if !word.starts_with('-')
            || !trailing_set.contains(word.as_str())
            || prefix_options.contains_key(word)
            || trailing.contains_key(word)
        {
            all_trailing = false;
            break;
        }
        if has_refused_optional_integer(direct, tail, i) {
            refused.get_or_insert_with(fail);
            i += 2;
            continue;
        }
        match consume_option(direct, &mut trailing, tail, i, true) {
            Ok(Some(next_idx)) => i = next_idx + 1,
            _ => {
                all_trailing = false;
                break;
            }
        }
    }
    if all_trailing {
        if let Some(err) = refused {
            return Err(err);
        }
        let mut merged = prefix_options;
        merged.extend(trailing);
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
        return Err(fail());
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

fn parse_run_subcommand<F>(
    run_spec: &'static RouteSpec,
    rest: &[String],
    resolve_target: &F,
) -> Result<ParsedPlan, CommandInputError>
where
    F: Fn(&str) -> Option<ResolvedDirectTarget>,
{
    let run_prefix = vec!["run".to_string()];
    if rest.is_empty() {
        return Ok(help_plan(&run_prefix, None));
    }
    if HELP_WORDS.contains(&rest[0].as_str()) {
        let show_all = rest.get(1).map(String::as_str) == Some("--all");
        return Ok(help_plan_ext(&run_prefix, None, show_all));
    }
    if rest.len() == 2 && rest[0] == "--all" && HELP_WORDS.contains(&rest[1].as_str()) {
        return Ok(help_plan_ext(&run_prefix, None, true));
    }
    if is_retired_app_map_target(&rest[0]) {
        return Err(fail_removed_app_map());
    }
    if is_direct_prompt_target(&rest[0]) {
        return parse_direct_file(run_spec, &rest[0], &rest[1..], BTreeMap::new());
    }
    if rest[0] == "." {
        if rest.len() == 3
            && ((HELP_WORDS.contains(&rest[1].as_str()) && rest[2] == "--all")
                || (rest[1] == "--all" && HELP_WORDS.contains(&rest[2].as_str())))
        {
            return Ok(help_plan_ext(&run_prefix, None, true));
        }
        return parse_direct_tail(run_spec, &rest[1..], BTreeMap::new(), 0);
    }
    if rest[0].starts_with('-') {
        return parse_direct_leading_options(run_spec, rest, resolve_target);
    }
    if let Some(resolved) = resolve_target(&rest[0]) {
        if resolved.kind == "prompt" {
            return parse_direct_file(run_spec, &resolved.operand, &rest[1..], BTreeMap::new());
        }
        if resolved.kind == "story" {
            let mut words = vec![resolved.operand];
            words.extend_from_slice(&rest[1..]);
            return parse_direct_tail(run_spec, &words, BTreeMap::new(), 1);
        }
    }
    parse_direct_tail(run_spec, rest, BTreeMap::new(), 1)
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
    if !direct.options.iter().any(|o| o.name == argv[0]) {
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
        let forwarded = if route.local != "tool" && words.first().map(String::as_str) == Some("--")
        {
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
            operands.push(word.clone());
            index += 1;
        }
    }
    let minimum = route.operands.iter().filter(|op| !op.optional).count();
    let repeats = route.operands.last().is_some_and(|op| op.repeat);
    if operands.len() < minimum || (!repeats && operands.len() > route.operands.len()) {
        return Err(fail());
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
            return Err(fail());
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
    if argv.is_empty() || (argv.len() == 1 && HELP_WORDS.contains(&argv[0].as_str())) {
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
                    Err(fail())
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
            return Err(fail());
        }
        if tail.last().map(String::as_str) == Some("--all") {
            return help_for(&tail[..tail.len() - 1], true);
        }
        return help_for(tail, false);
    }

    if argv[0] == "run" {
        if let Some(run_spec) = run_route() {
            return parse_run_subcommand(run_spec, &argv[1..], &resolve_target);
        }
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
            if argv.len() == 1 && argv[0].as_str() == "jit" {
                return Ok(help_plan(&[argv[0].clone()], None));
            }
            return Err(fail());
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
            return parse_direct_tail(direct, &argv[1..], BTreeMap::new(), 0);
        }
        if argv[0].starts_with('-') {
            return parse_direct_leading_options(direct, &argv, &resolve_target);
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

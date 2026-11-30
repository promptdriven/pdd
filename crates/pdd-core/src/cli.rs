// Prompt: prompts/pdd-core/cli.prompt.md

use serde::{Deserialize, Serialize};

pub const PDD_CORE_VERSION: &str = "0.1.56";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatusArgs {
    pub paths: Vec<String>,
    pub changed: bool,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OwnerArgs {
    pub paths: Vec<String>,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FilesArgs {
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UpdateArgs {
    pub files: Vec<String>,
    pub from: Option<String>,
    pub branch: bool,
    pub all: bool,
    pub check: bool,
    pub write: bool,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LintArgs {
    pub words: Vec<String>,
    pub local: bool,
    pub diff: bool,
    pub base_ref: Option<String>,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveArgs {
    pub base: Option<String>,
    pub test: Option<String>,
    pub expect: Option<String>,
    pub overlay: Vec<String>,
    pub setup: Option<String>,
    pub timeout_minutes: i64,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ParsedArgs {
    Status(StatusArgs),
    Owner(OwnerArgs),
    Files(FilesArgs),
    Update(UpdateArgs),
    Lint(LintArgs),
    Prove(ProveArgs),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CliParseResult {
    pub exit_code: Option<i32>,
    pub action: String,
    pub command: Option<String>,
    pub stdout: String,
    pub stderr: String,
    #[serde(skip_serializing)]
    pub args: Option<ParsedArgs>,
}

fn sanitize_token(s: &str) -> String {
    s.chars()
        .map(|c| {
            if (c as u32) < 0x20 || c == '\x7f' {
                ' '
            } else {
                c
            }
        })
        .collect()
}

fn is_help_flag(s: &str) -> bool {
    matches!(s, "--help" | "-h" | "-help")
}

fn is_known_command(cmd: &str) -> bool {
    matches!(
        cmd,
        "status" | "owner" | "files" | "update" | "lint" | "prove"
    )
}

pub fn render_root_help() -> String {
    format!(
        "pdd-core {PDD_CORE_VERSION} — offline deterministic PDD core CLI\n\
\n\
Usage:\n\
  pdd-core <command> [options]\n\
  pdd-core --help | --version\n\
\n\
Commands:\n\
  status   Offline repository status, ownership, and Feature Map overview\n\
  owner    Look up owning .prompt.md file(s) for repository paths\n\
  files    List prompts, Stories, tests, orphans, and preflight refusals\n\
  update   Read-only drift and symbol-change inspection\n\
  lint     Fast offline structural, Story, scenario, SVG, and diff lint\n\
  prove    Deterministic offline proof (Feature Map and bug-contrast modes)\n\
\n\
Global options:\n\
  -h, --help     Show help\n\
  -V, --version  Show version ({PDD_CORE_VERSION})\n"
    )
}

pub fn render_subcommand_help(cmd: &str) -> Option<String> {
    let text = match cmd {
        "status" => {
            "Usage: pdd-core status [PATH...] [--changed] [--json]\n\
\n\
Offline repository overview combining PDD inventory, init-block status, ownership, and Feature Map.\n\
\n\
Options:\n\
  --changed   Include working-tree and branch-diff changed files\n\
  --json      Print pdd.status.v1 JSON\n\
  -h, --help  Show this help\n\
\n\
Exit codes:\n\
  0  Success\n\
  2  Outside Git repository or invalid path/option\n"
        }
        "owner" => {
            "Usage: pdd-core owner PATH... [--json]\n\
\n\
Look up explicit .prompt.md owners for one or more repository paths.\n\
\n\
Options:\n\
  --json      Print pdd.owner.v1 JSON\n\
  -h, --help  Show this help\n\
\n\
Exit codes:\n\
  0  Success (owned or unowned)\n\
  1  Misplaced test prompt violation\n\
  2  Missing PATH, outside Git repository, or escaping path\n"
        }
        "files" => {
            "Usage: pdd-core files [--json]\n\
\n\
List repository prompts, Stories, paired tests, orphans, and preflight refusals offline.\n\
\n\
Options:\n\
  --json      Print pdd.files.v1 JSON\n\
  -h, --help  Show this help\n\
\n\
Exit codes:\n\
  0  Success\n\
  2  Outside Git repository or invalid option\n\
  4  Root discovery or workspace config failure\n"
        }
        "update" => {
            "Usage: pdd-core update [FILE...] [--from RANGE] [--branch] [--all] [--check] [--json]\n\
\n\
Read-only prompt drift and symbol-change inspection (zero writes, zero AI calls).\n\
\n\
Options:\n\
  --from RANGE  Inspect changes across Git range\n\
  --branch      Inspect branch diff plus working-tree changes\n\
  --all         Inspect all Git-tracked non-secret files\n\
  --check       Exit 1 when stale/deleted drift or structural failure exists\n\
  --json        Print pdd.update-sync.v1 JSON\n\
  -h, --help    Show this help\n\
\n\
Exit codes:\n\
  0  Clean (or non---check inspection)\n\
  1  Drift detected under --check\n\
  2  Usage error or outside Git repository\n"
        }
        "lint" => {
            "Usage: pdd-core lint [STORY|PROMPT...] [--local] [--diff [BASE]] [--json]\n\
\n\
Fast offline structural, Story, scenario/app-map, SVG wireframe, and diff lint.\n\
\n\
Options:\n\
  --local        Run offline local lint (default)\n\
  --diff [BASE]  Scope checks to changes relative to BASE or merge-base\n\
  --json         Print pdd.local-lint.v1 JSON\n\
  -h, --help     Show this help\n\
\n\
Exit codes:\n\
  0  No hard errors\n\
  1  Hard lint error(s) found\n\
  2  Usage error, unmatched target, or outside Git repository\n"
        }
        "prove" => {
            "Usage:\n\
  pdd-core prove [--base REF] [--timeout MIN] [--json]\n\
  pdd-core prove --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--timeout MIN] [--json]\n\
\n\
Deterministic offline proof runner (Feature Map verification and bug-contrast worktrees).\n\
\n\
Options:\n\
  --base REF       Base Git ref\n\
  --test CMD       Literal test command for bug-contrast mode\n\
  --expect TEXT    Expected failure substring on base for bug-contrast mode\n\
  --overlay GLOB   Additional test/fixture glob overlaid onto base (repeatable)\n\
  --setup CMD      Optional setup command run before --test\n\
  --timeout MIN    Timeout in minutes (integer 1..=120, default 10)\n\
  --json           Print pdd.prove.v1 JSON\n\
  -h, --help       Show this help\n\
\n\
Exit codes:\n\
  0  Proved\n\
  1  Failed\n\
  2  Usage error or outside Git repository\n\
  3  Not proved\n"
        }
        _ => return None,
    };
    Some(text.to_string())
}

fn err_result(msg: impl Into<String>) -> CliParseResult {
    let mut stderr = msg.into();
    if !stderr.ends_with('\n') {
        stderr.push('\n');
    }
    CliParseResult {
        exit_code: Some(2),
        action: "error".to_string(),
        command: None,
        stdout: String::new(),
        stderr,
        args: None,
    }
}

fn help_result(stdout: String, command: Option<&str>) -> CliParseResult {
    CliParseResult {
        exit_code: Some(0),
        action: "help".to_string(),
        command: command.map(str::to_string),
        stdout,
        stderr: String::new(),
        args: None,
    }
}

fn unknown_flag_err(subcmd: Option<&str>, flag: &str) -> CliParseResult {
    let safe = sanitize_token(flag);
    match subcmd {
        Some(c) => err_result(format!(
            "Unknown option \"{safe}\". Run pdd-core {c} --help for usage."
        )),
        None => err_result(format!(
            "Unknown option \"{safe}\". Run pdd-core --help for usage."
        )),
    }
}

pub fn parse_cli(argv: &[String]) -> CliParseResult {
    for arg in argv {
        if arg.contains('\0') {
            return err_result("Argument contains NUL byte.");
        }
    }

    if argv.is_empty() {
        return help_result(render_root_help(), None);
    }

    let first = argv[0].as_str();
    if first == "--version" || first == "-V" {
        if argv.len() > 1 {
            return err_result("Unexpected arguments alongside --version.");
        }
        return CliParseResult {
            exit_code: Some(0),
            action: "version".to_string(),
            command: None,
            stdout: format!("{PDD_CORE_VERSION}\n"),
            stderr: String::new(),
            args: None,
        };
    }

    if is_help_flag(first) {
        if argv.len() > 1 {
            return err_result("Unexpected arguments alongside --help.");
        }
        return help_result(render_root_help(), None);
    }

    if first == "help" {
        if argv.len() == 1 {
            return help_result(render_root_help(), None);
        }
        if argv.len() == 2 {
            let sub = argv[1].as_str();
            if let Some(h) = render_subcommand_help(sub) {
                return help_result(h, Some(sub));
            }
            return err_result(format!(
                "Unknown command \"{}\". Run pdd-core --help to see the commands.",
                sanitize_token(sub)
            ));
        }
        return err_result("Too many arguments for help. Usage: pdd-core help [command]");
    }

    if first.starts_with('-') {
        return unknown_flag_err(None, first);
    }

    if !is_known_command(first) {
        return err_result(format!(
            "Unknown command \"{}\". Run pdd-core --help to see the commands.",
            sanitize_token(first)
        ));
    }

    let rest = &argv[1..];
    match first {
        "status" => parse_status(rest),
        "owner" => parse_owner(rest),
        "files" => parse_files(rest),
        "update" => parse_update(rest),
        "lint" => parse_lint(rest),
        "prove" => parse_prove(rest),
        _ => unreachable!(),
    }
}

fn check_subcommand_help(cmd: &str, rest: &[String]) -> Option<CliParseResult> {
    let mut after_dd = false;
    let mut saw_help = false;
    for arg in rest {
        if !after_dd && arg == "--" {
            after_dd = true;
            continue;
        }
        if !after_dd && is_help_flag(arg) {
            saw_help = true;
        }
    }
    if saw_help && rest.len() == 1 && is_help_flag(&rest[0]) {
        return Some(help_result(render_subcommand_help(cmd).unwrap(), Some(cmd)));
    }
    None
}

fn parse_status(rest: &[String]) -> CliParseResult {
    if let Some(h) = check_subcommand_help("status", rest) {
        return h;
    }
    let mut paths = Vec::new();
    let mut changed = false;
    let mut json = false;
    let mut after_dd = false;
    let mut saw_help = false;

    for arg in rest {
        if !after_dd && arg == "--" {
            after_dd = true;
            continue;
        }
        if !after_dd && arg.starts_with('-') {
            if is_help_flag(arg) {
                saw_help = true;
            } else if arg == "--changed" {
                if changed {
                    return err_result("Duplicate option \"--changed\".");
                }
                changed = true;
            } else if arg == "--json" {
                if json {
                    return err_result("Duplicate option \"--json\".");
                }
                json = true;
            } else {
                return unknown_flag_err(Some("status"), arg);
            }
        } else {
            paths.push(arg.clone());
        }
    }

    if saw_help {
        return help_result(render_subcommand_help("status").unwrap(), Some("status"));
    }

    CliParseResult {
        exit_code: None,
        action: "dispatch".to_string(),
        command: Some("status".to_string()),
        stdout: String::new(),
        stderr: String::new(),
        args: Some(ParsedArgs::Status(StatusArgs {
            paths,
            changed,
            json,
        })),
    }
}

fn parse_owner(rest: &[String]) -> CliParseResult {
    if let Some(h) = check_subcommand_help("owner", rest) {
        return h;
    }
    let mut paths = Vec::new();
    let mut json = false;
    let mut after_dd = false;
    let mut saw_help = false;

    for arg in rest {
        if !after_dd && arg == "--" {
            after_dd = true;
            continue;
        }
        if !after_dd && arg.starts_with('-') {
            if is_help_flag(arg) {
                saw_help = true;
            } else if arg == "--json" {
                if json {
                    return err_result("Duplicate option \"--json\".");
                }
                json = true;
            } else {
                return unknown_flag_err(Some("owner"), arg);
            }
        } else {
            paths.push(arg.clone());
        }
    }

    if saw_help {
        return help_result(render_subcommand_help("owner").unwrap(), Some("owner"));
    }

    if paths.is_empty() {
        return err_result("pdd-core owner requires at least one PATH argument. Usage: pdd-core owner PATH... [--json]");
    }

    CliParseResult {
        exit_code: None,
        action: "dispatch".to_string(),
        command: Some("owner".to_string()),
        stdout: String::new(),
        stderr: String::new(),
        args: Some(ParsedArgs::Owner(OwnerArgs { paths, json })),
    }
}

fn parse_files(rest: &[String]) -> CliParseResult {
    if let Some(h) = check_subcommand_help("files", rest) {
        return h;
    }
    let mut json = false;
    let mut saw_help = false;

    for arg in rest {
        if arg.starts_with('-') {
            if is_help_flag(arg) {
                saw_help = true;
            } else if arg == "--json" {
                if json {
                    return err_result("Duplicate option \"--json\".");
                }
                json = true;
            } else {
                return unknown_flag_err(Some("files"), arg);
            }
        } else {
            return err_result(format!(
                "Unexpected operand \"{}\" for pdd-core files. Usage: pdd-core files [--json]",
                sanitize_token(arg)
            ));
        }
    }

    if saw_help {
        return help_result(render_subcommand_help("files").unwrap(), Some("files"));
    }

    CliParseResult {
        exit_code: None,
        action: "dispatch".to_string(),
        command: Some("files".to_string()),
        stdout: String::new(),
        stderr: String::new(),
        args: Some(ParsedArgs::Files(FilesArgs { json })),
    }
}

fn parse_update(rest: &[String]) -> CliParseResult {
    if let Some(h) = check_subcommand_help("update", rest) {
        return h;
    }
    let mut files = Vec::new();
    let mut from: Option<String> = None;
    let mut branch = false;
    let mut all = false;
    let mut check = false;
    let mut write = false;
    let mut json = false;
    let mut after_dd = false;
    let mut saw_help = false;

    let mut i = 0;
    while i < rest.len() {
        let arg = &rest[i];
        if !after_dd && arg == "--" {
            after_dd = true;
            i += 1;
            continue;
        }
        if !after_dd && arg.starts_with('-') {
            if is_help_flag(arg) {
                saw_help = true;
            } else if arg == "--from" {
                if from.is_some() {
                    return err_result("Duplicate option \"--from\".");
                }
                if i + 1 >= rest.len() {
                    return err_result("Missing value for \"--from\".");
                }
                i += 1;
                from = Some(rest[i].clone());
            } else if let Some(val) = arg.strip_prefix("--from=") {
                if from.is_some() {
                    return err_result("Duplicate option \"--from\".");
                }
                if val.is_empty() {
                    return err_result("Missing value for \"--from\".");
                }
                from = Some(val.to_string());
            } else if arg == "--branch" {
                branch = true;
            } else if arg == "--all" {
                all = true;
            } else if arg == "--check" {
                check = true;
            } else if arg == "--write" {
                write = true;
            } else if arg == "--json" {
                json = true;
            } else {
                return unknown_flag_err(Some("update"), arg);
            }
        } else {
            files.push(arg.clone());
        }
        i += 1;
    }

    if saw_help {
        return help_result(render_subcommand_help("update").unwrap(), Some("update"));
    }

    if check && write {
        return err_result("Cannot combine --check and --write.");
    }

    let scope_count = usize::from(!files.is_empty())
        + usize::from(from.is_some())
        + usize::from(branch)
        + usize::from(all);
    if scope_count > 1 {
        return err_result("Cannot combine FILE operands with --from, --branch, or --all.");
    }

    CliParseResult {
        exit_code: None,
        action: "dispatch".to_string(),
        command: Some("update".to_string()),
        stdout: String::new(),
        stderr: String::new(),
        args: Some(ParsedArgs::Update(UpdateArgs {
            files,
            from,
            branch,
            all,
            check,
            write,
            json,
        })),
    }
}

fn parse_lint(rest: &[String]) -> CliParseResult {
    if let Some(h) = check_subcommand_help("lint", rest) {
        return h;
    }
    let mut words = Vec::new();
    let mut local = false;
    let mut diff = false;
    let mut base_ref: Option<String> = None;
    let mut json = false;
    let mut after_dd = false;
    let mut saw_help = false;

    let mut i = 0;
    while i < rest.len() {
        let arg = &rest[i];
        if !after_dd && arg == "--" {
            after_dd = true;
            i += 1;
            continue;
        }
        if !after_dd && arg.starts_with('-') {
            if is_help_flag(arg) {
                saw_help = true;
            } else if arg == "--local" {
                local = true;
            } else if arg == "--json" {
                json = true;
            } else if arg == "--diff" {
                if diff {
                    return err_result("Duplicate option \"--diff\".");
                }
                diff = true;
                if i + 1 < rest.len() && !rest[i + 1].starts_with('-') {
                    i += 1;
                    base_ref = Some(rest[i].clone());
                }
            } else if let Some(val) = arg.strip_prefix("--diff=") {
                if diff {
                    return err_result("Duplicate option \"--diff\".");
                }
                diff = true;
                if val.trim().is_empty() {
                    return err_result("Blank value for \"--diff=\".");
                }
                base_ref = Some(val.to_string());
            } else {
                return unknown_flag_err(Some("lint"), arg);
            }
        } else {
            words.push(arg.clone());
        }
        i += 1;
    }

    if saw_help {
        return help_result(render_subcommand_help("lint").unwrap(), Some("lint"));
    }

    CliParseResult {
        exit_code: None,
        action: "dispatch".to_string(),
        command: Some("lint".to_string()),
        stdout: String::new(),
        stderr: String::new(),
        args: Some(ParsedArgs::Lint(LintArgs {
            words,
            local,
            diff,
            base_ref,
            json,
        })),
    }
}

fn parse_prove(rest: &[String]) -> CliParseResult {
    if let Some(h) = check_subcommand_help("prove", rest) {
        return h;
    }
    let mut base: Option<String> = None;
    let mut test: Option<String> = None;
    let mut expect: Option<String> = None;
    let mut overlay: Vec<String> = Vec::new();
    let mut setup: Option<String> = None;
    let mut timeout_minutes: Option<i64> = None;
    let mut json = false;
    let mut saw_help = false;

    let mut i = 0;
    while i < rest.len() {
        let arg = &rest[i];
        if is_help_flag(arg) {
            saw_help = true;
            i += 1;
            continue;
        }
        if arg == "--json" {
            if json {
                return err_result("Duplicate option \"--json\".");
            }
            json = true;
            i += 1;
            continue;
        }

        let take_val =
            |flag: &str, rest: &[String], idx: &mut usize| -> Result<String, Box<CliParseResult>> {
                if let Some((_, v)) = rest[*idx].split_once('=') {
                    return Ok(v.to_string());
                }
                if *idx + 1 >= rest.len() {
                    return Err(Box::new(err_result(format!(
                        "Missing value for \"{flag}\"."
                    ))));
                }
                *idx += 1;
                Ok(rest[*idx].clone())
            };

        if arg == "--base" || arg.starts_with("--base=") {
            if base.is_some() {
                return err_result("Duplicate option \"--base\".");
            }
            let val = match take_val("--base", rest, &mut i) {
                Ok(v) => v,
                Err(e) => return *e,
            };
            if val.trim().is_empty() {
                return err_result("Option \"--base\" must not be blank.");
            }
            base = Some(val);
        } else if arg == "--test" || arg.starts_with("--test=") {
            if test.is_some() {
                return err_result("Duplicate option \"--test\".");
            }
            let val = match take_val("--test", rest, &mut i) {
                Ok(v) => v,
                Err(e) => return *e,
            };
            if val.trim().is_empty() {
                return err_result("Option \"--test\" must not be blank.");
            }
            test = Some(val);
        } else if arg == "--expect" || arg.starts_with("--expect=") {
            if expect.is_some() {
                return err_result("Duplicate option \"--expect\".");
            }
            let val = match take_val("--expect", rest, &mut i) {
                Ok(v) => v,
                Err(e) => return *e,
            };
            if val.trim().is_empty() {
                return err_result("Option \"--expect\" must not be blank.");
            }
            expect = Some(val);
        } else if arg == "--setup" || arg.starts_with("--setup=") {
            if setup.is_some() {
                return err_result("Duplicate option \"--setup\".");
            }
            let val = match take_val("--setup", rest, &mut i) {
                Ok(v) => v,
                Err(e) => return *e,
            };
            if val.trim().is_empty() {
                return err_result("Option \"--setup\" must not be blank.");
            }
            setup = Some(val);
        } else if arg == "--overlay" || arg.starts_with("--overlay=") {
            let val = match take_val("--overlay", rest, &mut i) {
                Ok(v) => v,
                Err(e) => return *e,
            };
            if val.trim().is_empty() {
                return err_result("Option \"--overlay\" must not be blank.");
            }
            overlay.push(val);
        } else if arg == "--timeout" || arg.starts_with("--timeout=") {
            if timeout_minutes.is_some() {
                return err_result("Duplicate option \"--timeout\".");
            }
            let val = match take_val("--timeout", rest, &mut i) {
                Ok(v) => v,
                Err(e) => return *e,
            };
            match val.trim().parse::<i64>() {
                Ok(n) if (1..=120).contains(&n) => timeout_minutes = Some(n),
                _ => {
                    return err_result(format!(
                        "Invalid \"--timeout\" value \"{}\": expected integer in 1..=120.",
                        sanitize_token(&val)
                    ));
                }
            }
        } else if arg.starts_with('-') {
            return unknown_flag_err(Some("prove"), arg);
        } else {
            return err_result(format!(
                "Unexpected operand \"{}\" for pdd-core prove.",
                sanitize_token(arg)
            ));
        }
        i += 1;
    }

    if saw_help {
        return help_result(render_subcommand_help("prove").unwrap(), Some("prove"));
    }

    if test.is_some() != expect.is_some() {
        return err_result("Bug-contrast mode requires both --test CMD and --expect TEXT.");
    }

    CliParseResult {
        exit_code: None,
        action: "dispatch".to_string(),
        command: Some("prove".to_string()),
        stdout: String::new(),
        stderr: String::new(),
        args: Some(ParsedArgs::Prove(ProveArgs {
            base,
            test,
            expect,
            overlay,
            setup,
            timeout_minutes: timeout_minutes.unwrap_or(10),
            json,
        })),
    }
}

// Prompt: prompts/cli/code-space-jit.prompt.md

use super::door::{build_relevant_setup, validate_setup, DoorSetup};
use super::sandbox::{prepare_door_command, resolve_door_sandbox, PreparedDoorCommand};
use pdd_core::code_jit::{reverse_sync::Outcome, *};
use reqwest::blocking::Client;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{self, File, TryLockError},
    io::{self, BufRead, BufReader, Read, Write},
    net::{SocketAddr, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
    sync::{mpsc, Mutex},
    thread,
    time::{Duration, Instant},
};
use tempfile::TempDir;

const MAX_WIRE_FRAME_BYTES: usize = 262_144;
const MAX_CLI_OUTPUT_BYTES: usize = 4 * 1024 * 1024;
const MAX_HTTP_RESPONSE_BYTES: usize = 4 * 1024 * 1024;
const MAX_ARTIFACT_BYTES: u64 = 64 * 1024 * 1024;
const DEFAULT_CLI_TIMEOUT: Duration = Duration::from_secs(30);
const DEFAULT_BUILD_TIMEOUT: Duration = Duration::from_secs(120);
const TEARDOWN_WAIT_BUDGET: Duration = Duration::from_millis(250);

pub(super) fn error(reason: &str) -> io::Error {
    io::Error::other(reason.to_owned())
}

fn strip_windows_verbatim(path: PathBuf) -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(s) = path.to_str() {
            if let Some(stripped) = s.strip_prefix(r"\\?\") {
                if !stripped.starts_with(r"UNC\") {
                    return PathBuf::from(stripped);
                }
            }
        }
    }
    path
}
pub fn validate_binding(binding: &Binding) -> io::Result<()> {
    validate(binding)
}

fn program_stem(arg: &str) -> String {
    Path::new(arg)
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy()
        .to_lowercase()
}

fn wrapper_command_name(arg: &str) -> Option<String> {
    let trimmed = arg.trim();
    if trimmed.is_empty() {
        return None;
    }
    let has_sep = trimmed.contains('/') || trimmed.contains('\\');
    if has_sep {
        let is_system_path = trimmed.starts_with("/usr/")
            || trimmed.starts_with("/bin/")
            || trimmed.starts_with("/sbin/")
            || trimmed.starts_with("/opt/");
        if !is_system_path {
            return None;
        }
    }
    let fname = Path::new(trimmed)
        .file_name()?
        .to_string_lossy()
        .to_lowercase();
    let base = fname.strip_suffix(".exe").unwrap_or(&fname);
    if matches!(
        base,
        "env" | "command" | "exec" | "nohup" | "time" | "nice" | "stdbuf" | "timeout"
    ) {
        Some(base.to_owned())
    } else {
        None
    }
}

fn is_shell_executable(arg: &str) -> bool {
    let fname = Path::new(arg.trim())
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .to_lowercase();
    let base = fname.strip_suffix(".exe").unwrap_or(&fname);
    matches!(base, "sh" | "bash" | "zsh" | "dash" | "ksh")
}

fn shell_script_has_indirect_launcher(script: &str) -> bool {
    let tokens: Vec<String> = script
        .split(|c: char| c.is_ascii_whitespace() || matches!(c, ';' | '&' | '|' | '(' | ')'))
        .filter(|t| !t.is_empty())
        .map(|t| t.trim_matches(|c| c == '\'' || c == '"').to_owned())
        .filter(|t| !t.is_empty())
        .collect();
    for i in 0..tokens.len() {
        let stem = program_stem(&tokens[i]);
        if matches!(stem.as_str(), "cargo" | "go" | "npm" | "gradle" | "gradlew")
            && tokens
                .get(i + 1..)
                .is_some_and(|rest| rest.iter().any(|s| s == "run" || s == "run-script"))
        {
            return true;
        }
    }
    false
}

fn is_indirect_launcher_slice(slice: &[String]) -> bool {
    let Some(first) = slice.first().filter(|s| !s.trim().is_empty()) else {
        return true;
    };
    let name = program_stem(first);
    if matches!(name.as_str(), "cargo" | "go" | "npm" | "gradle" | "gradlew")
        && slice
            .iter()
            .skip(1)
            .any(|s| s == "run" || s == "run-script")
    {
        return true;
    }
    if is_shell_executable(first) {
        let mut idx = 1;
        let mut saw_c = false;
        while idx < slice.len() {
            let arg = &slice[idx];
            if arg == "--" {
                idx += 1;
                break;
            }
            let is_short_opts = (arg.starts_with('-') || arg.starts_with('+'))
                && !arg.starts_with("--")
                && arg.len() > 1
                && arg[1..].chars().all(|c| c.is_ascii_alphabetic());
            if is_short_opts {
                let flags = &arg[1..];
                if arg.starts_with('-') && flags.contains('c') {
                    saw_c = true;
                }
                let takes_opt_arg = flags.contains('o') || flags.contains('O');
                idx += if takes_opt_arg { 2 } else { 1 };
                continue;
            }
            if arg.starts_with("--") {
                idx += 1;
                continue;
            }
            break;
        }
        if saw_c {
            if let Some(script) = slice.get(idx) {
                if shell_script_has_indirect_launcher(script) {
                    return true;
                }
            }
        }
    }
    false
}

fn parse_env_split_string(args: &[String], idx: usize) -> io::Result<Option<(String, usize)>> {
    let arg = &args[idx];
    if arg == "--split-string" {
        let Some(val) = args.get(idx + 1) else {
            return Err(error("indirect-start"));
        };
        return Ok(Some((val.clone(), idx + 2)));
    }
    if let Some(val) = arg.strip_prefix("--split-string=") {
        return Ok(Some((val.to_owned(), idx + 1)));
    }
    Ok(None)
}

fn unwrap_command_wrappers(args: &[String]) -> io::Result<usize> {
    let mut idx = 0usize;
    let mut steps = 0usize;
    while idx < args.len() && steps <= args.len() {
        steps += 1;
        let first = args[idx].trim();
        if first.is_empty() {
            return Err(error("indirect-start"));
        }
        let Some(wrapper) = wrapper_command_name(first) else {
            return Ok(idx);
        };
        match wrapper.as_str() {
            "env" => {
                idx += 1;
                while idx < args.len() {
                    let arg = &args[idx];
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if let Some((split_val, rest_start)) = parse_env_split_string(args, idx)? {
                        let mut expanded: Vec<String> = split_val
                            .split_ascii_whitespace()
                            .map(ToOwned::to_owned)
                            .collect();
                        expanded.extend_from_slice(&args[rest_start..]);
                        validate_start_tokens(&expanded)?;
                        return Ok(idx);
                    }
                    if arg.starts_with("--") {
                        if matches!(arg.as_str(), "--unset" | "--chdir" | "--argv0") {
                            if idx + 1 >= args.len() {
                                return Err(error("indirect-start"));
                            }
                            idx += 2;
                            continue;
                        }
                        if matches!(
                            arg.as_str(),
                            "--ignore-environment"
                                | "--null"
                                | "--debug"
                                | "--list-signal-handling"
                        ) || arg.starts_with("--unset=")
                            || arg.starts_with("--chdir=")
                            || arg.starts_with("--argv0=")
                            || arg.starts_with("--block-signal")
                            || arg.starts_with("--default-signal")
                            || arg.starts_with("--ignore-signal")
                        {
                            idx += 1;
                            continue;
                        }
                        return Err(error("indirect-start"));
                    }
                    if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                        let mut consumed_next = false;
                        let chars: Vec<char> = short.chars().collect();
                        let mut ci = 0;
                        while ci < chars.len() {
                            match chars[ci] {
                                'i' | '0' | 'v' => ci += 1,
                                'u' | 'C' | 'P' | 'a' => {
                                    // Remaining chars in the cluster are the flag's argument;
                                    // otherwise consume the next argv token.
                                    if ci + 1 == chars.len() {
                                        if idx + 1 >= args.len() {
                                            return Err(error("indirect-start"));
                                        }
                                        consumed_next = true;
                                    }
                                    break;
                                }
                                'S' => {
                                    let attached: String = chars[ci + 1..].iter().collect();
                                    let (split_val, rest_start) = if !attached.is_empty() {
                                        (attached, idx + 1)
                                    } else {
                                        let Some(next_val) = args.get(idx + 1) else {
                                            return Err(error("indirect-start"));
                                        };
                                        (next_val.clone(), idx + 2)
                                    };
                                    let mut expanded: Vec<String> = split_val
                                        .split_ascii_whitespace()
                                        .map(ToOwned::to_owned)
                                        .collect();
                                    expanded.extend_from_slice(&args[rest_start..]);
                                    validate_start_tokens(&expanded)?;
                                    return Ok(idx);
                                }
                                _ => return Err(error("indirect-start")),
                            }
                        }
                        idx += if consumed_next { 2 } else { 1 };
                        continue;
                    }
                    if let Some((k, _)) = arg.split_once('=') {
                        if !k.is_empty() {
                            idx += 1;
                            continue;
                        }
                    }
                    break;
                }
            }
            "command" => {
                idx += 1;
                while idx < args.len() {
                    let arg = &args[idx];
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                        if short.chars().all(|c| matches!(c, 'p' | 'v' | 'V')) {
                            idx += 1;
                            continue;
                        }
                        return Err(error("indirect-start"));
                    }
                    break;
                }
            }
            "exec" => {
                idx += 1;
                while idx < args.len() {
                    let arg = &args[idx];
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                        let chars: Vec<char> = short.chars().collect();
                        let mut consumed_next = false;
                        for (ci, &ch) in chars.iter().enumerate() {
                            match ch {
                                'c' | 'l' => {}
                                'a' => {
                                    if ci + 1 == chars.len() {
                                        if idx + 1 >= args.len() {
                                            return Err(error("indirect-start"));
                                        }
                                        consumed_next = true;
                                    }
                                    break;
                                }
                                _ => return Err(error("indirect-start")),
                            }
                        }
                        idx += if consumed_next { 2 } else { 1 };
                        continue;
                    }
                    break;
                }
            }
            "nohup" => {
                idx += 1;
                if args.get(idx).map(String::as_str) == Some("--") {
                    idx += 1;
                } else if args.get(idx).is_some_and(|a| a.starts_with('-')) {
                    return Err(error("indirect-start"));
                }
            }
            "time" => {
                idx += 1;
                while idx < args.len() {
                    let arg = &args[idx];
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if arg.starts_with("--") {
                        if matches!(arg.as_str(), "--format" | "--output") {
                            if idx + 1 >= args.len() {
                                return Err(error("indirect-start"));
                            }
                            idx += 2;
                            continue;
                        }
                        if matches!(
                            arg.as_str(),
                            "--portability" | "--verbose" | "--append" | "--quiet"
                        ) || arg.starts_with("--format=")
                            || arg.starts_with("--output=")
                        {
                            idx += 1;
                            continue;
                        }
                        return Err(error("indirect-start"));
                    }
                    if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                        let chars: Vec<char> = short.chars().collect();
                        let mut consumed_next = false;
                        for (ci, &ch) in chars.iter().enumerate() {
                            match ch {
                                'p' | 'v' | 'a' | 'q' => {}
                                'f' | 'o' => {
                                    if ci + 1 == chars.len() {
                                        if idx + 1 >= args.len() {
                                            return Err(error("indirect-start"));
                                        }
                                        consumed_next = true;
                                    }
                                    break;
                                }
                                _ => return Err(error("indirect-start")),
                            }
                        }
                        idx += if consumed_next { 2 } else { 1 };
                        continue;
                    }
                    break;
                }
            }
            "nice" => {
                idx += 1;
                while idx < args.len() {
                    let arg = &args[idx];
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if arg == "--adjustment" {
                        if idx + 1 >= args.len() {
                            return Err(error("indirect-start"));
                        }
                        idx += 2;
                        continue;
                    }
                    if arg.starts_with("--adjustment=") {
                        idx += 1;
                        continue;
                    }
                    if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                        if short == "n" {
                            if idx + 1 >= args.len() {
                                return Err(error("indirect-start"));
                            }
                            idx += 2;
                            continue;
                        }
                        if short.starts_with('n')
                            || short.chars().all(|c| c.is_ascii_digit())
                            || (short.starts_with('+')
                                && short[1..].chars().all(|c| c.is_ascii_digit()))
                        {
                            idx += 1;
                            continue;
                        }
                        return Err(error("indirect-start"));
                    }
                    break;
                }
            }
            "stdbuf" => {
                idx += 1;
                while idx < args.len() {
                    let arg = &args[idx];
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(arg.as_str(), "--input" | "--output" | "--error") {
                        if idx + 1 >= args.len() {
                            return Err(error("indirect-start"));
                        }
                        idx += 2;
                        continue;
                    }
                    if arg.starts_with("--input=")
                        || arg.starts_with("--output=")
                        || arg.starts_with("--error=")
                    {
                        idx += 1;
                        continue;
                    }
                    if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                        let chars: Vec<char> = short.chars().collect();
                        if matches!(chars[0], 'i' | 'o' | 'e') {
                            if chars.len() == 1 {
                                if idx + 1 >= args.len() {
                                    return Err(error("indirect-start"));
                                }
                                idx += 2;
                            } else {
                                idx += 1;
                            }
                            continue;
                        }
                        return Err(error("indirect-start"));
                    }
                    break;
                }
            }
            "timeout" => {
                idx += 1;
                while idx < args.len() {
                    let arg = &args[idx];
                    if arg == "--" {
                        idx += 1;
                        break;
                    }
                    if matches!(arg.as_str(), "--kill-after" | "--signal") {
                        if idx + 1 >= args.len() {
                            return Err(error("indirect-start"));
                        }
                        idx += 2;
                        continue;
                    }
                    if matches!(
                        arg.as_str(),
                        "--preserve-status" | "--foreground" | "--verbose"
                    ) || arg.starts_with("--kill-after=")
                        || arg.starts_with("--signal=")
                    {
                        idx += 1;
                        continue;
                    }
                    if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                        let chars: Vec<char> = short.chars().collect();
                        let mut consumed_next = false;
                        for (ci, &ch) in chars.iter().enumerate() {
                            match ch {
                                'v' => {}
                                'k' | 's' => {
                                    if ci + 1 == chars.len() {
                                        if idx + 1 >= args.len() {
                                            return Err(error("indirect-start"));
                                        }
                                        consumed_next = true;
                                    }
                                    break;
                                }
                                _ => return Err(error("indirect-start")),
                            }
                        }
                        idx += if consumed_next { 2 } else { 1 };
                        continue;
                    }
                    break;
                }
                // Skip duration argument
                if idx >= args.len() {
                    return Err(error("indirect-start"));
                }
                idx += 1;
            }
            _ => return Ok(idx),
        }
    }
    Err(error("indirect-start"))
}

fn validate_start_tokens(args: &[String]) -> io::Result<()> {
    if args.first().is_none_or(|s| s.trim().is_empty()) {
        return Err(error("missing-binding"));
    }
    let effective_idx = unwrap_command_wrappers(args)?;
    if effective_idx >= args.len() {
        return Err(error("indirect-start"));
    }
    if is_indirect_launcher_slice(&args[effective_idx..]) {
        return Err(error("indirect-start"));
    }
    Ok(())
}

fn validate(binding: &Binding) -> io::Result<()> {
    match binding.kind.as_str() {
        "cli" | "http" | "door" | "mcp" => {}
        "page" => return Err(error("reserved-page")),
        _ => return Err(error("unsupported-boundary")),
    }
    validate_start_tokens(&binding.start)
}

#[derive(Debug, serde::Serialize)]
pub struct Plan {
    pub execute: bool,
    pub commands: Vec<Vec<String>>,
    pub fast_path: bool,
    pub reason: Option<String>,
    pub lifetime: &'static str,
    pub transport: &'static str,
    pub network: bool,
    pub server_flag: bool,
    pub plugin: bool,
    pub ai_calls: u32,
    pub probe: Option<&'static str>,
    pub restart_on: &'static [&'static str],
    pub hooks: &'static [&'static str],
    pub protocol: Option<&'static str>,
    pub pool: Option<&'static str>,
}

/// Plans local boundary dispatch for `cli`, `http`, `mcp`, and `door` bindings.
/// Live `pdd.door.v2` `door_check` protocol exchanges, multi-database routing,
/// fixed-clock enforcement, and recording execute through `DoorPool::door_check`
/// and `DoorPool::run_case`.
pub fn plan_execute_real_dispatch(
    states: &[State],
    binding: &Binding,
    warm: bool,
    shell: bool,
) -> Plan {
    let (lifetime, transport) = match binding.kind.as_str() {
        "cli" => ("turn", if shell { "tty" } else { "pipe" }),
        "http" => ("session", "http"),
        "mcp" => ("session", "JSON-RPC"),
        "door" => ("session", "NDJSON"),
        _ => ("", ""),
    };
    let reason = validate(binding).err().map(|e| e.to_string()).or_else(|| {
        (states.is_empty()
            || states
                .iter()
                .any(|s| !matches!(s, State::Ready | State::DeclaredUnowned)))
        .then(|| "not-ready".into())
    });
    let mut commands = vec![];
    if reason.is_none() {
        if !warm && !binding.build.is_empty() {
            commands.push(binding.build.clone())
        }
        commands.push(binding.start.clone())
    }
    Plan {
        execute: reason.is_none(),
        fast_path: reason.is_none() && states.iter().all(|s| *s == State::Ready),
        probe: (transport == "http").then_some("ready"),
        restart_on: if transport == "http" {
            &["story", "code"]
        } else {
            &[]
        },
        hooks: if transport == "http" {
            &["state.load", "state.dump"]
        } else {
            &[]
        },
        protocol: (transport == "NDJSON").then_some("pdd.door.v2"),
        pool: (transport == "NDJSON").then_some("DoorPool"),
        reason,
        commands,
        lifetime,
        transport,
        network: false,
        server_flag: false,
        plugin: false,
        ai_calls: 0,
    }
}

/// Required units are pinned by the host after discovery. Every use reopens local
/// grants and checks the on-disk bytes, including for already running processes.
#[derive(Clone, Debug)]
pub struct Required {
    pub stem: String,
    pub snapshot: Snapshot,
    pub policy: Policy,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    Verified,
    Stories,
    Unowned,
    Development,
}
/// A workspace, with a door's setup if it has one. The build needs the setup too, because a
/// compiled language can only swap modules there.
pub struct Opening {
    workspace: Workspace,
    setup: Option<DoorSetup>,
}
impl From<Workspace> for Opening {
    fn from(workspace: Workspace) -> Self {
        Self {
            workspace,
            setup: None,
        }
    }
}
impl From<(Workspace, DoorSetup)> for Opening {
    fn from((workspace, setup): (Workspace, DoorSetup)) -> Self {
        Self {
            workspace,
            setup: Some(setup),
        }
    }
}
struct HandoffExec {
    worktree: PathBuf,
    cwd: PathBuf,
    binding: Binding,
    file_hashes: BTreeMap<String, String>,
}

pub struct Executor {
    workspace: Option<Workspace>,
    handoff: Option<HandoffExec>,
    setup: Option<DoorSetup>,
    units: Vec<Required>,
    usage: Use,
    env: BTreeMap<String, String>,
    scratch: TempDir,
    artifact: Option<String>,
}
impl Executor {
    pub fn verified(opening: impl Into<Opening>, units: Vec<Required>) -> io::Result<Self> {
        Self::open_with_timeout(opening.into(), units, Use::Verified, DEFAULT_BUILD_TIMEOUT)
    }
    pub fn verified_with_build_timeout(
        opening: impl Into<Opening>,
        units: Vec<Required>,
        build_timeout: Duration,
    ) -> io::Result<Self> {
        Self::open_with_timeout(opening.into(), units, Use::Verified, build_timeout)
    }
    pub fn stories(opening: impl Into<Opening>, unit: Required) -> io::Result<Self> {
        Self::open(opening.into(), vec![unit], Use::Stories)
    }
    pub fn unowned(opening: impl Into<Opening>, unit: Required) -> io::Result<Self> {
        Self::open(opening.into(), vec![unit], Use::Unowned)
    }
    pub fn development(
        opening: impl Into<Opening>,
        unit: Required,
        outcome: &Outcome,
    ) -> io::Result<Self> {
        let opening = opening.into();
        let workspace = &opening.workspace;
        if workspace.history(&unit.stem)?.as_ref() != Some(&outcome.snapshot)
            || outcome.snapshot.unit != unit.stem
            || !outcome.development_allowed(&unit.snapshot.code_revision())
        {
            return Err(error("permission"));
        }
        Self::open(opening, vec![unit], Use::Development)
    }
    fn open(opening: Opening, units: Vec<Required>, usage: Use) -> io::Result<Self> {
        Self::open_with_timeout(opening, units, usage, DEFAULT_BUILD_TIMEOUT)
    }
    fn open_with_timeout(
        opening: Opening,
        units: Vec<Required>,
        usage: Use,
        build_timeout: Duration,
    ) -> io::Result<Self> {
        let Opening { workspace, setup } = opening;
        let first = units.first().ok_or_else(|| error("missing-binding"))?;
        let binding = workspace.binding(&first.stem)?;
        validate(binding)?;
        if let Some(setup) = &setup {
            if binding.kind != "door" {
                return Err(error("wrong-boundary"));
            }
            validate_setup(setup, None)?;
        }
        let scratch = tempfile::tempdir()?;
        let canon_scratch = strip_windows_verbatim(
            fs::canonicalize(scratch.path()).unwrap_or_else(|_| scratch.path().to_path_buf()),
        );
        let ambient = binding
            .env
            .iter()
            .filter_map(|k| std::env::var(k).ok().map(|v| (k.clone(), v)))
            .collect();
        let mut env = try_environment(&binding.env, &ambient, &canon_scratch);
        if let Some(setup) = &setup {
            let path = canon_scratch.join("door-setup.json");
            fs::write(&path, serde_json::to_vec(setup)?)?;
            env.insert("PDD_DOOR_SETUP".into(), path.to_string_lossy().into_owned());
        }
        let mut host = Self {
            artifact: None,
            workspace: Some(workspace),
            handoff: None,
            setup,
            units,
            usage,
            env,
            scratch,
        };
        host.check()?;
        host.artifact = host.build_with_timeout(build_timeout)?;
        host.check()?;
        Ok(host)
    }
    /// Construct a shared-Host `Executor` directly from a validated `RealCodeUnit`
    /// handed off by PDD's tracker (used by `pdd __pdd-host-exec-real` / `executeReal`).
    /// Re-verifies every pinned SHA-256 in `unit.file_hashes` inside `worktree` on creation
    /// and before every launch.
    pub fn from_handoff(worktree: &Path, unit: &crate::bridge::RealCodeUnit) -> io::Result<Self> {
        let canon_worktree = strip_windows_verbatim(fs::canonicalize(worktree)?);
        if !canon_worktree.is_dir() {
            return Err(error("permission"));
        }
        let canon_cwd = strip_windows_verbatim(fs::canonicalize(&unit.cwd)?);
        if !canon_cwd.is_dir() || !canon_cwd.starts_with(&canon_worktree) {
            return Err(error("permission"));
        }
        let binding = Binding {
            kind: unit.kind.clone(),
            build: Vec::new(),
            start: unit.program.clone(),
            env: unit.env.keys().cloned().collect(),
        };
        validate(&binding)?;
        if let Some(setup) = &unit.setup {
            if binding.kind != "door" {
                return Err(error("wrong-boundary"));
            }
            validate_setup(setup, None)?;
        }
        let scratch = tempfile::tempdir()?;
        let canon_scratch = strip_windows_verbatim(
            fs::canonicalize(scratch.path()).unwrap_or_else(|_| scratch.path().to_path_buf()),
        );
        let mut env = try_environment(&binding.env, &unit.env, &canon_scratch);
        if let Some(setup) = &unit.setup {
            let path = canon_scratch.join("door-setup.json");
            fs::write(&path, serde_json::to_vec(setup)?)?;
            env.insert("PDD_DOOR_SETUP".into(), path.to_string_lossy().into_owned());
        }
        let usage = match unit.state.as_str() {
            "declared-unowned" => Use::Unowned,
            "unverified" => Use::Development,
            _ => Use::Verified,
        };
        let host = Self {
            workspace: None,
            handoff: Some(HandoffExec {
                worktree: canon_worktree,
                cwd: canon_cwd,
                binding,
                file_hashes: unit.file_hashes.clone(),
            }),
            setup: unit.setup.clone(),
            units: Vec::new(),
            usage,
            env,
            scratch,
            artifact: None,
        };
        host.check()?;
        Ok(host)
    }
    pub fn setup(&self) -> Option<&DoorSetup> {
        self.setup.as_ref()
    }
    pub(super) fn update_runtime_setup(&mut self, setup: &DoorSetup) -> io::Result<()> {
        let canon_scratch = strip_windows_verbatim(
            fs::canonicalize(self.scratch.path())
                .unwrap_or_else(|_| self.scratch.path().to_path_buf()),
        );
        let path = canon_scratch.join("door-setup.json");
        fs::write(&path, serde_json::to_vec(setup)?)?;
        self.env
            .insert("PDD_DOOR_SETUP".into(), path.to_string_lossy().into_owned());
        self.setup = Some(setup.clone());
        Ok(())
    }
    pub(super) fn has_build(&self) -> bool {
        !self.binding().build.is_empty()
    }
    pub(super) fn is_bundled_door(&self) -> bool {
        self.bundled_door_script().is_some()
            || is_rust_door_binary(
                &self.binding().kind,
                &self.binding().build,
                &self.binding().start,
            )
            || is_go_door_binary(
                &self.binding().kind,
                &self.binding().build,
                &self.binding().start,
            )
            || is_java_door_jar(
                &self.binding().kind,
                &self.binding().build,
                &self.binding().start,
            )
            || is_csharp_door_binary(
                &self.binding().kind,
                &self.binding().build,
                &self.binding().start,
            )
            || is_cpp_door_binary(
                &self.binding().kind,
                &self.binding().build,
                &self.binding().start,
            )
    }
    pub fn usage(&self) -> Use {
        self.usage
    }
    pub fn fast_path(&self) -> bool {
        self.usage == Use::Verified
    }
    pub(super) fn check(&self) -> io::Result<()> {
        if let Some(h) = &self.handoff {
            for (rel, expected) in &h.file_hashes {
                if rel.is_empty()
                    || rel.contains('\0')
                    || Path::new(rel).is_absolute()
                    || rel.split(['/', '\\']).any(|seg| seg == "..")
                {
                    return Err(error("door-hash-mismatch"));
                }
                let canon = fs::canonicalize(h.worktree.join(rel))
                    .map(strip_windows_verbatim)
                    .map_err(|_| error("door-hash-mismatch"))?;
                if !canon.starts_with(&h.worktree) || canon == h.worktree {
                    return Err(error("door-hash-mismatch"));
                }
                let actual =
                    artifact_digest_for_path(&canon).map_err(|_| error("door-hash-mismatch"))?;
                if !actual.eq_ignore_ascii_case(expected) {
                    return Err(error("door-hash-mismatch"));
                }
            }
            return Ok(());
        }
        let workspace = self
            .workspace
            .as_ref()
            .ok_or_else(|| error("missing-binding"))?;
        for unit in &self.units {
            let now = &unit.snapshot;
            let trust = workspace.workspace_trust(&unit.stem, now)?;
            if matches!(trust.route, Route::Interpreter | Route::Blocked)
                || !now.current(workspace.root())
            {
                return Err(error("permission"));
            }
            if self.usage == Use::Development
                && workspace
                    .history(&unit.stem)?
                    .is_none_or(|h| h.code != now.code_revision() || h.prompt != now.prompt_hash)
            {
                return Err(error("obsolete"));
            }
            let receipt = trust.receipt.as_ref();
            let decision = classify_code_unit_freshness(
                receipt.map(Receipt::baseline),
                Ok(now),
                receipt,
                unit.policy,
            );
            let allowed = match self.usage {
                Use::Verified => decision.state == State::Ready && trust.route == Route::Local,
                Use::Unowned => decision.state == State::DeclaredUnowned,
                Use::Stories | Use::Development => {
                    now.unit().has_owner()
                        && !now.unit().owned().is_empty()
                        && !unit.policy.interpret_only
                        && !unit.policy.private_newer
                        && !matches!(decision.state, State::Stale | State::Conflict)
                }
            };
            if !allowed {
                return Err(error(decision.reason));
            }
        }
        Ok(())
    }
    fn binding(&self) -> &Binding {
        if let Some(h) = &self.handoff {
            return &h.binding;
        }
        self.workspace
            .as_ref()
            .unwrap()
            .binding(&self.units[0].stem)
            .unwrap()
    }
    // Resolve the script or jar against the checkout before switching to scratch.
    fn artifact_index(&self) -> Option<usize> {
        artifact_index_for(&self.binding().start)
    }
    fn bundled_door_script(&self) -> Option<(usize, BundledDoorKind)> {
        bundled_door_script_index_for(&self.binding().kind, &self.binding().start)
    }
    /// For `door` bindings invoking `door-v2-js.mjs <target>` or `door-v2-py.py [target]`,
    /// locate the target module/project arg so `start()` enforces canonical workspace
    /// containment and `command()` passes the authoritative `--root <canonical_workspace_root>`.
    fn door_target_index(&self) -> Option<usize> {
        door_target_index_for(&self.binding().kind, &self.binding().start)
    }
    fn artifact_path(&self) -> Option<PathBuf> {
        let base = self
            .handoff
            .as_ref()
            .map(|h| h.cwd.as_path())
            .or_else(|| self.workspace.as_ref().map(|w| w.root()))?;
        self.artifact_index()
            .map(|i| base.join(&self.binding().start[i]))
    }
    fn artifact_digest(&self) -> io::Result<Option<String>> {
        let Some(path) = self.artifact_path() else {
            return Ok(None);
        };
        artifact_digest_for_path(&path).map(Some)
    }
    fn command(&self, args: &[String], build: bool) -> Command {
        let custom_path = self
            .binding()
            .env
            .iter()
            .any(|k| k == "PATH")
            .then(|| self.env.get("PATH").map(String::as_str))
            .flatten();
        if let Some(h) = &self.handoff {
            let exe_path = Path::new(&args[0]);
            let resolved_exe = if exe_path.components().count() > 1 {
                if exe_path.is_absolute() {
                    exe_path.to_path_buf()
                } else {
                    h.cwd.join(exe_path)
                }
            } else {
                resolve_bare_executable_in_path(&args[0], custom_path)
                    .unwrap_or_else(|| exe_path.to_path_buf())
            };
            let mut cmd = Command::new(resolved_exe);
            let artifact_idx = self.artifact_index();
            let bundled_door = self.bundled_door_script();
            let (has_existing_root, handoff_target_idx) =
                if let Some((script_idx, door_kind)) = bundled_door {
                    let next_is_root = args
                        .get(script_idx + 1)
                        .is_some_and(|a| a == "--root" || a.starts_with("--root="));
                    let target_idx = if next_is_root {
                        parse_handoff_bundled_door_target(door_kind, script_idx, args, &h.worktree)
                            .ok()
                            .flatten()
                    } else {
                        parse_bundled_door_launch_target(door_kind, script_idx, args)
                            .ok()
                            .flatten()
                    };
                    (next_is_root, target_idx)
                } else {
                    (false, None)
                };
            let bundled_door_idx = bundled_door.map(|(i, _)| i);
            for (i, arg) in args.iter().enumerate().skip(1) {
                if !build && (artifact_idx == Some(i) || handoff_target_idx == Some(i)) {
                    let p = Path::new(arg);
                    if p.is_absolute() {
                        cmd.arg(p);
                    } else {
                        cmd.arg(h.cwd.join(p));
                    }
                } else {
                    cmd.arg(arg);
                }
                if !build && bundled_door_idx == Some(i) && !has_existing_root {
                    cmd.arg("--root").arg(&h.worktree);
                }
            }
            cmd.env_clear().envs(&self.env).current_dir(if build {
                h.worktree.as_path()
            } else {
                self.scratch.path()
            });
            return cmd;
        }
        let workspace = self.workspace.as_ref().unwrap();
        let path = Path::new(&args[0]);
        let mut cmd = Command::new(if path.components().count() > 1 {
            workspace.root().join(path)
        } else {
            resolve_bare_executable_in_path(&args[0], custom_path)
                .unwrap_or_else(|| path.to_owned())
        });
        let artifact_idx = self.artifact_index();
        let bundled_door_idx = self.bundled_door_script().map(|(i, _)| i);
        let door_target_idx = self.door_target_index();
        let authoritative_root = if !build && bundled_door_idx.is_some() {
            fs::canonicalize(workspace.root())
                .ok()
                .map(strip_windows_verbatim)
                .or_else(|| Some(workspace.root().to_path_buf()))
        } else {
            None
        };
        for (i, arg) in args.iter().enumerate().skip(1) {
            if !build && (artifact_idx == Some(i) || door_target_idx == Some(i)) {
                cmd.arg(workspace.root().join(arg));
            } else {
                cmd.arg(arg);
            }
            if !build && bundled_door_idx == Some(i) {
                if let Some(root) = &authoritative_root {
                    cmd.arg("--root").arg(root);
                }
            }
        }
        cmd.env_clear().envs(&self.env).current_dir(if build {
            workspace.root()
        } else {
            self.scratch.path()
        });
        cmd
    }
    pub fn build_with_timeout(&self, timeout: Duration) -> io::Result<Option<String>> {
        let build = &self.binding().build;
        if build.is_empty() {
            return self.artifact_digest();
        }
        let workspace = self
            .workspace
            .as_ref()
            .ok_or_else(|| error("missing-binding"))?;
        let deadline = Instant::now() + timeout;
        let first = &self.units[0];
        let dir = workspace.build_dir(&first.stem);
        fs::create_dir_all(&dir)?;
        let lock = File::options()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(dir.join("lock"))?;
        loop {
            match lock.try_lock() {
                Ok(()) => break,
                Err(TryLockError::WouldBlock) => {
                    if Instant::now() >= deadline {
                        return Err(error("build-timeout"));
                    }
                    thread::sleep(Duration::from_millis(10));
                }
                Err(TryLockError::Error(err)) => return Err(err),
            }
        }
        struct BuildLock(File);
        impl Drop for BuildLock {
            fn drop(&mut self) {
                let _ = self.0.unlock();
            }
        }
        let _build_lock = BuildLock(lock);
        self.check()?;
        let proofs: Vec<_> = self
            .units
            .iter()
            .map(|unit| (&unit.stem, &unit.snapshot.proof_hash))
            .collect();
        // The proof hash does not cover the setup. The time and the record change nothing in a build.
        let build_setup = self.setup.as_ref().map(build_relevant_setup);
        let marker = dir.join("build.json");
        if let Ok(bytes) = fs::read(&marker) {
            if let Ok(artifact) = self.artifact_digest() {
                if serde_json::to_vec(&(&proofs, &build_setup, &artifact))? == bytes {
                    return Ok(artifact);
                }
            }
        }
        fs::write(&marker, "")?;
        let mut cmd = self.command(build, true);
        cmd.stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let mut proc = Process::spawn(&mut cmd)?;
        let status = loop {
            if proc.has_exited()? {
                // Terminate any stray background descendants in the build process group
                // BEFORE reaping the group leader so no helper survives build completion.
                proc.kill_process_group();
                break proc.reap_exited()?;
            }
            if Instant::now() >= deadline {
                drop(proc);
                return Err(error("build-timeout"));
            }
            thread::sleep(Duration::from_millis(10));
        };
        if !status.success() {
            return Err(error("build-failed"));
        }
        self.check()?;
        let artifact = self.artifact_digest()?;
        fs::write(
            marker,
            serde_json::to_vec(&(&proofs, &build_setup, &artifact))?,
        )?;
        Ok(artifact)
    }
    fn start(&self, kind: &str) -> io::Result<Command> {
        self.check()?;
        if self.handoff.is_none() && self.artifact_digest()? != self.artifact {
            return Err(error("artifact-changed"));
        }
        if self.binding().kind != kind {
            return Err(error("wrong-boundary"));
        }
        if let Some(h) = &self.handoff {
            if let Some((script_idx, door_kind)) = self.bundled_door_script() {
                let next_is_root = h
                    .binding
                    .start
                    .get(script_idx + 1)
                    .is_some_and(|a| a == "--root" || a.starts_with("--root="));
                let target_idx = if next_is_root {
                    parse_handoff_bundled_door_target(
                        door_kind,
                        script_idx,
                        &h.binding.start,
                        &h.worktree,
                    )?
                } else {
                    parse_bundled_door_launch_target(door_kind, script_idx, &h.binding.start)?
                };
                if let Some(target_idx) = target_idx {
                    let raw_target = &h.binding.start[target_idx];
                    if raw_target.contains('\0')
                        || raw_target.split(['/', '\\']).any(|seg| seg == "..")
                    {
                        return Err(error("permission"));
                    }
                    let target_path = Path::new(raw_target);
                    let lexical = if target_path.is_absolute() {
                        target_path.to_path_buf()
                    } else {
                        h.cwd.join(target_path)
                    };
                    let target = strip_windows_verbatim(fs::canonicalize(&lexical)?);
                    if !target.starts_with(&h.worktree)
                        || (door_kind == BundledDoorKind::Js && target == h.worktree)
                    {
                        return Err(error("permission"));
                    }
                }
            }
            return Ok(self.command(&h.binding.start, false));
        }
        let workspace = self.workspace.as_ref().unwrap();
        if let Some((script_idx, door_kind)) = self.bundled_door_script() {
            let target_idx =
                parse_bundled_door_launch_target(door_kind, script_idx, &self.binding().start)?;
            if let Some(target_idx) = target_idx {
                let raw_target = &self.binding().start[target_idx];
                if raw_target.contains('\0') || raw_target.split(['/', '\\']).any(|seg| seg == "..")
                {
                    return Err(error("permission"));
                }
                let root = fs::canonicalize(workspace.root())?;
                let target = fs::canonicalize(workspace.root().join(raw_target))?;
                if !target.starts_with(&root)
                    || (door_kind == BundledDoorKind::Js && target == root)
                {
                    return Err(error("permission"));
                }
            }
        }
        Ok(self.command(&self.binding().start, false))
    }
    /// Prepare a `DoorPool` guest command wrapped in real OS-enforced sandboxing
    /// (macOS Seatbelt / Linux Landlock + seccomp-BPF / trusted bwrap / Windows Job Object)
    /// plus Node `--permission` defense-in-depth for JavaScript/TypeScript doors.
    fn start_door(&self) -> io::Result<PreparedDoorCommand> {
        self.check()?;
        if self.handoff.is_none() && self.artifact_digest()? != self.artifact {
            return Err(error("artifact-changed"));
        }
        if self.binding().kind != "door" {
            return Err(error("wrong-boundary"));
        }
        let custom_path = self
            .binding()
            .env
            .iter()
            .any(|k| k == "PATH")
            .then(|| self.env.get("PATH").map(String::as_str))
            .flatten();
        let canon_scratch = strip_windows_verbatim(
            fs::canonicalize(self.scratch.path())
                .unwrap_or_else(|_| self.scratch.path().to_path_buf()),
        );
        let args = &self.binding().start;
        let artifact_idx = self.artifact_index();
        let bundled_door = self.bundled_door_script();
        let bundled_door_idx = bundled_door.map(|(i, _)| i);

        let (canon_worktree, base_dir, resolved_exe, has_existing_root, target_idx) =
            if let Some(h) = &self.handoff {
                let (next_is_root, target_idx) = if let Some((script_idx, door_kind)) = bundled_door
                {
                    let next_is_root = args
                        .get(script_idx + 1)
                        .is_some_and(|a| a == "--root" || a.starts_with("--root="));
                    let target_idx = if next_is_root {
                        parse_handoff_bundled_door_target(door_kind, script_idx, args, &h.worktree)?
                    } else {
                        parse_bundled_door_launch_target(door_kind, script_idx, args)?
                    };
                    if let Some(t_idx) = target_idx {
                        let raw_target = &args[t_idx];
                        if raw_target.contains('\0')
                            || raw_target.split(['/', '\\']).any(|seg| seg == "..")
                        {
                            return Err(error("permission"));
                        }
                        let target_path = Path::new(raw_target);
                        let lexical = if target_path.is_absolute() {
                            target_path.to_path_buf()
                        } else {
                            h.cwd.join(target_path)
                        };
                        let target = strip_windows_verbatim(fs::canonicalize(&lexical)?);
                        if !target.starts_with(&h.worktree)
                            || (door_kind == BundledDoorKind::Js && target == h.worktree)
                        {
                            return Err(error("permission"));
                        }
                    }
                    (next_is_root, target_idx)
                } else {
                    (false, None)
                };
                let exe_path = Path::new(&args[0]);
                let resolved_exe = if exe_path.components().count() > 1 {
                    let raw = if exe_path.is_absolute() {
                        exe_path.to_path_buf()
                    } else {
                        h.cwd.join(exe_path)
                    };
                    strip_windows_verbatim(fs::canonicalize(&raw).unwrap_or(raw))
                } else {
                    resolve_bare_executable_in_path(&args[0], custom_path)
                        .unwrap_or_else(|| exe_path.to_path_buf())
                };
                (
                    h.worktree.clone(),
                    h.cwd.clone(),
                    resolved_exe,
                    next_is_root,
                    target_idx,
                )
            } else {
                let workspace = self.workspace.as_ref().unwrap();
                let canon_root = strip_windows_verbatim(
                    fs::canonicalize(workspace.root())
                        .unwrap_or_else(|_| workspace.root().to_path_buf()),
                );
                let target_idx = if let Some((script_idx, door_kind)) = bundled_door {
                    let target_idx = parse_bundled_door_launch_target(door_kind, script_idx, args)?;
                    if let Some(t_idx) = target_idx {
                        let raw_target = &args[t_idx];
                        if raw_target.contains('\0')
                            || raw_target.split(['/', '\\']).any(|seg| seg == "..")
                        {
                            return Err(error("permission"));
                        }
                        let target = strip_windows_verbatim(fs::canonicalize(
                            workspace.root().join(raw_target),
                        )?);
                        if !target.starts_with(&canon_root)
                            || (door_kind == BundledDoorKind::Js && target == canon_root)
                        {
                            return Err(error("permission"));
                        }
                    }
                    target_idx
                } else {
                    self.door_target_index()
                };
                let exe_path = Path::new(&args[0]);
                let resolved_exe = if exe_path.components().count() > 1 {
                    let raw = canon_root.join(exe_path);
                    strip_windows_verbatim(fs::canonicalize(&raw).unwrap_or(raw))
                } else {
                    resolve_bare_executable_in_path(&args[0], custom_path)
                        .unwrap_or_else(|| exe_path.to_path_buf())
                };
                (
                    canon_root.clone(),
                    canon_root,
                    resolved_exe,
                    false,
                    target_idx,
                )
            };

        let mut extra_ro_files: Vec<PathBuf> = Vec::new();
        let mut final_args: Vec<String> = Vec::with_capacity(args.len() + 8);
        for (i, arg) in args.iter().enumerate().skip(1) {
            if artifact_idx == Some(i) || target_idx == Some(i) {
                let p = Path::new(arg);
                let joined = if p.is_absolute() {
                    p.to_path_buf()
                } else {
                    base_dir.join(p)
                };
                let resolved = strip_windows_verbatim(fs::canonicalize(&joined).unwrap_or(joined));
                if resolved.is_file() && !resolved.starts_with(&canon_worktree) {
                    extra_ro_files.push(resolved.clone());
                }
                final_args.push(resolved.to_string_lossy().into_owned());
            } else {
                final_args.push(arg.clone());
            }
            if bundled_door_idx == Some(i) && !has_existing_root {
                final_args.push("--root".into());
                final_args.push(canon_worktree.to_string_lossy().into_owned());
            }
        }

        #[cfg(target_os = "macos")]
        let resolved_exe = resolve_macos_java_stub(resolved_exe);

        // If the Door target executable is a shebang script (e.g. `#!/usr/bin/env python3`
        // or `#!/usr/bin/env node`), resolve its interpreter in the Host so the OS sandbox
        // executes the real runtime binary directly (avoiding macOS `/usr/bin/env` / `xcrun`
        // stub indirection and ensuring `#!/usr/bin/env node` also gets `--permission`).
        let (resolved_exe, mut final_args) =
            unwrap_door_shebang(resolved_exe, final_args, custom_path);

        #[cfg(target_os = "macos")]
        let resolved_exe = resolve_macos_java_stub(resolved_exe);

        // Defense-in-depth for Node.js doors on all platforms (macOS, Linux, Windows):
        // enable Node `--permission` restricting reads to the canonical worktree, scratch dir,
        // and bundled runner file, restricting writes strictly to the per-case scratch dir,
        // and refusing child_process / worker_threads / native addons inside Node itself.
        let exe_stem = resolved_exe
            .file_stem()
            .and_then(|s| s.to_str())
            .map(str::to_ascii_lowercase);
        if exe_stem.as_deref() == Some("node")
            && !final_args
                .iter()
                .any(|a| a == "--permission" || a == "--experimental-permission")
        {
            let mut node_flags: Vec<String> = Vec::with_capacity(4 + extra_ro_files.len());
            node_flags.push("--permission".into());
            node_flags.push(format!("--allow-fs-read={}", canon_worktree.display()));
            node_flags.push(format!("--allow-fs-read={}", canon_scratch.display()));
            for ro_file in &extra_ro_files {
                node_flags.push(format!("--allow-fs-read={}", ro_file.display()));
            }
            node_flags.push(format!("--allow-fs-write={}", canon_scratch.display()));
            node_flags.extend(final_args);
            final_args = node_flags;
        }

        let real_home = std::env::var_os("HOME")
            .or_else(|| std::env::var_os("USERPROFILE"))
            .map(PathBuf::from)
            .filter(|p| p.is_absolute());
        let limit = resolve_door_sandbox(
            &canon_worktree,
            &canon_scratch,
            &resolved_exe,
            &extra_ro_files,
            real_home.as_deref(),
        );
        prepare_door_command(&resolved_exe, &final_args, &self.env, &limit)
    }
    pub fn cli(&self, argv: &[String], stdin: &[u8]) -> io::Result<Output> {
        self.cli_with_timeout(argv, stdin, DEFAULT_CLI_TIMEOUT)
    }
    pub fn cli_with_timeout(
        &self,
        argv: &[String],
        stdin: &[u8],
        timeout: Duration,
    ) -> io::Result<Output> {
        if timeout.is_zero() {
            return Err(error("cli-timeout"));
        }
        let mut cmd = self.start("cli")?;
        cmd.args(argv)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut process = Process::spawn(&mut cmd)?;
        let mut stdin_pipe = process.child.as_mut().unwrap().stdin.take().unwrap();
        let stdout_pipe = process.child.as_mut().unwrap().stdout.take().unwrap();
        let stderr_pipe = process.child.as_mut().unwrap().stderr.take().unwrap();

        let stdin_bytes = stdin.to_vec();
        let (write_tx, write_rx) = mpsc::sync_channel::<io::Result<()>>(1);
        let writer = thread::spawn(move || {
            let res = stdin_pipe
                .write_all(&stdin_bytes)
                .and_then(|()| stdin_pipe.flush());
            drop(stdin_pipe);
            let _ = write_tx.send(res);
        });

        let (out_tx, out_rx) = mpsc::sync_channel::<io::Result<Vec<u8>>>(1);
        let out_reader = thread::spawn(move || {
            let res = read_bounded(stdout_pipe, MAX_CLI_OUTPUT_BYTES);
            let _ = out_tx.send(res);
        });

        let (err_tx, err_rx) = mpsc::sync_channel::<io::Result<Vec<u8>>>(1);
        let err_reader = thread::spawn(move || {
            let res = read_bounded(stderr_pipe, MAX_CLI_OUTPUT_BYTES);
            let _ = err_tx.send(res);
        });

        let deadline = Instant::now() + timeout;
        let mut out_res: Option<io::Result<Vec<u8>>> = None;
        let mut err_res: Option<io::Result<Vec<u8>>> = None;
        let mut write_res: Option<io::Result<()>> = None;

        loop {
            if out_res.is_none() {
                if let Ok(r) = out_rx.try_recv() {
                    if let Err(e) = r {
                        process.terminate_until(Instant::now() + TEARDOWN_WAIT_BUDGET);
                        return Err(e);
                    }
                    out_res = Some(r);
                }
            }
            if err_res.is_none() {
                if let Ok(r) = err_rx.try_recv() {
                    if let Err(e) = r {
                        process.terminate_until(Instant::now() + TEARDOWN_WAIT_BUDGET);
                        return Err(e);
                    }
                    err_res = Some(r);
                }
            }
            if write_res.is_none() {
                if let Ok(r) = write_rx.try_recv() {
                    write_res = Some(r);
                }
            }
            if process.has_exited()?
                && matches!(
                    (&out_res, &err_res, &write_res),
                    (Some(_), Some(_), Some(_))
                )
            {
                let (Some(out_r), Some(err_r), Some(write_r)) = (out_res, err_res, write_res)
                else {
                    unreachable!();
                };
                // Kill any background grandchildren in the child process group BEFORE reaping
                // the direct child (while pgid is still pinned), then collect the exit status.
                process.kill_process_group();
                let status = process.reap_exited()?;
                let _ = out_reader.join();
                let _ = err_reader.join();
                let _ = writer.join();
                if let Err(e) = write_r {
                    if e.kind() != io::ErrorKind::BrokenPipe {
                        return Err(e);
                    }
                }
                return Ok(Output {
                    status,
                    stdout: out_r?,
                    stderr: err_r?,
                });
            }
            if Instant::now() >= deadline {
                process.terminate_until(Instant::now() + TEARDOWN_WAIT_BUDGET);
                let join_deadline = Instant::now() + TEARDOWN_WAIT_BUDGET;
                if out_res.is_some()
                    || out_rx
                        .recv_timeout(join_deadline.saturating_duration_since(Instant::now()))
                        .is_ok()
                {
                    let _ = out_reader.join();
                }
                if err_res.is_some()
                    || err_rx
                        .recv_timeout(join_deadline.saturating_duration_since(Instant::now()))
                        .is_ok()
                {
                    let _ = err_reader.join();
                }
                if write_res.is_some()
                    || write_rx
                        .recv_timeout(join_deadline.saturating_duration_since(Instant::now()))
                        .is_ok()
                {
                    let _ = writer.join();
                }
                return Err(error("cli-timeout"));
            }
            thread::sleep(Duration::from_millis(5));
        }
    }
    pub fn shell(&self, argv: &[String]) -> io::Result<std::process::ExitStatus> {
        use std::io::IsTerminal;
        if !io::stdin().is_terminal() || !io::stdout().is_terminal() {
            return Err(error("tty-required"));
        }
        let mut cmd = self.start("cli")?;
        cmd.args(argv);
        let mut child = cmd.spawn()?;
        loop {
            if let Some(status) = child.try_wait()? {
                return Ok(status);
            }
            if self.check().is_err() {
                let _ = child.kill();
                let _ = child.wait();
                return Err(error("stale-session"));
            }
            thread::sleep(Duration::from_millis(50));
        }
    }
    pub fn mcp(self) -> io::Result<Mcp> {
        Ok(Mcp {
            wire: Wire::new(self, "mcp")?,
            id: 0,
        })
    }
    pub fn http(self, port: u16, ready: &str) -> io::Result<Http> {
        let client = Client::builder()
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .timeout(Duration::from_secs(2))
            .build()
            .map_err(io::Error::other)?;
        let mut cmd = self.start("http")?;
        // Refuse to adopt a pre-existing unrelated listener already occupying the port.
        let addr = SocketAddr::from(([127, 0, 0, 1], port));
        if TcpStream::connect_timeout(&addr, Duration::from_millis(100)).is_ok() {
            return Err(error("http-port-in-use"));
        }
        cmd.env("PORT", port.to_string())
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let child = Process::spawn(&mut cmd)?;
        let http = Http {
            child: Mutex::new(child),
            host: self,
            client,
            base: format!("http://127.0.0.1:{port}"),
        };
        let deadline = Instant::now() + Duration::from_secs(5);
        while Instant::now() < deadline {
            if http
                .child
                .lock()
                .map_err(|_| error("http-not-ready"))?
                .has_exited()?
            {
                break;
            }
            if http
                .client
                .get(http.url(ready)?)
                .send()
                .is_ok_and(|r| r.status().is_success())
            {
                return Ok(http);
            }
            thread::sleep(Duration::from_millis(25))
        }
        Err(error("http-not-ready"))
    }
}

fn is_versioned_python_stem(name: &str) -> bool {
    let rest = name
        .strip_prefix("python3.")
        .or_else(|| name.strip_prefix("python3"));
    match rest {
        Some(digits) => !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()),
        None => false,
    }
}

fn artifact_index_for_script_interpreter(
    args: &[String],
    base: usize,
    name: &str,
) -> Option<usize> {
    let mut options = args.iter().enumerate().skip(base + 1);
    while let Some((i, arg)) = options.next() {
        match arg.as_str() {
            "-c" | "-e" | "--eval" | "-m" | "-" => return None,
            "-r" | "--require" | "--import" | "--loader" | "-W" | "-X" => {
                options.next()?;
            }
            "--" => return options.next().map(|(i, _)| i),
            "run" if name == "deno" => continue,
            _ if arg.starts_with('-') => continue,
            _ => return Some(i),
        }
    }
    None
}

fn artifact_index_for_dotnet(args: &[String], base: usize) -> Option<usize> {
    let mut options = args.iter().enumerate().skip(base + 1);
    while let Some((i, arg)) = options.next() {
        match arg.as_str() {
            "exec" => continue,
            "--additionalprobingpath"
            | "--additional-deps"
            | "--depsfile"
            | "--fx-version"
            | "--roll-forward"
            | "--runtimeconfig" => {
                options.next()?;
            }
            "--" => {
                return options
                    .next()
                    .filter(|(_, a)| a.to_ascii_lowercase().ends_with(".dll"))
                    .map(|(i, _)| i)
            }
            _ if arg.starts_with('-') => continue,
            _ if arg.to_ascii_lowercase().ends_with(".dll") => return Some(i),
            _ => return None,
        }
    }
    None
}

fn artifact_index_for(args: &[String]) -> Option<usize> {
    let base = unwrap_command_wrappers(args).ok()?;
    let first = args.get(base)?;
    let program = Path::new(first);
    let name = program.file_stem()?.to_str()?.to_ascii_lowercase();
    match name.as_str() {
        "java" => args[base..]
            .iter()
            .position(|arg| arg == "-jar")
            .and_then(|rel| args.get(base + rel + 1).map(|_| base + rel + 1)),
        "dotnet" => artifact_index_for_dotnet(args, base),
        "node" | "python" | "python3" | "py" | "deno" | "ruby" | "bash" | "sh" => {
            artifact_index_for_script_interpreter(args, base, &name)
        }
        s if is_versioned_python_stem(s) => artifact_index_for_script_interpreter(args, base, s),
        _ if program.components().count() > 1 => Some(base),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BundledDoorKind {
    Js,
    Python,
}

impl BundledDoorKind {
    fn script_name(self) -> &'static str {
        match self {
            Self::Js => "door-v2-js.mjs",
            Self::Python => "door-v2-py.py",
        }
    }
}

fn bundled_door_script_index_for(kind: &str, args: &[String]) -> Option<(usize, BundledDoorKind)> {
    if kind != "door" {
        return None;
    }
    let script_idx = artifact_index_for(args)?;
    let script_name = Path::new(&args[script_idx])
        .file_name()
        .and_then(|s| s.to_str())?;
    match script_name {
        "door-v2-js.mjs" => Some((script_idx, BundledDoorKind::Js)),
        "door-v2-py.py" => Some((script_idx, BundledDoorKind::Python)),
        _ => None,
    }
}

fn is_pdd_executable_name(raw: &str) -> bool {
    let Some(base) = Path::new(raw).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    let lower = base.to_ascii_lowercase();
    if matches!(lower.as_str(), "pdd" | "pdd.exe" | "pdd.cmd" | "pdd.bat") {
        return true;
    }
    if let Ok(cur_exe) = std::env::current_exe() {
        if cur_exe.file_name().and_then(|s| s.to_str()) == Some(base) {
            return true;
        }
    }
    false
}

fn is_rust_door_binary(kind: &str, build: &[String], args: &[String]) -> bool {
    if kind != "door" {
        return false;
    }
    if !build.is_empty() {
        if let Ok(build_cmd_idx) = unwrap_command_wrappers(build) {
            if build
                .get(build_cmd_idx)
                .is_some_and(|exe| is_pdd_executable_name(exe))
                && build.get(build_cmd_idx + 1).map(String::as_str)
                    == Some(super::door_rust::DOOR_BUILD_RUST_ARG)
            {
                return true;
            }
        }
    }
    let Ok(cmd_idx) = unwrap_command_wrappers(args) else {
        return false;
    };
    let Some(program) = args.get(cmd_idx) else {
        return false;
    };
    let norm = program.replace('\\', "/");
    let trimmed = norm.strip_prefix("./").unwrap_or(&norm);
    matches!(
        trimmed,
        "target/pdd-door/target/debug/pdd_door"
            | "target/pdd-door/target/debug/pdd_door.exe"
            | "target/pdd-door/target/release/pdd_door"
            | "target/pdd-door/target/release/pdd_door.exe"
    ) || trimmed.ends_with("/target/pdd-door/target/debug/pdd_door")
        || trimmed.ends_with("/target/pdd-door/target/debug/pdd_door.exe")
        || trimmed.ends_with("/target/pdd-door/target/release/pdd_door")
        || trimmed.ends_with("/target/pdd-door/target/release/pdd_door.exe")
}

fn is_go_door_binary(kind: &str, build: &[String], args: &[String]) -> bool {
    if kind != "door" {
        return false;
    }
    if !build.is_empty() {
        if let Ok(build_cmd_idx) = unwrap_command_wrappers(build) {
            if build
                .get(build_cmd_idx)
                .is_some_and(|exe| is_pdd_executable_name(exe))
                && build.get(build_cmd_idx + 1).map(String::as_str)
                    == Some(crate::code_jit::DOOR_BUILD_GO_ARG)
            {
                return true;
            }
        }
    }
    let Ok(cmd_idx) = unwrap_command_wrappers(args) else {
        return false;
    };
    let Some(program) = args.get(cmd_idx) else {
        return false;
    };
    let norm = program.replace('\\', "/");
    let trimmed = norm.strip_prefix("./").unwrap_or(&norm);
    let segs: Vec<&str> = trimmed.split('/').collect();
    if segs.len() >= 4 {
        let n = segs.len();
        if segs[n - 4] == "target"
            && (segs[n - 3] == "pdd-door-go" || segs[n - 3].starts_with("pdd-door-go-"))
            && segs[n - 2] == "bin"
            && matches!(segs[n - 1], "pdd_door" | "pdd_door.exe")
        {
            return true;
        }
    }
    false
}

fn is_java_door_jar(kind: &str, build: &[String], args: &[String]) -> bool {
    if kind != "door" {
        return false;
    }
    if !build.is_empty() {
        if let Ok(build_cmd_idx) = unwrap_command_wrappers(build) {
            if build
                .get(build_cmd_idx)
                .is_some_and(|exe| is_pdd_executable_name(exe))
                && build.get(build_cmd_idx + 1).map(String::as_str)
                    == Some(super::door_java::DOOR_BUILD_JAVA_ARG)
            {
                return true;
            }
        }
    }
    let Ok(cmd_idx) = unwrap_command_wrappers(args) else {
        return false;
    };
    let Some(exe) = args.get(cmd_idx) else {
        return false;
    };
    let stem = Path::new(exe)
        .file_stem()
        .and_then(|s| s.to_str())
        .map(str::to_ascii_lowercase);
    if stem.as_deref() != Some("java") {
        return false;
    }
    let Some(jar_rel) = args[cmd_idx..]
        .iter()
        .position(|a| a == "-jar")
        .and_then(|pos| args.get(cmd_idx + pos + 1))
    else {
        return false;
    };
    let norm = jar_rel.replace('\\', "/");
    let trimmed = norm.strip_prefix("./").unwrap_or(&norm);
    trimmed == super::door_java::JAVA_DOOR_JAR_REL_PATH
        || trimmed.ends_with(&format!("/{}", super::door_java::JAVA_DOOR_JAR_REL_PATH))
}

fn is_csharp_door_binary(kind: &str, build: &[String], args: &[String]) -> bool {
    if kind != "door" {
        return false;
    }
    if !build.is_empty() {
        if let Ok(build_cmd_idx) = unwrap_command_wrappers(build) {
            if build
                .get(build_cmd_idx)
                .is_some_and(|exe| is_pdd_executable_name(exe))
                && build.get(build_cmd_idx + 1).map(String::as_str)
                    == Some(super::door_csharp::DOOR_BUILD_CSHARP_ARG)
            {
                return true;
            }
        }
    }
    let Some(target_idx) = artifact_index_for(args) else {
        return false;
    };
    let Some(artifact) = args.get(target_idx) else {
        return false;
    };
    let norm = artifact.replace('\\', "/").to_ascii_lowercase();
    let trimmed = norm.strip_prefix("./").unwrap_or(&norm);
    matches!(
        trimmed,
        "obj/pdd-door/out/pdd_door"
            | "obj/pdd-door/out/pdd_door.exe"
            | "obj/pdd-door/out/pdd_door.dll"
    ) || trimmed.ends_with("/obj/pdd-door/out/pdd_door")
        || trimmed.ends_with("/obj/pdd-door/out/pdd_door.exe")
        || trimmed.ends_with("/obj/pdd-door/out/pdd_door.dll")
}

fn is_cpp_door_binary(kind: &str, build: &[String], args: &[String]) -> bool {
    if kind != "door" {
        return false;
    }
    if !build.is_empty() {
        if let Ok(build_cmd_idx) = unwrap_command_wrappers(build) {
            if build
                .get(build_cmd_idx)
                .is_some_and(|exe| is_pdd_executable_name(exe))
                && build.get(build_cmd_idx + 1).map(String::as_str)
                    == Some(super::door_cpp::DOOR_BUILD_CPP_ARG)
            {
                return true;
            }
        }
    }
    let Ok(cmd_idx) = unwrap_command_wrappers(args) else {
        return false;
    };
    let Some(program) = args.get(cmd_idx) else {
        return false;
    };
    let norm = program.replace('\\', "/");
    let trimmed = norm.strip_prefix("./").unwrap_or(&norm);
    let matches_cpp_tail = |path: &str| {
        let Some(rest) = path.strip_prefix("target/pdd-door-cpp") else {
            return false;
        };
        let rest = match rest.strip_prefix('/') {
            Some(r) => r,
            None => match rest.strip_prefix('-').and_then(|s| s.split_once('/')) {
                Some((_, r)) => r,
                None => return false,
            },
        };
        matches!(rest, "pdd_door" | "pdd_door.exe")
            || rest.ends_with("/pdd_door")
            || rest.ends_with("/pdd_door.exe")
    };
    if matches_cpp_tail(trimmed) {
        return true;
    }
    if let Some(idx) = trimmed.rfind("/target/pdd-door-cpp") {
        return matches_cpp_tail(&trimmed[idx + 1..]);
    }
    false
}

/// Strictly parses launch-side arguments after a bundled JS/Python door script (before the Host
/// injects `--root <worktree>`). Rejects any user-supplied `--root`, unknown flags, or extra
/// positional arguments, and enforces 1 target for JS and 0..=1 target for Python.
fn parse_bundled_door_launch_target(
    door_kind: BundledDoorKind,
    script_idx: usize,
    args: &[String],
) -> io::Result<Option<usize>> {
    let rest = &args[script_idx + 1..];
    if rest
        .iter()
        .any(|arg| arg == "--root" || arg.starts_with("--root="))
    {
        return Err(error("permission"));
    }
    match rest.len() {
        0 => match door_kind {
            BundledDoorKind::Js => Err(error("permission")),
            BundledDoorKind::Python => Ok(None),
        },
        1 => {
            if rest[0].starts_with('-') || rest[0].is_empty() {
                return Err(error("permission"));
            }
            Ok(Some(script_idx + 1))
        }
        _ => Err(error("permission")),
    }
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn find_in_path_list(name: &str, path_var: &std::ffi::OsStr) -> Option<PathBuf> {
    for dir in std::env::split_paths(path_var) {
        let candidate = dir.join(name);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
        #[cfg(windows)]
        {
            for ext in ["exe", "cmd", "bat"] {
                let with_ext = dir.join(format!("{name}.{ext}"));
                if is_executable_file(&with_ext) {
                    return Some(with_ext);
                }
            }
        }
    }
    None
}

fn resolve_bare_executable_in_path(name: &str, explicit_path: Option<&str>) -> Option<PathBuf> {
    if let Some(p) = explicit_path {
        if let Some(found) = find_in_path_list(name, std::ffi::OsStr::new(p)) {
            return Some(found);
        }
    }
    let path_var = std::env::var_os("PATH")?;
    find_in_path_list(name, &path_var)
}

fn unwrap_door_shebang(
    script_exe: PathBuf,
    args: Vec<String>,
    custom_path: Option<&str>,
) -> (PathBuf, Vec<String>) {
    let Ok(mut f) = File::open(&script_exe) else {
        return (script_exe, args);
    };
    let mut buf = [0u8; 256];
    let Ok(n) = f.read(&mut buf) else {
        return (script_exe, args);
    };
    let Ok(text) = std::str::from_utf8(&buf[..n]) else {
        return (script_exe, args);
    };
    let Some(first_line) = text.lines().next() else {
        return (script_exe, args);
    };
    let Some(rest) = first_line.strip_prefix("#!").map(str::trim) else {
        return (script_exe, args);
    };
    let tokens: Vec<&str> = rest.split_whitespace().collect();
    if tokens.is_empty() {
        return (script_exe, args);
    }
    let interp_path = Path::new(tokens[0]);
    let (new_exe, extra_interp_args): (PathBuf, Vec<String>) =
        if interp_path.file_name().and_then(|s| s.to_str()) == Some("env") {
            let mut idx = 1;
            while idx < tokens.len() && tokens[idx].starts_with('-') {
                idx += 1;
            }
            let Some(&prog_name) = tokens.get(idx) else {
                return (script_exe, args);
            };
            let Some(found) = resolve_bare_executable_in_path(prog_name, custom_path) else {
                return (script_exe, args);
            };
            let extra = tokens[idx + 1..].iter().map(|s| (*s).to_owned()).collect();
            (found, extra)
        } else if interp_path.is_absolute() && interp_path.is_file() {
            let extra = tokens[1..].iter().map(|s| (*s).to_owned()).collect();
            (interp_path.to_path_buf(), extra)
        } else {
            return (script_exe, args);
        };
    let mut new_args = Vec::with_capacity(extra_interp_args.len() + 1 + args.len());
    new_args.extend(extra_interp_args);
    new_args.push(script_exe.to_string_lossy().into_owned());
    new_args.extend(args);
    (new_exe, new_args)
}

#[cfg(target_os = "macos")]
fn resolve_macos_java_stub(resolved_exe: PathBuf) -> PathBuf {
    if resolved_exe == Path::new("/usr/bin/python3") {
        let clt = PathBuf::from("/Library/Developer/CommandLineTools/usr/bin/python3");
        if clt.is_file() {
            return clt;
        }
        return resolved_exe;
    }
    if resolved_exe != Path::new("/usr/bin/java") {
        return resolved_exe;
    }
    if let Some(jh) = std::env::var_os("JAVA_HOME") {
        let cand = PathBuf::from(jh).join("bin/java");
        if cand.is_file() {
            return fs::canonicalize(&cand).unwrap_or(cand);
        }
    }
    if let Ok(out) = Command::new("/usr/libexec/java_home")
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
    {
        if out.status.success() {
            let home = String::from_utf8_lossy(&out.stdout).trim().to_owned();
            if !home.is_empty() {
                let cand = PathBuf::from(home).join("bin/java");
                if cand.is_file() {
                    return fs::canonicalize(&cand).unwrap_or(cand);
                }
            }
        }
    }
    resolved_exe
}

fn parse_handoff_bundled_door_target(
    door_kind: BundledDoorKind,
    script_idx: usize,
    args: &[String],
    worktree: &Path,
) -> io::Result<Option<usize>> {
    let idx = script_idx + 1;
    let (root_val, target_idx) = if args.get(idx).map(String::as_str) == Some("--root") {
        (args.get(idx + 1).map(String::as_str), idx + 2)
    } else if let Some(val) = args.get(idx).and_then(|a| a.strip_prefix("--root=")) {
        (Some(val), idx + 1)
    } else {
        return Err(error("permission"));
    };
    let Some(root_str) = root_val else {
        return Err(error("permission"));
    };
    let canon_arg = strip_windows_verbatim(
        fs::canonicalize(root_str).unwrap_or_else(|_| PathBuf::from(root_str)),
    );
    if canon_arg != worktree {
        return Err(error("permission"));
    }
    if args[target_idx..]
        .iter()
        .any(|a| a == "--root" || a.starts_with("--root="))
    {
        return Err(error("permission"));
    }
    match args.len().saturating_sub(target_idx) {
        0 => match door_kind {
            BundledDoorKind::Js => Err(error("permission")),
            BundledDoorKind::Python => Ok(None),
        },
        1 => {
            if args[target_idx].is_empty() || args[target_idx].starts_with('-') {
                return Err(error("permission"));
            }
            Ok(Some(target_idx))
        }
        _ => Err(error("permission")),
    }
}

fn door_target_index_for(kind: &str, args: &[String]) -> Option<usize> {
    let (script_idx, door_kind) = bundled_door_script_index_for(kind, args)?;
    parse_bundled_door_launch_target(door_kind, script_idx, args)
        .ok()
        .flatten()
}

fn artifact_digest_for_path(path: &Path) -> io::Result<String> {
    let meta = fs::metadata(path)?;
    if !meta.is_file() || meta.len() > MAX_ARTIFACT_BYTES {
        return Err(error("artifact-invalid"));
    }
    let file = File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(error("artifact-invalid"));
    }
    let mut hash = Sha256::new();
    let copied = io::copy(&mut file.take(MAX_ARTIFACT_BYTES + 1), &mut hash)?;
    if copied > MAX_ARTIFACT_BYTES {
        return Err(error("artifact-invalid"));
    }
    Ok(hex::encode(hash.finalize()))
}

/// Checks whether a unit's build output on disk matches the recorded `build.json`
/// marker for the current proof hash, build-relevant DoorSetup, and artifact digest.
/// Returns `true` immediately when the binding has no `build` command.
pub fn is_build_warm(workspace: &Workspace, unit: &Required, setup: Option<&DoorSetup>) -> bool {
    let Ok(binding) = workspace.binding(&unit.stem) else {
        return false;
    };
    if binding.build.is_empty() {
        return true;
    }
    let marker = workspace.build_dir(&unit.stem).join("build.json");
    let Ok(bytes) = fs::read(&marker) else {
        return false;
    };
    let Some(idx) = artifact_index_for(&binding.start) else {
        return false;
    };
    let Ok(digest) = artifact_digest_for_path(&workspace.root().join(&binding.start[idx])) else {
        return false;
    };
    let artifact = Some(digest);
    let proofs = vec![(&unit.stem, &unit.snapshot.proof_hash)];
    let build_setup = setup.map(build_relevant_setup);
    serde_json::to_vec(&(&proofs, &build_setup, &artifact)).is_ok_and(|expected| expected == bytes)
}

/// Resolves and validates a binding's launch program for a `RealCodeHandoff` unit.
/// Enforces workspace containment against `unit_cwd`, rejects `..` or symlink escapes
/// fail-closed, pins every launched workspace file relative to `canon_root`, and
/// injects `--root <canon_root>` for bundled `door-v2-js.mjs` doors.
fn env_uses_split_string(args: &[String]) -> bool {
    let mut idx = 0usize;
    while idx < args.len() {
        let Some(wrapper) = wrapper_command_name(&args[idx]) else {
            return false;
        };
        if wrapper != "env" {
            return false;
        }
        idx += 1;
        while idx < args.len() {
            let arg = &args[idx];
            if arg == "--" {
                return false;
            }
            if arg == "--split-string" || arg.starts_with("--split-string=") {
                return true;
            }
            if arg.starts_with("--") {
                idx += if matches!(arg.as_str(), "--unset" | "--chdir" | "--argv0") {
                    2
                } else {
                    1
                };
                continue;
            }
            if let Some(short) = arg.strip_prefix('-').filter(|s| !s.is_empty()) {
                let chars: Vec<char> = short.chars().collect();
                let mut consumed_next = false;
                for (ci, &ch) in chars.iter().enumerate() {
                    match ch {
                        'i' | '0' | 'v' => {}
                        'u' | 'C' | 'P' | 'a' => {
                            if ci + 1 == chars.len() {
                                consumed_next = true;
                            }
                            break;
                        }
                        'S' => return true,
                        _ => return true,
                    }
                }
                idx += if consumed_next { 2 } else { 1 };
                continue;
            }
            if arg.contains('=') {
                idx += 1;
                continue;
            }
            return false;
        }
    }
    false
}

/// Reports whether a handoff `program` invokes the bundled Python door with a directory target
/// or no target file (in which case complete `setup.file_hashes` pinning is required).
pub fn is_bundled_python_door_without_file_target(
    worktree: &Path,
    kind: &str,
    program: &[String],
) -> bool {
    if kind != "door" || program.is_empty() || env_uses_split_string(program) {
        return false;
    }
    let Some((script_idx, door_kind)) = bundled_door_script_index_for(kind, program) else {
        return false;
    };
    if door_kind != BundledDoorKind::Python {
        return false;
    }
    let idx = script_idx + 1;
    let target_pos = if program.get(idx).map(String::as_str) == Some("--root") {
        idx + 2
    } else if program.get(idx).is_some_and(|a| a.starts_with("--root=")) {
        idx + 1
    } else {
        return false;
    };
    let target_idx = if target_pos >= program.len() {
        None
    } else if program.len() == target_pos + 1 && !program[target_pos].starts_with('-') {
        Some(target_pos)
    } else {
        return false;
    };
    let Some(t_idx) = target_idx else {
        return true;
    };
    let raw = &program[t_idx];
    if raw.is_empty() || raw.contains('\0') || raw.split(['/', '\\']).any(|seg| seg == "..") {
        return false;
    }
    let p = Path::new(raw);
    let full = if p.is_absolute() {
        p.to_path_buf()
    } else {
        worktree.join(p)
    };
    fs::canonicalize(&full)
        .and_then(|c| fs::metadata(&c))
        .is_ok_and(|m| m.is_dir())
}

/// Computes the expected worktree-relative launch file(s) from a `RealCodeUnit`'s
/// `(worktree, cwd, kind, program)` for structural validation in `RealCodeHandoff::is_valid`.
pub(crate) fn expected_handoff_launch_files(
    worktree: &Path,
    cwd: &Path,
    kind: &str,
    program: &[String],
) -> io::Result<Vec<String>> {
    if env_uses_split_string(program) {
        return Err(error("permission"));
    }
    let cmd_idx = unwrap_command_wrappers(program)?;
    let artifact_idx = artifact_index_for(program);
    let bundled_door = bundled_door_script_index_for(kind, program);
    let door_target_idx = if let Some((script_idx, _)) = bundled_door {
        // Require exactly one canonical `--root <worktree>` immediately following the bundled door script.
        let idx = script_idx + 1;
        let (root_val, target_idx) = if program.get(idx).map(String::as_str) == Some("--root") {
            (program.get(idx + 1).map(String::as_str), idx + 2)
        } else if let Some(val) = program.get(idx).and_then(|a| a.strip_prefix("--root=")) {
            (Some(val), idx + 1)
        } else {
            return Err(error("permission"));
        };
        if root_val.is_none_or(|r| Path::new(r) != worktree) {
            return Err(error("permission"));
        }
        if program[target_idx..]
            .iter()
            .any(|a| a == "--root" || a.starts_with("--root="))
        {
            return Err(error("permission"));
        }
        if let Some(arg) = program.get(target_idx) {
            if program.len() != target_idx + 1 || arg.starts_with('-') {
                return Err(error("permission"));
            }
            Some(target_idx)
        } else {
            None
        }
    } else {
        None
    };

    let mut out = std::collections::BTreeSet::new();
    let resolve_rel = |raw: &str, must_be_in_worktree: bool| -> io::Result<Option<String>> {
        if raw.contains('\0') || raw.split(['/', '\\']).any(|seg| seg == "..") {
            return Err(error("permission"));
        }
        let p = Path::new(raw);
        let full = if p.is_absolute() {
            p.to_path_buf()
        } else {
            cwd.join(p)
        };
        let mut norm = PathBuf::new();
        for comp in full.components() {
            match comp {
                std::path::Component::CurDir => {}
                std::path::Component::ParentDir => return Err(error("permission")),
                other => norm.push(other.as_os_str()),
            }
        }
        if let Ok(rel) = norm.strip_prefix(worktree) {
            let s = rel
                .to_str()
                .ok_or_else(|| error("permission"))?
                .replace('\\', "/");
            if s.is_empty() {
                return Err(error("permission"));
            }
            return Ok(Some(s));
        }
        if must_be_in_worktree {
            return Err(error("permission"));
        }
        Ok(None)
    };

    if Path::new(&program[cmd_idx]).components().count() > 1 {
        let is_rel = !Path::new(&program[cmd_idx]).is_absolute();
        if let Some(rel) = resolve_rel(&program[cmd_idx], is_rel)? {
            out.insert(rel);
        }
    }
    if let Some((idx, door_kind)) = bundled_door {
        let is_rel = !Path::new(&program[idx]).is_absolute();
        if let Some(rel) = resolve_rel(&program[idx], is_rel)? {
            out.insert(rel);
        }
        match (door_kind, door_target_idx) {
            (BundledDoorKind::Js, None) => return Err(error("permission")),
            (BundledDoorKind::Js, Some(t_idx)) => {
                if let Some(rel) = resolve_rel(&program[t_idx], true)? {
                    out.insert(rel);
                }
            }
            (BundledDoorKind::Python, Some(t_idx)) => {
                let raw = &program[t_idx];
                if raw.is_empty()
                    || raw.contains('\0')
                    || raw.split(['/', '\\']).any(|seg| seg == "..")
                {
                    return Err(error("permission"));
                }
                let p = Path::new(raw);
                let full = if p.is_absolute() {
                    p.to_path_buf()
                } else {
                    worktree.join(p)
                };
                let canon_worktree = fs::canonicalize(worktree).map_err(|_| error("permission"))?;
                let canon_target = fs::canonicalize(&full).map_err(|_| error("permission"))?;
                let meta = fs::metadata(&canon_target).map_err(|_| error("permission"))?;
                let rel_path = canon_target
                    .strip_prefix(&canon_worktree)
                    .map_err(|_| error("permission"))?;
                if meta.is_dir() {
                    // Directory target (`.` / worktree root / contained package dir) is valid
                    // and not hashed directly in `unit.files`.
                } else if meta.is_file() {
                    if rel_path.as_os_str().is_empty() {
                        return Err(error("permission"));
                    }
                    let rel = rel_path
                        .to_str()
                        .ok_or_else(|| error("permission"))?
                        .replace('\\', "/");
                    out.insert(rel);
                } else {
                    return Err(error("permission"));
                }
            }
            (BundledDoorKind::Python, None) => {}
        }
    } else if let Some(idx) = artifact_idx {
        if idx != cmd_idx {
            if let Some(rel) = resolve_rel(&program[idx], true)? {
                out.insert(rel);
            }
        }
    }
    Ok(out.into_iter().collect())
}

pub fn resolve_handoff_program(
    canon_root: &Path,
    unit_cwd: &Path,
    binding: &Binding,
) -> io::Result<(Vec<String>, Vec<String>)> {
    validate(binding)?;
    if env_uses_split_string(&binding.start) {
        return Err(error("permission"));
    }
    let cmd_idx = unwrap_command_wrappers(&binding.start)?;
    let artifact_idx = artifact_index_for(&binding.start);
    let bundled_door = bundled_door_script_index_for(&binding.kind, &binding.start);
    let door_target_idx = if let Some((script_idx, door_kind)) = bundled_door {
        parse_bundled_door_launch_target(door_kind, script_idx, &binding.start)?
    } else {
        None
    };

    let mut pinned = std::collections::BTreeSet::new();
    let pin_contained =
        |canon: &Path, pinned: &mut std::collections::BTreeSet<String>| -> io::Result<()> {
            let rel = canon
                .strip_prefix(canon_root)
                .map_err(|_| error("permission"))?;
            let rel_str = rel
                .to_str()
                .ok_or_else(|| error("permission"))?
                .replace('\\', "/");
            if rel_str.is_empty() || rel_str.contains('\0') {
                return Err(error("permission"));
            }
            pinned.insert(rel_str);
            Ok(())
        };

    let mut rewritten_args: BTreeMap<usize, String> = BTreeMap::new();
    let cwd_differs_from_root = unit_cwd != canon_root;

    for check_idx in [0usize, cmd_idx] {
        let exe = &binding.start[check_idx];
        if exe.contains('\0') {
            return Err(error("permission"));
        }
        let exe_path = Path::new(exe);
        if exe_path.components().count() > 1 {
            if exe.split(['/', '\\']).any(|seg| seg == "..") {
                return Err(error("permission"));
            }
            let lexical = if exe_path.is_absolute() {
                exe_path.to_path_buf()
            } else {
                canon_root.join(exe_path)
            };
            let canon = strip_windows_verbatim(fs::canonicalize(&lexical)?);
            if !canon.is_file() {
                return Err(error("permission"));
            }
            if !exe_path.is_absolute() || lexical.starts_with(canon_root) {
                if !canon.starts_with(canon_root) || canon == canon_root {
                    return Err(error("permission"));
                }
                pin_contained(&canon, &mut pinned)?;
                if !exe_path.is_absolute() && (cwd_differs_from_root || canon != lexical) {
                    rewritten_args.insert(
                        check_idx,
                        canon
                            .to_str()
                            .ok_or_else(|| error("permission"))?
                            .to_owned(),
                    );
                }
            } else if canon.starts_with(canon_root) && canon != canon_root {
                pin_contained(&canon, &mut pinned)?;
            }
        }
    }

    for (idx, arg) in binding.start.iter().enumerate().skip(1) {
        if idx == cmd_idx {
            continue;
        }
        if arg.contains('\0') {
            return Err(error("permission"));
        }
        if let Some((_, door_kind)) = bundled_door.filter(|(s, _)| *s == idx) {
            if arg.split(['/', '\\']).any(|seg| seg == "..") {
                return Err(error("permission"));
            }
            let p = Path::new(arg);
            let lexical = if p.is_absolute() {
                p.to_path_buf()
            } else {
                canon_root.join(p)
            };
            let canon = strip_windows_verbatim(fs::canonicalize(&lexical)?);
            if !canon.is_file()
                || canon.file_name().and_then(|s| s.to_str()) != Some(door_kind.script_name())
            {
                return Err(error("permission"));
            }
            if !p.is_absolute() || lexical.starts_with(canon_root) {
                if !canon.starts_with(canon_root) || canon == canon_root {
                    return Err(error("permission"));
                }
                pin_contained(&canon, &mut pinned)?;
                if !p.is_absolute() && (cwd_differs_from_root || canon != lexical) {
                    rewritten_args.insert(
                        idx,
                        canon
                            .to_str()
                            .ok_or_else(|| error("permission"))?
                            .to_owned(),
                    );
                }
            } else if canon.starts_with(canon_root) && canon != canon_root {
                pin_contained(&canon, &mut pinned)?;
            }
            continue;
        }
        if artifact_idx == Some(idx) || door_target_idx == Some(idx) {
            if arg.split(['/', '\\']).any(|seg| seg == "..") {
                return Err(error("permission"));
            }
            let p = Path::new(arg);
            let lexical = if p.is_absolute() {
                p.to_path_buf()
            } else {
                canon_root.join(p)
            };
            let canon = strip_windows_verbatim(fs::canonicalize(&lexical)?);
            let is_python_target = door_target_idx == Some(idx)
                && bundled_door.is_some_and(|(_, k)| k == BundledDoorKind::Python);
            if !canon.starts_with(canon_root) {
                return Err(error("permission"));
            }
            if is_python_target {
                if !canon.is_file() && !canon.is_dir() {
                    return Err(error("permission"));
                }
                if canon.is_file() && canon != canon_root {
                    pin_contained(&canon, &mut pinned)?;
                }
            } else {
                if !canon.is_file() || canon == canon_root {
                    return Err(error("permission"));
                }
                pin_contained(&canon, &mut pinned)?;
            }
            if !p.is_absolute() && (cwd_differs_from_root || canon != lexical) {
                rewritten_args.insert(
                    idx,
                    canon
                        .to_str()
                        .ok_or_else(|| error("permission"))?
                        .to_owned(),
                );
            }
            continue;
        }
        if !arg.starts_with('-') {
            if arg.split(['/', '\\']).any(|seg| seg == "..") {
                return Err(error("permission"));
            }
            let p = Path::new(arg);
            if p.is_absolute() {
                let canon = strip_windows_verbatim(fs::canonicalize(p)?);
                if !canon.starts_with(canon_root) {
                    return Err(error("permission"));
                }
                if canon.is_file() && canon != canon_root {
                    pin_contained(&canon, &mut pinned)?;
                }
            } else {
                let candidate = unit_cwd.join(p);
                if fs::symlink_metadata(&candidate).is_ok() {
                    let canon = strip_windows_verbatim(fs::canonicalize(&candidate)?);
                    if !canon.starts_with(canon_root) {
                        return Err(error("permission"));
                    }
                    if canon.is_file() && canon != canon_root {
                        pin_contained(&canon, &mut pinned)?;
                    }
                }
            }
        }
    }

    let mut program = Vec::with_capacity(binding.start.len() + 2);
    let root_str = canon_root
        .to_str()
        .ok_or_else(|| error("permission"))?
        .to_owned();
    for (idx, arg) in binding.start.iter().enumerate() {
        program.push(rewritten_args.remove(&idx).unwrap_or_else(|| arg.clone()));
        if bundled_door.is_some_and(|(s, _)| s == idx) {
            program.push("--root".into());
            program.push(root_str.clone());
        }
    }

    Ok((program, pinned.into_iter().collect()))
}

fn read_bounded_with_code<R: Read>(
    mut reader: R,
    max_bytes: usize,
    limit_code: &str,
) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        let n = reader.read(&mut chunk)?;
        if n == 0 {
            return Ok(out);
        }
        if out.len().saturating_add(n) > max_bytes {
            return Err(error(limit_code));
        }
        out.extend_from_slice(&chunk[..n]);
    }
}

fn read_bounded<R: Read>(reader: R, max_bytes: usize) -> io::Result<Vec<u8>> {
    read_bounded_with_code(reader, max_bytes, "cli-output-limit")
}

#[cfg(windows)]
mod win_job {
    use std::ffi::c_void;
    use std::io;
    use std::os::windows::io::AsRawHandle;
    use std::process::Child;

    type Handle = *mut c_void;
    const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS: u32 = 9;
    const JOB_OBJECT_LIMIT_ACTIVE_PROCESS: u32 = 0x0000_0008;
    const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: u32 = 0x0000_2000;
    pub(super) const CREATE_SUSPENDED: u32 = 0x0000_0004;
    const TH32CS_SNAPTHREAD: u32 = 0x0000_0004;
    const THREAD_SUSPEND_RESUME: u32 = 0x0002;
    const INVALID_HANDLE_VALUE: Handle = -1isize as Handle;

    #[repr(C)]
    struct ThreadEntry32 {
        dw_size: u32,
        cnt_usage: u32,
        th32_thread_id: u32,
        th32_owner_process_id: u32,
        tp_base_pri: i32,
        tp_delta_pri: i32,
        dw_flags: u32,
    }

    #[repr(C)]
    #[derive(Default)]
    struct JobObjectBasicLimitInformation {
        per_process_user_time_limit: i64,
        per_job_user_time_limit: i64,
        limit_flags: u32,
        minimum_working_set_size: usize,
        maximum_working_set_size: usize,
        active_process_limit: u32,
        affinity: usize,
        priority_class: u32,
        scheduling_class: u32,
    }

    #[repr(C)]
    #[derive(Default)]
    struct IoCounters {
        read_operation_count: u64,
        write_operation_count: u64,
        other_operation_count: u64,
        read_transfer_count: u64,
        write_transfer_count: u64,
        other_transfer_count: u64,
    }

    #[repr(C)]
    #[derive(Default)]
    struct JobObjectExtendedLimitInformation {
        basic_limit_information: JobObjectBasicLimitInformation,
        io_info: IoCounters,
        process_memory_limit: usize,
        job_memory_limit: usize,
        peak_process_memory_used: usize,
        peak_job_memory_used: usize,
    }

    #[link(name = "kernel32")]
    extern "system" {
        fn CreateJobObjectW(lp_job_attributes: *mut c_void, lp_name: *const u16) -> Handle;
        fn SetInformationJobObject(
            h_job: Handle,
            job_object_information_class: u32,
            lp_job_object_information: *const c_void,
            cb_job_object_information_length: u32,
        ) -> i32;
        fn AssignProcessToJobObject(h_job: Handle, h_process: Handle) -> i32;
        fn TerminateJobObject(h_job: Handle, u_exit_code: u32) -> i32;
        fn CreateToolhelp32Snapshot(dw_flags: u32, th32_process_id: u32) -> Handle;
        fn Thread32First(h_snapshot: Handle, lpte: *mut ThreadEntry32) -> i32;
        fn Thread32Next(h_snapshot: Handle, lpte: *mut ThreadEntry32) -> i32;
        fn OpenThread(dw_desired_access: u32, b_inherit_handle: i32, dw_thread_id: u32) -> Handle;
        fn ResumeThread(h_thread: Handle) -> u32;
        fn CloseHandle(h_object: Handle) -> i32;
    }

    pub(super) struct WindowsJob(Handle);
    unsafe impl Send for WindowsJob {}

    impl WindowsJob {
        pub(super) fn create_and_assign(
            child: &Child,
            deny_child_processes: bool,
        ) -> io::Result<Self> {
            let handle = unsafe { CreateJobObjectW(std::ptr::null_mut(), std::ptr::null()) };
            if handle.is_null() {
                return Err(io::Error::last_os_error());
            }
            let job = Self(handle);
            let mut info = JobObjectExtendedLimitInformation::default();
            info.basic_limit_information.limit_flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            if deny_child_processes {
                info.basic_limit_information.limit_flags |= JOB_OBJECT_LIMIT_ACTIVE_PROCESS;
                info.basic_limit_information.active_process_limit = 1;
            }
            let ok = unsafe {
                SetInformationJobObject(
                    job.0,
                    JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
                    (&info as *const JobObjectExtendedLimitInformation).cast::<c_void>(),
                    std::mem::size_of::<JobObjectExtendedLimitInformation>() as u32,
                )
            };
            if ok == 0 {
                return Err(io::Error::last_os_error());
            }
            let assigned = unsafe { AssignProcessToJobObject(job.0, child.as_raw_handle()) };
            if assigned == 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(job)
        }

        pub(super) fn terminate(&self) {
            unsafe {
                let _ = TerminateJobObject(self.0, 1);
            }
        }
    }

    pub(super) fn resume_process_threads(pid: u32) -> io::Result<()> {
        let snap = unsafe { CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0) };
        if snap.is_null() || snap == INVALID_HANDLE_VALUE {
            return Err(io::Error::last_os_error());
        }
        let mut entry = ThreadEntry32 {
            dw_size: std::mem::size_of::<ThreadEntry32>() as u32,
            cnt_usage: 0,
            th32_thread_id: 0,
            th32_owner_process_id: 0,
            tp_base_pri: 0,
            tp_delta_pri: 0,
            dw_flags: 0,
        };
        let mut resumed = 0usize;
        let mut first_err: Option<io::Error> = None;
        let mut has_entry = unsafe { Thread32First(snap, &mut entry) } != 0;
        while has_entry {
            if entry.th32_owner_process_id == pid {
                let th = unsafe { OpenThread(THREAD_SUSPEND_RESUME, 0, entry.th32_thread_id) };
                if th.is_null() {
                    first_err.get_or_insert_with(io::Error::last_os_error);
                } else {
                    let prev = unsafe { ResumeThread(th) };
                    unsafe {
                        let _ = CloseHandle(th);
                    }
                    if prev == u32::MAX {
                        first_err.get_or_insert_with(io::Error::last_os_error);
                    } else {
                        resumed += 1;
                    }
                }
            }
            entry.dw_size = std::mem::size_of::<ThreadEntry32>() as u32;
            has_entry = unsafe { Thread32Next(snap, &mut entry) } != 0;
        }
        unsafe {
            let _ = CloseHandle(snap);
        }
        if resumed == 0 {
            return Err(first_err.unwrap_or_else(|| {
                io::Error::new(
                    io::ErrorKind::Other,
                    "failed to resume suspended child thread",
                )
            }));
        }
        Ok(())
    }

    impl Drop for WindowsJob {
        fn drop(&mut self) {
            unsafe {
                let _ = CloseHandle(self.0);
            }
        }
    }
}

struct Process {
    child: Option<Child>,
    exit_status: Option<std::process::ExitStatus>,
    reaped: bool,
    #[cfg(windows)]
    job: Option<win_job::WindowsJob>,
}
impl Process {
    fn spawn(cmd: &mut Command) -> io::Result<Self> {
        Self::spawn_with_options(cmd, false, false)
    }
    fn spawn_prepared(prepared: &mut PreparedDoorCommand) -> io::Result<Self> {
        Self::spawn_with_options(
            &mut prepared.command,
            prepared.pgid_configured,
            prepared.deny_child_processes,
        )
    }
    fn spawn_with_options(
        cmd: &mut Command,
        pgid_configured: bool,
        deny_child_processes: bool,
    ) -> io::Result<Self> {
        #[cfg(not(windows))]
        let _ = deny_child_processes;
        #[cfg(unix)]
        if !pgid_configured {
            use std::os::unix::process::CommandExt;
            // Place child in its own process group (pgid == child pid) so teardown kills
            // the child AND any grandchildren inheriting stdin/stdout pipes.
            unsafe {
                cmd.pre_exec(|| {
                    if libc::setpgid(0, 0) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
        }
        #[cfg(not(unix))]
        let _ = pgid_configured;
        #[cfg(windows)]
        {
            use std::os::windows::process::CommandExt;
            // Spawn suspended so the child cannot execute or spawn descendants before
            // Job Object ownership is established.
            cmd.creation_flags(win_job::CREATE_SUSPENDED);
        }
        let mut child = cmd.spawn()?;
        #[cfg(windows)]
        let job = {
            let job = match win_job::WindowsJob::create_and_assign(&child, deny_child_processes) {
                Ok(job) => job,
                Err(err) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(err);
                }
            };
            if let Err(err) = win_job::resume_process_threads(child.id()) {
                job.terminate();
                let _ = child.kill();
                let _ = child.wait();
                return Err(err);
            }
            Some(job)
        };
        #[cfg(not(windows))]
        let _ = &mut child;
        Ok(Self {
            child: Some(child),
            exit_status: None,
            reaped: false,
            #[cfg(windows)]
            job,
        })
    }
    fn id(&self) -> u32 {
        self.child.as_ref().map_or(0, Child::id)
    }
    fn kill_process_group(&self) {
        #[cfg(windows)]
        if let Some(job) = &self.job {
            // Works reliably even after `has_exited()` reaped the direct child handle.
            job.terminate();
        }
        if self.reaped {
            return;
        }
        let Some(child) = self.child.as_ref() else {
            return;
        };
        let pid = child.id();
        #[cfg(unix)]
        if let Ok(pgid) = libc::pid_t::try_from(pid) {
            if pgid > 0 {
                // Direct child has not been reaped yet, so pgid cannot have been recycled.
                unsafe {
                    let _ = libc::kill(-pgid, libc::SIGKILL);
                }
            }
        }
        #[cfg(not(unix))]
        {
            let _ = pid;
        }
    }
    /// Non-reaping liveness check on Unix (`WNOWAIT`) so the child PID/PGID remains pinned
    /// until `kill_process_group()` / `terminate_until()` runs; cross-platform `try_wait`
    /// fallback on non-Unix platforms (e.g. Windows) caches the exit status cleanly.
    fn has_exited(&mut self) -> io::Result<bool> {
        if self.reaped || self.exit_status.is_some() {
            return Ok(true);
        }
        let Some(child) = self.child.as_mut() else {
            return Ok(true);
        };
        #[cfg(unix)]
        {
            if let Ok(pid) = libc::pid_t::try_from(child.id()) {
                let mut siginfo: libc::siginfo_t = unsafe { std::mem::zeroed() };
                let rc = unsafe {
                    libc::waitid(
                        libc::P_PID,
                        pid as libc::id_t,
                        &mut siginfo,
                        libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
                    )
                };
                if rc == 0 {
                    return Ok(unsafe { siginfo.si_pid() != 0 });
                }
            }
            Ok(false)
        }
        #[cfg(not(unix))]
        {
            if let Some(status) = child.try_wait()? {
                self.exit_status = Some(status);
                self.reaped = true;
                self.child = None;
                return Ok(true);
            }
            Ok(false)
        }
    }
    fn reap_exited(&mut self) -> io::Result<std::process::ExitStatus> {
        if let Some(status) = self.exit_status {
            return Ok(status);
        }
        let Some(mut child) = self.child.take() else {
            return Err(error("cli-exited"));
        };
        let status = child.wait()?;
        self.exit_status = Some(status);
        self.reaped = true;
        Ok(status)
    }
    fn kill_process_group_before_reap(&mut self) {
        #[cfg(windows)]
        if let Some(job) = &self.job {
            job.terminate();
        }
        if self.reaped {
            return;
        }
        let Some(child) = self.child.as_ref() else {
            return;
        };
        let pid = child.id();
        #[cfg(unix)]
        if let Ok(pgid) = libc::pid_t::try_from(pid) {
            if pgid > 0 {
                // Direct child has not been waited yet, so pgid cannot have been recycled.
                unsafe {
                    let _ = libc::kill(-pgid, libc::SIGKILL);
                }
            }
        }
    }
    fn terminate_until(&mut self, deadline: Instant) {
        self.kill_process_group_before_reap();
        if self.reaped {
            return;
        }
        let Some(child) = self.child.as_mut() else {
            self.reaped = true;
            return;
        };
        #[cfg(windows)]
        let pid = child.id();
        #[cfg(windows)]
        {
            if let Ok(mut killer) = Command::new("taskkill")
                .args(["/PID", &pid.to_string(), "/T", "/F"])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
            {
                while Instant::now() < deadline {
                    if killer.try_wait().ok().flatten().is_some() {
                        break;
                    }
                    thread::sleep(Duration::from_millis(5));
                }
                let _ = killer.kill();
                let _ = killer.try_wait();
            }
        }
        let _ = child.kill();
        loop {
            match child.try_wait() {
                Ok(Some(_)) => {
                    self.reaped = true;
                    self.child = None;
                    break;
                }
                Ok(None) | Err(_) => {
                    if Instant::now() >= deadline {
                        break;
                    }
                    thread::sleep(Duration::from_millis(5));
                }
            }
        }
    }
}
impl Drop for Process {
    fn drop(&mut self) {
        self.terminate_until(Instant::now() + TEARDOWN_WAIT_BUDGET);
        // If the child is still unreaped after the teardown budget expires, transfer it
        // to a background reaper thread so no zombie is leaked while keeping Drop bounded.
        if !self.reaped {
            if let Some(mut child) = self.child.take() {
                let _ = thread::Builder::new()
                    .name("pdd-child-reaper".into())
                    .spawn(move || {
                        let _ = child.kill();
                        let _ = child.wait();
                    });
            }
        }
    }
}

pub struct Http {
    child: Mutex<Process>,
    host: Executor,
    client: Client,
    base: String,
}
impl Http {
    pub(super) fn wait(self) -> io::Result<i32> {
        loop {
            {
                let mut proc = self.child.lock().map_err(|_| error("http-exited"))?;
                if proc.has_exited()? {
                    // Kill any surviving worker processes in the server's process group
                    // BEFORE reaping the parent leader (while its pgid cannot be recycled).
                    proc.kill_process_group_before_reap();
                    return Ok(proc.reap_exited()?.code().unwrap_or(1));
                }
            }
            self.host.check()?;
            std::thread::sleep(Duration::from_millis(250));
        }
    }

    fn url(&self, path: &str) -> io::Result<String> {
        self.host.check()?;
        if !path.starts_with('/') {
            return Err(error("invalid-path"));
        }
        Ok(format!("{}{path}", self.base))
    }
    pub fn request(&self, path: &str, body: Option<&Value>) -> io::Result<Value> {
        if self
            .child
            .lock()
            .map_err(|_| error("http-exited"))?
            .has_exited()?
        {
            return Err(error("http-exited"));
        }
        let url = self.url(path)?;
        let request = match body {
            Some(v) => self.client.post(url).json(v),
            None => self.client.get(url),
        };
        let resp = request
            .send()
            .and_then(|r| r.error_for_status())
            .map_err(io::Error::other)?;
        let bytes = read_bounded_with_code(resp, MAX_HTTP_RESPONSE_BYTES, "http-response-limit")?;
        serde_json::from_slice(&bytes).map_err(io::Error::other)
    }
    pub fn request_raw(&self, path: &str, body: Option<&Value>) -> io::Result<(u16, Value)> {
        if self
            .child
            .lock()
            .map_err(|_| error("http-exited"))?
            .has_exited()?
        {
            return Err(error("http-exited"));
        }
        let url = self.url(path)?;
        let request = match body {
            Some(v) => self.client.post(url).json(v),
            None => self.client.get(url),
        };
        let resp = request.send().map_err(io::Error::other)?;
        let status = resp.status().as_u16();
        let bytes = read_bounded_with_code(resp, MAX_HTTP_RESPONSE_BYTES, "http-response-limit")?;
        let body_val = serde_json::from_slice(&bytes)
            .unwrap_or_else(|_| Value::String(String::from_utf8_lossy(&bytes).into_owned()));
        Ok((status, body_val))
    }
    pub fn load(&self, state: &Value) -> io::Result<Value> {
        self.request("/state.load", Some(state))
    }
    pub fn dump(&self) -> io::Result<Value> {
        self.request("/state.dump", None)
    }
    pub fn restart(self, next: Executor, port: u16, ready: &str) -> io::Result<Self> {
        drop(self);
        next.http(port, ready)
    }
}

// Decode the envelope before converting it to a JSON map. Deserializing straight
// into Value would silently retain the last of two conflicting frame IDs.
#[derive(serde::Deserialize, serde::Serialize)]
#[serde(untagged, deny_unknown_fields)]
enum DoorFrame {
    SetupOk {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        v: Option<String>,
        setup_ok: bool,
    },
    Ready {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        v: Option<String>,
        ready: bool,
    },
    SetupError {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        v: Option<String>,
        error: Value,
    },
    Result {
        id: u64,
        result: Value,
    },
    Error {
        id: u64,
        error: Value,
    },
    Invoke {
        id: u64,
        invoke: Value,
    },
    Port {
        id: u64,
        port: Value,
    },
}

struct BoundedVecWriter {
    buf: Vec<u8>,
    max_len: usize,
}
impl BoundedVecWriter {
    fn new(max_len: usize) -> Self {
        Self {
            buf: Vec::with_capacity(max_len.min(4096)),
            max_len,
        }
    }
}
impl Write for BoundedVecWriter {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        if self.buf.len().saturating_add(data.len()) > self.max_len {
            return Err(error("door-invalid-frame"));
        }
        self.buf.extend_from_slice(data);
        Ok(data.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(super) struct Wire {
    process: Process,
    host: Executor,
    write_tx: Option<mpsc::SyncSender<Vec<u8>>>,
    write_ack: Option<mpsc::Receiver<io::Result<()>>>,
    lines: Option<mpsc::Receiver<io::Result<Value>>>,
    writer_done: Option<mpsc::Receiver<()>>,
    writer_thread: Option<thread::JoinHandle<()>>,
    reader_done: Option<mpsc::Receiver<()>>,
    reader_thread: Option<thread::JoinHandle<()>>,
    timeout: Duration,
    setup_done: bool,
    broken: bool,
}
impl Wire {
    pub fn new(host: Executor, kind: &str) -> io::Result<Self> {
        Self::with_timeout(host, kind, Duration::from_secs(5))
    }
    pub fn with_timeout(host: Executor, kind: &str, timeout: Duration) -> io::Result<Self> {
        let mut process = if kind == "door" {
            let mut prepared = host.start_door()?;
            prepared
                .command
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null());
            Process::spawn_prepared(&mut prepared)?
        } else {
            let mut cmd = host.start(kind)?;
            cmd.stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null());
            Process::spawn(&mut cmd)?
        };
        let door = kind == "door";
        let mut stdin = process.child.as_mut().unwrap().stdin.take().unwrap();
        let mut reader = BufReader::new(process.child.as_mut().unwrap().stdout.take().unwrap());

        let (write_tx, write_rx) = mpsc::sync_channel::<Vec<u8>>(1);
        let (write_ack_tx, write_ack) = mpsc::sync_channel::<io::Result<()>>(1);
        let (writer_done_tx, writer_done) = mpsc::sync_channel::<()>(1);
        let writer_thread = thread::spawn(move || {
            while let Ok(bytes) = write_rx.recv() {
                let res = stdin.write_all(&bytes).and_then(|()| stdin.flush());
                let failed = res.is_err();
                if write_ack_tx.send(res).is_err() || failed {
                    break;
                }
            }
            drop(stdin);
            let _ = writer_done_tx.send(());
        });

        let (tx, lines) = mpsc::sync_channel(1);
        let (reader_done_tx, reader_done) = mpsc::sync_channel::<()>(1);
        let reader_thread = thread::spawn(move || {
            loop {
                let mut line = vec![];
                if !matches!(
                    reader
                        .by_ref()
                        .take((MAX_WIRE_FRAME_BYTES + 1) as u64)
                        .read_until(b'\n', &mut line),
                    Ok(1..=MAX_WIRE_FRAME_BYTES)
                ) || !line.ends_with(b"\n")
                {
                    break;
                }
                let decoded = if door {
                    serde_json::from_slice::<DoorFrame>(&line).and_then(serde_json::to_value)
                } else {
                    serde_json::from_slice(&line)
                };
                if tx
                    .send(decoded.map_err(|_| error("door-invalid-frame")))
                    .is_err()
                {
                    break;
                }
            }
            drop(reader);
            let _ = reader_done_tx.send(());
        });

        Ok(Self {
            process,
            host,
            write_tx: Some(write_tx),
            write_ack: Some(write_ack),
            lines: Some(lines),
            writer_done: Some(writer_done),
            writer_thread: Some(writer_thread),
            reader_done: Some(reader_done),
            reader_thread: Some(reader_thread),
            timeout,
            setup_done: false,
            broken: false,
        })
    }
    pub fn timeout(&self) -> Duration {
        self.timeout
    }
    pub fn pid(&self) -> u32 {
        self.process.id()
    }
    pub fn requires_setup(&self) -> bool {
        self.host.is_bundled_door()
    }
    pub fn is_setup_done(&self) -> bool {
        self.setup_done
    }
    pub fn mark_setup_done(&mut self) {
        self.setup_done = true;
    }
    fn abort_on_timeout(&mut self) -> io::Error {
        self.broken = true;
        self.write_tx.take();
        self.write_ack.take();
        self.lines.take();
        self.process
            .terminate_until(Instant::now() + TEARDOWN_WAIT_BUDGET);
        error("door-timeout")
    }
    pub fn send_until(&mut self, frame: Value, deadline: Instant) -> io::Result<()> {
        self.host.check()?;
        if self.broken {
            return Err(error("door-invalid-frame"));
        }
        // Serialize through a bounded writer so oversized frames fail without unbounded allocation.
        let mut writer = BoundedVecWriter::new(MAX_WIRE_FRAME_BYTES);
        serde_json::to_writer(&mut writer, &frame).map_err(|_| error("door-invalid-frame"))?;
        writer.write_all(b"\n")?;
        let bytes = writer.buf;

        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return Err(self.abort_on_timeout());
        };
        if remaining.is_zero() {
            return Err(self.abort_on_timeout());
        }
        let Some(tx) = self.write_tx.as_ref() else {
            self.broken = true;
            return Err(error("door-invalid-frame"));
        };
        if tx.send(bytes).is_err() {
            self.broken = true;
            return Err(error("door-invalid-frame"));
        }
        let Some(ack) = self.write_ack.as_ref() else {
            self.broken = true;
            return Err(error("door-invalid-frame"));
        };
        match ack.recv_timeout(remaining) {
            Ok(Ok(())) => Ok(()),
            Ok(Err(_)) => {
                self.broken = true;
                Err(error("door-invalid-frame"))
            }
            Err(mpsc::RecvTimeoutError::Timeout) => Err(self.abort_on_timeout()),
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                self.broken = true;
                Err(error("door-invalid-frame"))
            }
        }
    }
    pub fn read_until(&mut self, deadline: Instant) -> io::Result<Value> {
        if self.broken {
            return Err(error("door-invalid-frame"));
        }
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return Err(self.abort_on_timeout());
        };
        if remaining.is_zero() {
            return Err(self.abort_on_timeout());
        }
        let Some(lines) = self.lines.as_ref() else {
            self.broken = true;
            return Err(error("door-invalid-frame"));
        };
        match lines.recv_timeout(remaining) {
            Ok(frame) => frame,
            Err(mpsc::RecvTimeoutError::Timeout) => Err(self.abort_on_timeout()),
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                self.broken = true;
                Err(error("door-invalid-frame"))
            }
        }
    }
    pub fn send(&mut self, frame: Value) -> io::Result<()> {
        let deadline = Instant::now() + self.timeout;
        self.send_until(frame, deadline)
    }
}
impl Drop for Wire {
    fn drop(&mut self) {
        let teardown_deadline = Instant::now() + TEARDOWN_WAIT_BUDGET;
        // Release channels first so blocked worker sends wake up immediately.
        self.write_tx.take();
        self.write_ack.take();
        self.lines.take();
        // Kill the entire process group (child + grandchildren) within the shared teardown budget.
        self.process.terminate_until(teardown_deadline);
        // Bound joins within the same shared teardown budget.
        if let Some(done) = self.writer_done.take() {
            let rem = teardown_deadline.saturating_duration_since(Instant::now());
            if done.recv_timeout(rem).is_ok() {
                if let Some(h) = self.writer_thread.take() {
                    let _ = h.join();
                }
            }
        }
        if let Some(done) = self.reader_done.take() {
            let rem = teardown_deadline.saturating_duration_since(Instant::now());
            if done.recv_timeout(rem).is_ok() {
                if let Some(h) = self.reader_thread.take() {
                    let _ = h.join();
                }
            }
        }
    }
}

pub struct Mcp {
    wire: Wire,
    id: u64,
}
impl Mcp {
    pub fn send_raw(&mut self, frame: Value) -> io::Result<()> {
        self.wire.send(frame)
    }
    pub fn notify(&mut self, method: &str, params: Value) -> io::Result<()> {
        self.wire
            .send(json!({"jsonrpc":"2.0","method":method,"params":params}))
    }
    pub fn request(&mut self, method: &str, params: Value) -> io::Result<Value> {
        self.request_with_events(method, params, |_, _| Ok(()))
    }
    pub fn request_with_events(
        &mut self,
        method: &str,
        params: Value,
        mut on_event: impl FnMut(&Value, &mut dyn FnMut(Value) -> io::Result<()>) -> io::Result<()>,
    ) -> io::Result<Value> {
        self.id += 1;
        let mut deadline = Instant::now() + self.wire.timeout();
        self.wire.send_until(
            json!({"jsonrpc":"2.0","id":self.id,"method":method,"params":params}),
            deadline,
        )?;
        for _ in 0..256 {
            let reply = self.wire.read_until(deadline)?;
            if reply["jsonrpc"] != "2.0" {
                break;
            }
            if reply["method"].is_string() {
                let wire = &mut self.wire;
                let mut send_back = |msg: Value| -> io::Result<()> {
                    let dl = Instant::now() + wire.timeout();
                    wire.send_until(msg, dl)
                };
                on_event(&reply, &mut send_back)?;
                deadline = Instant::now() + self.wire.timeout();
                continue;
            }
            if reply["id"] == self.id
                && (reply.get("result").is_some() ^ reply.get("error").is_some())
            {
                return Ok(reply);
            }
            break;
        }
        Err(error("invalid-json-rpc"))
    }
    /// Full-duplex JSON-RPC 2.0 relay between parent stdio and the local MCP server.
    /// Supports concurrent/out-of-order client requests, server->client requests, and
    /// server notifications without deadlocking while supervising workspace freshness.
    pub fn relay(mut self) -> io::Result<i32> {
        use std::io::BufRead;
        let is_valid_frame = |frame: &Value| -> bool {
            if frame.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
                return false;
            }
            if frame.get("method").and_then(Value::as_str).is_some() {
                true
            } else {
                frame.get("id").is_some()
                    && (frame.get("result").is_some() ^ frame.get("error").is_some())
            }
        };
        let (stdin_tx, stdin_rx) = mpsc::channel::<io::Result<String>>();
        thread::spawn(move || {
            let stdin = io::stdin();
            for line in stdin.lock().lines() {
                if stdin_tx.send(line).is_err() {
                    break;
                }
            }
        });
        let mut pending_ids: Vec<Value> = Vec::new();
        let mut pending_writes: std::collections::VecDeque<Vec<u8>> =
            std::collections::VecDeque::new();
        let mut write_in_flight = false;
        let mut stdin_eof = false;
        let mut eof_deadline: Option<Instant> = None;
        let mut drain_deadline: Option<Instant> = None;
        loop {
            self.wire.host.check()?;
            let mut progressed = false;

            if !stdin_eof {
                loop {
                    match stdin_rx.try_recv() {
                        Ok(Ok(line)) => {
                            progressed = true;
                            let frame: Value = serde_json::from_str(&line)?;
                            if !is_valid_frame(&frame) {
                                return Err(error("invalid-json-rpc"));
                            }
                            if frame.get("method").and_then(Value::as_str).is_some() {
                                if let Some(id) = frame.get("id") {
                                    pending_ids.push(id.clone());
                                }
                            }
                            let mut writer = BoundedVecWriter::new(MAX_WIRE_FRAME_BYTES);
                            serde_json::to_writer(&mut writer, &frame)
                                .map_err(|_| error("door-invalid-frame"))?;
                            writer.write_all(b"\n")?;
                            pending_writes.push_back(writer.buf);
                        }
                        Ok(Err(e)) => return Err(e),
                        Err(mpsc::TryRecvError::Empty) => break,
                        Err(mpsc::TryRecvError::Disconnected) => {
                            stdin_eof = true;
                            if pending_ids.is_empty()
                                && pending_writes.is_empty()
                                && !write_in_flight
                            {
                                self.wire.write_tx.take();
                                drain_deadline = Some(Instant::now() + self.wire.timeout());
                            } else {
                                eof_deadline = Some(Instant::now() + self.wire.timeout());
                            }
                            break;
                        }
                    }
                }
            }

            // Pump queued client writes asynchronously so a large outbound request can never
            // deadlock against a large inbound server reply on bounded OS pipes.
            if write_in_flight {
                let ack_res = match self.wire.write_ack.as_ref() {
                    Some(ack) => ack.try_recv(),
                    None => Err(mpsc::TryRecvError::Disconnected),
                };
                match ack_res {
                    Ok(Ok(())) => {
                        write_in_flight = false;
                        progressed = true;
                    }
                    Ok(Err(_)) | Err(mpsc::TryRecvError::Disconnected) => {
                        self.wire.broken = true;
                        return Err(error("door-invalid-frame"));
                    }
                    Err(mpsc::TryRecvError::Empty) => {}
                }
            }
            if !write_in_flight {
                if let Some(bytes) = pending_writes.pop_front() {
                    let Some(tx) = self.wire.write_tx.as_ref() else {
                        self.wire.broken = true;
                        return Err(error("door-invalid-frame"));
                    };
                    match tx.try_send(bytes) {
                        Ok(()) => {
                            write_in_flight = true;
                            progressed = true;
                        }
                        Err(mpsc::TrySendError::Full(bytes)) => {
                            pending_writes.push_front(bytes);
                        }
                        Err(mpsc::TrySendError::Disconnected(_)) => {
                            self.wire.broken = true;
                            return Err(error("door-invalid-frame"));
                        }
                    }
                }
            }
            if stdin_eof
                && pending_ids.is_empty()
                && pending_writes.is_empty()
                && !write_in_flight
                && drain_deadline.is_none()
            {
                self.wire.write_tx.take();
                drain_deadline = Some(Instant::now() + self.wire.timeout());
            }

            loop {
                let recv = match self.wire.lines.as_ref() {
                    Some(rx) => rx.try_recv(),
                    None => Err(mpsc::TryRecvError::Disconnected),
                };
                match recv {
                    Ok(Ok(frame)) => {
                        progressed = true;
                        if !is_valid_frame(&frame) {
                            return Err(error("invalid-json-rpc"));
                        }
                        if frame.get("method").is_none() {
                            if let Some(id) = frame.get("id") {
                                if let Some(pos) = pending_ids.iter().position(|p| p == id) {
                                    pending_ids.remove(pos);
                                }
                            }
                        }
                        println!("{frame}");
                        io::stdout().flush()?;
                        if stdin_eof
                            && pending_ids.is_empty()
                            && pending_writes.is_empty()
                            && !write_in_flight
                            && drain_deadline.is_none()
                        {
                            self.wire.write_tx.take();
                            drain_deadline = Some(Instant::now() + self.wire.timeout());
                        }
                    }
                    Ok(Err(e)) => return Err(e),
                    Err(mpsc::TryRecvError::Empty) => break,
                    Err(mpsc::TryRecvError::Disconnected) => {
                        if !pending_ids.is_empty() || !pending_writes.is_empty() || write_in_flight
                        {
                            return Err(error("door-invalid-frame"));
                        }
                        let wait_deadline = Instant::now() + self.wire.timeout();
                        while Instant::now() < wait_deadline {
                            if self.wire.process.has_exited().unwrap_or(false) {
                                break;
                            }
                            thread::sleep(Duration::from_millis(5));
                        }
                        if self.wire.process.has_exited().unwrap_or(false) {
                            self.wire.process.kill_process_group_before_reap();
                            let status = self.wire.process.reap_exited()?;
                            return Ok(status.code().unwrap_or(1));
                        }
                        if !stdin_eof {
                            return Err(error("mcp-closed"));
                        }
                        return Ok(0);
                    }
                }
            }

            if stdin_eof {
                if pending_ids.is_empty() && pending_writes.is_empty() && !write_in_flight {
                    if !progressed && drain_deadline.is_some_and(|dl| Instant::now() >= dl) {
                        if self.wire.process.has_exited().unwrap_or(false) {
                            self.wire.process.kill_process_group_before_reap();
                            let status = self.wire.process.reap_exited()?;
                            return Ok(status.code().unwrap_or(1));
                        }
                        return Ok(0);
                    }
                } else if eof_deadline.is_some_and(|dl| Instant::now() >= dl) {
                    return Err(self.wire.abort_on_timeout());
                }
            }

            if !progressed {
                thread::sleep(Duration::from_millis(5));
            }
        }
    }
}

#[cfg(test)]
mod versioned_python_stem_tests {
    use super::*;

    #[test]
    fn versioned_python_stem_detection() {
        assert!(is_versioned_python_stem("python3.12"));
        assert!(is_versioned_python_stem("python312"));
        assert!(is_versioned_python_stem("python3.8"));
        assert!(!is_versioned_python_stem("python3"));
        assert!(!is_versioned_python_stem("python3."));
        assert!(!is_versioned_python_stem("python3.12a"));
        assert!(!is_versioned_python_stem("node"));
        for exe in ["python3.12.exe", "python312.exe", "python3.12", "python3"] {
            let args = vec![
                exe.to_owned(),
                "-u".to_owned(),
                "door-v2-py.py".to_owned(),
                "--root".to_owned(),
                ".".to_owned(),
                "app.py".to_owned(),
            ];
            assert_eq!(artifact_index_for(&args), Some(2), "exe={exe}");
        }
    }

    #[test]
    fn dotnet_artifact_and_csharp_door_detection() {
        let dll_args = vec![
            "dotnet".to_owned(),
            "obj/pdd-door/out/pdd_door.dll".to_owned(),
        ];
        assert_eq!(artifact_index_for(&dll_args), Some(1));
        assert!(is_csharp_door_binary("door", &[], &dll_args));

        let exec_args = vec![
            "dotnet".to_owned(),
            "exec".to_owned(),
            "--roll-forward".to_owned(),
            "LatestMajor".to_owned(),
            "obj/pdd-door/out/pdd_door.dll".to_owned(),
        ];
        assert_eq!(artifact_index_for(&exec_args), Some(4));
        assert!(is_csharp_door_binary("door", &[], &exec_args));

        let apphost_args = vec!["obj/pdd-door/out/pdd_door".to_owned()];
        assert!(is_csharp_door_binary("door", &[], &apphost_args));

        let build_args = vec![
            "pdd".to_owned(),
            crate::code_jit::DOOR_BUILD_CSHARP_ARG.to_owned(),
        ];
        assert!(is_csharp_door_binary(
            "door",
            &build_args,
            &["obj/pdd-door-custom/out/pdd_door".to_owned()]
        ));

        let run_args = vec!["dotnet".to_owned(), "run".to_owned()];
        assert_eq!(artifact_index_for(&run_args), None);
        assert!(!is_csharp_door_binary("door", &[], &run_args));

        let dotnet_dd_run = vec!["dotnet".to_owned(), "--".to_owned(), "run".to_owned()];
        assert_eq!(artifact_index_for(&dotnet_dd_run), None);

        let dotnet_dd_dll = vec![
            "dotnet".to_owned(),
            "--".to_owned(),
            "obj/pdd-door/out/pdd_door.dll".to_owned(),
        ];
        assert_eq!(artifact_index_for(&dotnet_dd_dll), Some(2));
        assert!(is_csharp_door_binary("door", &[], &dotnet_dd_dll));

        let node_dd_script = vec!["node".to_owned(), "--".to_owned(), "app.mjs".to_owned()];
        assert_eq!(artifact_index_for(&node_dd_script), Some(2));
        let py_dd_script = vec![
            "python3".to_owned(),
            "--".to_owned(),
            "door-v2-py.py".to_owned(),
        ];
        assert_eq!(artifact_index_for(&py_dd_script), Some(2));
    }

    #[test]
    fn go_door_binary_detection() {
        assert!(is_go_door_binary(
            "door",
            &["pdd".into(), crate::code_jit::DOOR_BUILD_GO_ARG.into()],
            &["./custom_bin".into()]
        ));
        assert!(is_go_door_binary(
            "door",
            &[],
            &["./target/pdd-door-go/bin/pdd_door".into()]
        ));
        assert!(is_go_door_binary(
            "door",
            &[],
            &[r"target\pdd-door-go\bin\pdd_door.exe".into()]
        ));
        assert!(!is_go_door_binary(
            "door",
            &["python3".into(), crate::code_jit::DOOR_BUILD_GO_ARG.into()],
            &["python3".into(), "legacy.py".into()]
        ));
        assert!(!is_go_door_binary(
            "cli",
            &["pdd".into(), crate::code_jit::DOOR_BUILD_GO_ARG.into()],
            &["./target/pdd-door-go/bin/pdd_door".into()]
        ));
    }
}

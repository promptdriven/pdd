// Prompt: prompts/autopilot/rust-machine-config.prompt.md

use crate::cli::{AutopilotCommandInput, AutopilotCommandReply};
use crate::cli_helpers::{flag_bool, flag_str, make_reply};
use crate::parallel::{read_live_machine_observation, ResourceLimits};
use crate::providers::run_bounded_subprocess;
use crate::runner::build_child_env;
use crate::workflow::LoadedWorkflow;
use pdd_infra::fs_safe::{assert_safe_private_dir, read_bounded_utf8, write_atomic_private};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, IsTerminal, Write};
use std::path::{Path, PathBuf};

type Env = BTreeMap<String, String>;
const ROLES: [&str; 4] = ["intake", "builder", "reviewer", "fast"];

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Cli {
    name: &'static str,
    kind: &'static str,
    family: &'static str,
    bin_path: PathBuf,
    logged_in_hint: bool,
    account_pool: bool,
    sign_in_command: &'static str,
}

fn home(env: &Env) -> PathBuf {
    env.get("HOME")
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn env_path(env: &Env, key: &str) -> Option<PathBuf> {
    env.get(key)
        .map(|s| s.trim())
        .filter(|s| !s.is_empty() && !s.chars().any(char::is_control))
        .map(PathBuf::from)
}

fn config_path(env: &Env) -> PathBuf {
    let home = home(env);
    if let Some(path) = env_path(env, "PDD_MACHINE_CONFIG") {
        return home.join(path);
    }
    env_path(env, "XDG_CONFIG_HOME")
        .filter(|path| path.is_absolute())
        .unwrap_or_else(|| home.join(".config"))
        .join("pdd/machine.json")
}

fn resolve_worktree_root(config: &mut Value, relative_to: &Path) {
    if let Some(root) = config["worktree_root"]
        .as_str()
        .filter(|root| !root.is_empty())
    {
        config["worktree_root"] = json!(relative_to.join(root));
    }
}

fn executable(env: &Env, name: &str) -> Option<PathBuf> {
    let path = Path::new(name);
    let executable_file = |candidate: &Path| {
        fs::metadata(candidate).is_ok_and(|meta| {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                meta.is_file() && meta.permissions().mode() & 0o111 != 0
            }
            #[cfg(not(unix))]
            meta.is_file()
        })
    };
    if !valid_command(name) {
        return None;
    }
    if path.is_absolute() {
        return executable_file(path).then(|| path.to_path_buf());
    }
    std::env::split_paths(env.get("PATH")?)
        .filter(|dir| !dir.as_os_str().is_empty())
        .map(|dir| dir.join(name))
        .find(|candidate| executable_file(candidate))
}

fn valid_command(command: &str) -> bool {
    !command.is_empty()
        && !command.starts_with('-')
        && !command.chars().any(char::is_control)
        && (Path::new(command).is_absolute()
            || (!command.contains('/') && !command.chars().any(char::is_whitespace)))
}

fn probe(bin: &Path, args: &[&str], cwd: &Path, env: &Env, timeout_ms: u64) -> bool {
    let result = run_bounded_subprocess(
        &bin.to_string_lossy(),
        &args.iter().map(|arg| (*arg).to_owned()).collect::<Vec<_>>(),
        cwd,
        env,
        "",
        timeout_ms,
        None,
        100,
        32 * 1024,
        None,
        None,
    );
    let explicitly_signed_out = args == ["auth", "status"]
        && serde_json::from_str::<Value>(&result.stdout)
            .is_ok_and(|status| status["loggedIn"] == false);
    result.exit_code == Some(0)
        && !result.timed_out
        && !result.output_limit_exceeded
        && !explicitly_signed_out
}

fn detect(env: &Env, cwd: &Path, status_timeout: Option<u64>, pools: bool) -> Vec<Cli> {
    let home = home(env);
    let nonempty = |path: &Path| fs::metadata(path).is_ok_and(|m| m.is_file() && m.len() > 0);
    let codex_home = env_path(env, "CODEX_HOME").unwrap_or_else(|| home.join(".codex"));
    let claude_home = env_path(env, "CLAUDE_CONFIG_DIR").unwrap_or_else(|| home.join(".claude"));
    let gemini_home = env_path(env, "GEMINI_CLI_HOME").unwrap_or_else(|| home.clone());
    let agy_home = env_path(env, "ANTIGRAVITY_APP_DATA_DIR")
        .or_else(|| env_path(env, "AGY_HOME"))
        .unwrap_or_else(|| home.join(".gemini/antigravity-cli"));
    let claude_login = nonempty(&claude_home.join(".credentials.json"))
        || fs::read_to_string(home.join(".claude.json"))
            .ok()
            .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
            .is_some_and(|value| value.get("oauthAccount").is_some_and(|v| !v.is_null()));
    let kinds = [
        (
            "claude",
            "anthropic",
            "claude",
            claude_login,
            Some(["auth", "status"]),
            Some(("pdd-claude", "pdd accounts add --provider claude")),
        ),
        (
            "codex",
            "openai",
            "codex login",
            nonempty(&codex_home.join("auth.json")),
            Some(["login", "status"]),
            Some(("pdd-codex", "pdd accounts add --provider codex")),
        ),
        (
            "agy",
            "google",
            "agy",
            ["antigravity-oauth-token", "auth.json", "oauth_creds.json"]
                .iter()
                .any(|name| nonempty(&agy_home.join(name)))
                || nonempty(&home.join(".config/antigravity/credentials.json"))
                || (cfg!(target_os = "macos") && nonempty(&agy_home.join("jetski_state.pbtxt"))),
            None,
            Some(("pdd-agy", "pdd accounts add --provider agy")),
        ),
        (
            "gemini",
            "google",
            "gemini",
            nonempty(&gemini_home.join(".gemini/oauth_creds.json")),
            None,
            None,
        ),
    ];
    let mut result = Vec::new();
    let mut pool_env = env.clone();
    pool_env.insert("PDD_USE_JS".into(), "0".into());
    pool_env.insert("PDD_REQUIRE_RUST".into(), "1".into());
    for (kind, family, sign_in_command, hint, auth, wrapper) in kinds {
        if let Some(bin_path) = executable(env, kind) {
            let logged_in_hint = status_timeout.zip(auth).map_or(hint, |(timeout, args)| {
                probe(
                    &bin_path,
                    &args,
                    cwd,
                    &build_child_env(env, Some(env), Some(kind)),
                    timeout,
                )
            });
            result.push(Cli {
                name: kind,
                kind,
                family,
                bin_path,
                logged_in_hint,
                account_pool: false,
                sign_in_command,
            });
        }
        if let Some((name, sign_in_command)) = wrapper.filter(|_| pools) {
            if let Some(bin_path) = executable(env, name) {
                let logged_in_hint = probe(&bin_path, &["--pdd-status"], cwd, &pool_env, 2500);
                result.push(Cli {
                    name,
                    kind,
                    family,
                    bin_path,
                    logged_in_hint,
                    account_pool: true,
                    sign_in_command,
                });
            }
        }
    }
    result
}

fn profile(raw: &str) -> Result<&'static str, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "personal" | "personal computer" | "laptop" => Ok("personal"),
        "server" | "vm" | "dedicated server" => Ok("server"),
        "custom" => Ok("custom"),
        _ => Err("profile must be personal, server or custom".into()),
    }
}

fn profile_label(profile: &str) -> &str {
    match profile {
        "personal" => "Personal computer",
        "server" => "Dedicated server",
        _ => profile,
    }
}

fn default_cli<'a>(clis: &'a [Cli], saved: Option<&Value>) -> Option<&'a Cli> {
    let builder = saved.map(|config| &config["roles"]["builder"]);
    let kind = builder.and_then(|role| role["cli"].as_str());
    let command = builder.and_then(|role| role["command"].as_str()).or(kind);
    clis.iter()
        .filter(|cli| cli.logged_in_hint)
        .min_by_key(|cli| {
            (
                cli.account_pool,
                Some(cli.kind) != kind || Some(cli.name) != command,
            )
        })
}

fn default_roles(clis: &[Cli], preferred: Option<(&str, &str)>) -> Value {
    let has_plain = clis
        .iter()
        .any(|cli| cli.logged_in_hint && !cli.account_pool);
    let pool = || {
        clis.iter()
            .filter(|cli| cli.logged_in_hint && (!has_plain || !cli.account_pool))
    };
    let primary = preferred
        .or_else(|| default_cli(clis, None).map(|cli| (cli.kind, cli.name)))
        .unwrap_or(("", ""));
    let family = clis
        .iter()
        .find(|cli| cli.kind == primary.0)
        .map(|cli| cli.family);
    let reviewer = pool()
        .filter(|cli| cli.kind != primary.0 && Some(cli.family) != family)
        .min_by_key(|cli| cli.account_pool)
        .map(|cli| (cli.kind, cli.name))
        .unwrap_or(primary);
    let fast = pool()
        .filter(|cli| matches!(cli.kind, "gemini" | "claude"))
        .min_by_key(|cli| cli.account_pool)
        .map(|cli| (cli.kind, cli.name))
        .unwrap_or(primary);
    let role = |(kind, command): (&str, &str), effort: &str| json!({"cli": kind, "command": command, "model": "", "effort": effort});
    json!({
        "intake": role(primary, "high"),
        "builder": role(primary, "medium"),
        "reviewer": role(reviewer, "high"),
        "fast": role(fast, "low")
    })
}

fn ai_status(clis: &[Cli]) -> String {
    let mut lines = Vec::new();
    for (kind, label) in [
        ("claude", "Claude"),
        ("codex", "Codex"),
        ("agy", "Antigravity"),
        ("gemini", "Gemini"),
    ] {
        let commands: Vec<_> = clis
            .iter()
            .filter(|cli| cli.kind == kind)
            .map(|cli| {
                let status = match (cli.account_pool, cli.logged_in_hint) {
                    (true, true) => "account pool ready".into(),
                    (true, false) => {
                        format!("account pool unavailable; run {}", cli.sign_in_command)
                    }
                    (false, true) => "signed in".into(),
                    (false, false) => format!("not signed in; run {}", cli.sign_in_command),
                };
                format!("{} ({status})", cli.name)
            })
            .collect();
        if !commands.is_empty() {
            lines.push(format!("{label}: {}", commands.join(", ")));
        }
    }
    lines.join("\n")
}

fn defaults(profile: &str, clis: &[Cli], env: &Env) -> Value {
    let server = profile == "server";
    json!({
        "v": 1, "profile": profile,
        "test_mode": if server { "full_local" } else { "fast_local" },
        "max_parallel_workers": if server { 6 } else { 2 },
        "check_interval_minutes": if server { 5 } else { 15 },
        "min_free_ram_gb": if server { 4 } else { 6 },
        "min_free_disk_gb": if server { 25 } else { 15 },
        "max_cpu_pct": if server { 85 } else { 60 }, "os_low_priority": !server,
        "worktree_root": env.get("PDD_WORKTREE_ROOT").map(String::as_str).unwrap_or(""),
        "allow_reset_credits": false,
        "budget": {
            "mode": "subscription", "daily_usd": if server { 150 } else { 25 },
            "per_issue_usd": if server { 15 } else { 8 }, "cooldown_minutes": 15
        },
        "roles": default_roles(clis, None),
        "metrics": {"timezone": "", "day_start": "", "window": ""}
    })
}

fn overlay(target: &mut Value, source: &Value) {
    if let (Some(target), Some(source)) = (target.as_object_mut(), source.as_object()) {
        for (name, value) in target {
            if let Some(input) = source.get(name).filter(|v| !v.is_null()) {
                overlay(value, input);
            }
        }
    } else {
        *target = source.clone();
    }
}

fn number(config: &Value, pointer: &str, low: f64, high: f64, integer: bool) -> Result<(), String> {
    if config
        .pointer(pointer)
        .and_then(Value::as_f64)
        .is_some_and(|n| (low..=high).contains(&n) && (!integer || n.fract() == 0.0))
    {
        Ok(())
    } else {
        Err(format!(
            "{} must be {}{low}..{high}",
            pointer[1..].replace('/', "."),
            if integer { "an integer " } else { "" }
        ))
    }
}

fn validate(config: &Value) -> Result<(), String> {
    if config["allow_reset_credits"] != false {
        return Err("allow_reset_credits is permanently locked to false".into());
    }
    for (pointer, low, high, integer) in [
        ("/max_parallel_workers", 1., 16., true),
        ("/check_interval_minutes", 1., 1440., true),
        ("/min_free_ram_gb", 0.25, 512., false),
        ("/min_free_disk_gb", 0.5, 4096., false),
        ("/max_cpu_pct", 10., 100., false),
        ("/budget/daily_usd", 1., 5000., false),
        ("/budget/per_issue_usd", 0.5, 500., false),
        ("/budget/cooldown_minutes", 0., 1440., true),
    ] {
        number(config, pointer, low, high, integer)?;
    }
    if !matches!(
        config["test_mode"].as_str(),
        Some("fast_local" | "full_local")
    ) {
        return Err("test_mode must be fast_local or full_local".into());
    }
    if !matches!(
        config["budget"]["mode"].as_str(),
        Some("subscription" | "api")
    ) {
        return Err("budget.mode must be subscription or api".into());
    }
    if !config["os_low_priority"].is_boolean() {
        return Err("os_low_priority must be a boolean".into());
    }
    if config["worktree_root"]
        .as_str()
        .is_none_or(|s| s.chars().any(char::is_control))
    {
        return Err("worktree_root must be a control-free string".into());
    }
    for role in ROLES {
        let command = &config["roles"][role]["command"];
        if !command.as_str().is_some_and(|command| {
            valid_command(command) || (command.is_empty() && config["roles"][role]["cli"] == "")
        }) {
            return Err(format!(
                "roles.{role}.command must be an executable name or absolute path"
            ));
        }
        for key in ["cli", "model", "effort"] {
            let good = config["roles"][role][key].as_str().is_some_and(|s| {
                !s.starts_with('-')
                    && !s.chars().any(|c| c.is_control() || c.is_whitespace())
                    && (key != "effort" || matches!(s, "" | "low" | "medium" | "high" | "xhigh"))
            });
            if !good {
                return Err(format!("roles.{role}.{key} is invalid"));
            }
        }
    }
    for key in ["timezone", "day_start", "window"] {
        if !config["metrics"][key].is_string() {
            return Err(format!("metrics.{key} must be a string"));
        }
    }
    Ok(())
}

fn read(path: &Path) -> Result<Option<Value>, String> {
    match fs::symlink_metadata(path) {
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        Ok(meta) if meta.is_file() && !meta.file_type().is_symlink() => {}
        _ => return Err("machine.json must be a readable regular file".into()),
    }
    let raw = read_bounded_utf8(path, 256 * 1024, true)
        .map_err(|err| format!("Cannot read machine.json: {err}"))?;
    let value: Value =
        serde_json::from_str(&raw).map_err(|e| format!("Invalid machine.json: {e}"))?;
    if !value.is_object() {
        return Err("machine.json must be a JSON object".into());
    }
    if value.get("allow_reset_credits").is_some_and(|v| v != false) {
        return Err("allow_reset_credits is permanently locked to false".into());
    }
    Ok(Some(value))
}

fn load(path: &Path, clis: &[Cli], env: &Env) -> Result<(Value, bool), String> {
    let raw = read(path)?;
    let selected_profile = match raw.as_ref().and_then(|v| v.get("profile")) {
        None | Some(Value::Null) => "personal",
        Some(Value::String(value)) => profile(value)?,
        _ => return Err("profile must be a string".into()),
    };
    let mut config = defaults(selected_profile, clis, env);
    if let Some(value) = &raw {
        let normalized_profile = config["profile"].clone();
        let detected_roles = config["roles"].clone();
        overlay(&mut config, value);
        if let Some(roles) = config["roles"].as_object_mut() {
            for role in ROLES {
                if roles[role]["cli"] == "" {
                    roles.get_mut(role).unwrap()["cli"] = detected_roles[role]["cli"].clone();
                }
                if value["roles"]
                    .get(role)
                    .is_some_and(|value| value.is_object() && value["command"].is_null())
                {
                    let role = roles.get_mut(role).unwrap();
                    role["command"] = role["cli"].clone();
                }
            }
        }
        config["profile"] = normalized_profile;
        config["v"] = json!(1);
    }
    validate(&config)?;
    resolve_worktree_root(&mut config, &home(env));
    Ok((config, raw.is_some()))
}

pub(crate) fn machine_settings(input: &AutopilotCommandInput<'_>) -> Result<Option<Value>, String> {
    let path = config_path(input.env);
    let check_status = input.gh.is_none() && input.stage_runner.is_none();
    let clis = detect(input.env, input.cwd, check_status.then_some(800), false);
    let (config, exists) = load(&path, &clis, input.env)?;
    Ok((exists || clis.iter().any(|cli| cli.logged_in_hint)).then_some(config))
}

pub(crate) fn ensure_bundled_provider(
    input: &AutopilotCommandInput<'_>,
    workflow: &LoadedWorkflow,
    settings: Option<&Value>,
) -> Result<(), String> {
    if workflow.source != "bundled"
        || flag_str(input.flags, &["provider", "agent"]).is_some()
        || input.stage_runner.is_some()
        || input.gh.is_some()
    {
        return Ok(());
    }
    let builder = settings.and_then(|cfg| cfg["roles"]["builder"]["cli"].as_str());
    if builder.is_some_and(|name| workflow.config.providers.entries.contains_key(name)) {
        Ok(())
    } else {
        Err("No usable Autopilot builder was found. Sign in to an installed AI CLI and run pdd autopilot setup.".into())
    }
}

pub(crate) fn configure_workflow(workflow: &mut LoadedWorkflow, settings: Option<&Value>) {
    let Some(settings) = settings else { return };
    let config = &mut workflow.config;
    if workflow.source == "bundled" {
        config.machine_roles = Some(settings["roles"].clone());
        for (role, target) in [
            ("builder", &mut config.providers.default),
            ("reviewer", &mut config.providers.reviewer),
        ] {
            if let Some(name) = settings["roles"][role]["cli"]
                .as_str()
                .filter(|name| config.providers.entries.contains_key(*name))
            {
                *target = name.into();
            }
        }
        config.max_concurrent = settings["max_parallel_workers"]
            .as_i64()
            .unwrap_or(config.max_concurrent);
    }
    if let Some(cap) = settings["budget"]["per_issue_usd"].as_f64() {
        config.max_cost_usd = config.max_cost_usd.min(cap);
    }
}

pub(crate) fn cap_limits(limits: &mut ResourceLimits, settings: Option<&Value>) {
    let Some(settings) = settings else { return };
    if let Some(profile) = settings["profile"].as_str() {
        limits.profile = profile.into();
    }
    if let Some(cap) = settings["max_parallel_workers"].as_f64() {
        limits.max_parallel = limits.max_parallel.min(cap as u32);
    }
    if let Some(min) = settings["min_free_ram_gb"].as_f64() {
        limits.min_free_ram_gb = limits.min_free_ram_gb.max(min);
    }
    if let Some(min) = settings["min_free_disk_gb"].as_f64() {
        limits.min_free_disk_gb = limits.min_free_disk_gb.max(min);
    }
    if let Some(pct) = settings["max_cpu_pct"].as_f64() {
        let cpus = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        let cap = cpus as f64 * pct / 100.;
        limits.max_cpu_load = Some(limits.max_cpu_load.unwrap_or(cap).min(cap));
    }
}

fn ask(question: &str) -> Result<String, String> {
    print!("{question} ");
    io::stdout().flush().map_err(|err| err.to_string())?;
    let mut line = String::new();
    let read = io::stdin()
        .read_line(&mut line)
        .map_err(|err| err.to_string())?;
    if read == 0 {
        Err("Setup input ended before the configuration was saved".into())
    } else {
        Ok(line.trim().to_owned())
    }
}

fn split_role_command(choice: &str) -> (&str, &str) {
    choice.split_once('@').unwrap_or((choice, choice))
}

fn set_role(config: &mut Value, role: &str, choice: &str) {
    let mut options = choice.splitn(3, ':').map(str::trim);
    if let Some(choice) = options.next() {
        let (kind, command) = split_role_command(choice);
        config["roles"][role]["cli"] = json!(kind);
        config["roles"][role]["command"] = json!(command);
    }
    for key in ["model", "effort"] {
        if let Some(value) = options.next() {
            config["roles"][role][key] = json!(value);
        }
    }
}

fn guess_kind(command: &str) -> &'static str {
    let name = Path::new(command)
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .to_ascii_lowercase();
    ["claude", "codex", "agy", "gemini"]
        .into_iter()
        .find(|kind| {
            name.split(|c: char| !c.is_ascii_alphanumeric())
                .any(|word| word == *kind)
        })
        .unwrap_or("other")
}

fn check_custom_command(
    command: &str,
    input: &AutopilotCommandInput<'_>,
) -> Result<PathBuf, String> {
    let bin = executable(input.env, command)
        .ok_or_else(|| format!("Could not find executable {command}."))?;
    let bin = input.cwd.join(bin);
    if !probe(
        &bin,
        &["--version"],
        input.cwd,
        &build_child_env(input.env, None, None),
        2500,
    ) {
        return Err(format!(
            "{command} could not complete a read-only version check."
        ));
    }
    Ok(bin)
}

fn choose_primary(
    config: &mut Value,
    clis: &[Cli],
    input: &AutopilotCommandInput<'_>,
) -> Result<(), String> {
    let primary = config["roles"]["builder"]["command"]
        .as_str()
        .unwrap_or_default();
    let choice = ask(&format!("2/3 Which AI should Autopilot use?\n{}\nPress Enter for {primary}, or type another command.", ai_status(clis)))?;
    if !choice.is_empty() {
        let known = clis
            .iter()
            .find(|cli| cli.name.eq_ignore_ascii_case(&choice));
        if let Some(cli) = known {
            if !cli.logged_in_hint {
                return Err(format!(
                    "{} is unavailable. Run {} and try setup again.",
                    cli.name, cli.sign_in_command
                ));
            }
            config["roles"] = default_roles(clis, Some((cli.kind, cli.name)));
        } else {
            let guessed = guess_kind(&choice);
            let kind = ask(&format!(
                "What kind of AI is this? (claude, codex, agy, gemini, other) [{guessed}]"
            ))?;
            let kind = if kind.is_empty() { guessed } else { &kind };
            if !matches!(kind, "claude" | "codex" | "agy" | "gemini" | "other") {
                return Err("Choose claude, codex, agy, gemini or other.".into());
            }
            let bin = check_custom_command(&choice, input)?;
            config["roles"] = default_roles(clis, Some((kind, &bin.to_string_lossy())));
        }
    }
    let builder = &config["roles"]["builder"];
    let reviewer = &config["roles"]["reviewer"];
    let suggestion = if reviewer["cli"] != builder["cli"] {
        format!(
            " Suggested reviewer is {}.",
            reviewer["command"].as_str().unwrap_or_default()
        )
    } else {
        String::new()
    };
    let overrides = ask(&format!("Use a different AI for some jobs? (builder, reviewer, intake, fast) [no].{suggestion} To customize, enter role=KIND[@COMMAND][:MODEL[:EFFORT]] choices separated by commas."))?;
    if !overrides.is_empty() && !overrides.eq_ignore_ascii_case("no") {
        for choice in overrides.split(',') {
            let (role, value) = choice
                .split_once('=')
                .ok_or("Expected role=KIND[@COMMAND][:MODEL[:EFFORT]]")?;
            let role = role.trim();
            if !ROLES.contains(&role) {
                return Err(format!("Unknown role {role}"));
            }
            set_role(config, role, value.trim());
        }
    }
    Ok(())
}

pub(crate) fn setup(
    input: &AutopilotCommandInput<'_>,
    as_json: bool,
) -> Result<AutopilotCommandReply, String> {
    let path = config_path(input.env);
    let previous = read(&path)?;
    let clis = detect(input.env, input.cwd, Some(5000), true);
    let flag = |name| flag_str(input.flags, &[name]);
    let interactive = !as_json
        && !flag_bool(input.flags, &["yes"])
        && flag("profile").is_none()
        && io::stdin().is_terminal();
    let preferred = default_cli(&clis, previous.as_ref());
    // An explicit custom builder lets a script configure a wrapper-only machine.
    let explicit = flag("builder")
        .and_then(|value| value.split(':').next())
        .and_then(|value| value.split_once('@'))
        .filter(|(_, command)| !clis.iter().any(|cli| cli.name == *command));
    let custom = if preferred.is_none() {
        explicit
            .map(|(kind, command)| check_custom_command(command, input).map(|bin| (kind, bin)))
            .transpose()?
    } else {
        None
    };
    if preferred.is_none() && custom.is_none() {
        let detail = ai_status(&clis);
        let detail = if detail.is_empty() {
            String::new()
        } else {
            format!("\n{detail}")
        };
        return Err(format!("No AI is signed in. Sign in to one first, for example, run claude or codex login. Then run setup again.{detail}"));
    }
    let mut selected = flag("profile").unwrap_or("personal").to_owned();
    if interactive {
        let answer = ask("1/3 Which machine is this? Personal computer (laptop or desktop) or Dedicated server [personal]")?;
        if !answer.is_empty() {
            selected = answer;
        }
    }
    let mut config = defaults(profile(&selected)?, &clis, input.env);
    let custom_path = custom.as_ref().map(|(_, path)| path.to_string_lossy());
    let selection = preferred.map(|cli| (cli.kind, cli.name)).or_else(|| {
        custom
            .as_ref()
            .zip(custom_path.as_deref())
            .map(|((kind, _), path)| (*kind, path))
    });
    config["roles"] = default_roles(&clis, selection);
    if interactive {
        choose_primary(&mut config, &clis, input)?;
        let default_daily = &config["budget"]["daily_usd"];
        let answer = ask(&format!("3/3 Daily limit: subscription cooldowns or api USD/day [subscription, API default ${default_daily}]"))?;
        let mut parts = answer.split_whitespace();
        if let Some(mode) = parts.next() {
            config["budget"]["mode"] = json!(mode.to_ascii_lowercase());
        }
        if let Some(amount) = parts.next() {
            config["budget"]["daily_usd"] = json!(amount
                .parse::<f64>()
                .map_err(|_| "Expected a daily dollar amount")?);
        }
        if parts.next().is_some() {
            return Err("Expected subscription or api USD/day".into());
        }
    }
    for (option, field) in [
        ("workers", "max_parallel_workers"),
        ("interval", "check_interval_minutes"),
    ] {
        if let Some(raw) = flag(option) {
            config[field] = json!(raw
                .parse::<u64>()
                .map_err(|_| format!("--{option} must be an integer"))?);
        }
    }
    if let Some(root) = flag("worktree-root") {
        config["worktree_root"] = json!(root);
    }
    if let Some(mode) = flag("budget-mode") {
        config["budget"]["mode"] = json!(mode);
    }
    if let Some(amount) = flag("daily-usd") {
        config["budget"]["daily_usd"] = json!(amount
            .parse::<f64>()
            .map_err(|_| "--daily-usd must be a number")?);
    }
    for role in ROLES {
        if let Some(choice) = flag(role) {
            set_role(&mut config, role, choice);
        }
    }
    validate(&config)?;
    resolve_worktree_root(&mut config, input.cwd);
    let raw = serde_json::to_string_pretty(&config).map_err(|e| e.to_string())?;
    let parent = path
        .parent()
        .ok_or("Machine config path has no parent directory")?;
    assert_safe_private_dir(parent, true, None, "PDD machine config")?;
    write_atomic_private(&path, format!("{raw}\n").as_bytes(), 0o700, 0o600)
        .map_err(|e| format!("Cannot save machine.json: {e}"))?;
    let note = if !interactive && clis.iter().any(|cli| !cli.logged_in_hint) {
        format!("\n{}", ai_status(&clis))
    } else {
        String::new()
    };
    Ok(make_reply(
        0,
        &format!(
            "Saved {} ({}).{note}",
            path.display(),
            profile_label(config["profile"].as_str().unwrap_or(""))
        ),
        json!({"ok": true, "path": path, "config": config, "detectedClis": clis}),
        as_json,
    ))
}

pub(crate) fn doctor(input: &AutopilotCommandInput<'_>, as_json: bool) -> AutopilotCommandReply {
    let path = config_path(input.env);
    let clis = detect(input.env, input.cwd, Some(5000), true);
    let loaded = load(&path, &clis, input.env);
    let mut checks = Vec::new();
    let mut add = |name: &str, ok: bool, detail: String| {
        checks.push(json!({"name": name, "ok": ok, "detail": detail}))
    };
    match &loaded {
        Ok((config, true)) => add(
            "machine-config",
            true,
            format!(
                "{} ({})",
                path.display(),
                profile_label(config["profile"].as_str().unwrap_or(""))
            ),
        ),
        Ok(_) => add(
            "machine-config",
            true,
            "Using Personal computer defaults. Run pdd autopilot setup to save.".into(),
        ),
        Err(e) => add("machine-config", false, e.clone()),
    }
    let mut ready = clis.iter().any(|cli| cli.logged_in_hint);
    let mut detail = ai_status(&clis);
    if let Ok((config, _)) = &loaded {
        if let Some(command) = config["roles"]["builder"]["command"]
            .as_str()
            .filter(|name| !name.is_empty() && !clis.iter().any(|cli| cli.name == *name))
        {
            let available = check_custom_command(command, input).is_ok();
            ready |= available;
            if !detail.is_empty() {
                detail.push('\n');
            }
            detail.push_str(&format!(
                "Configured builder {} ({})",
                command,
                if available {
                    "available"
                } else {
                    "unavailable"
                }
            ));
        }
    }
    if detail.is_empty() {
        detail = "No supported AI CLI detected.".into();
    }
    add("ai-clis", ready, detail);
    let gh = executable(input.env, "gh");
    let gh_ok = gh
        .as_ref()
        .is_some_and(|bin| probe(bin, &["auth", "status"], input.cwd, input.env, 5000));
    add(
        "github-cli",
        gh_ok,
        if gh_ok {
            "gh authenticated"
        } else if gh.is_some() {
            "Run gh auth login."
        } else {
            "Install the GitHub CLI (gh)."
        }
        .into(),
    );
    let observation = read_live_machine_observation(input.cwd);
    let gib = 1024_f64.powi(3);
    let ram = observation.free_ram_bytes.map(|n| n / gib);
    let disk = observation.free_disk_bytes.map(|n| n / gib);
    let describe = |n: Option<f64>| {
        n.map(|n| format!("{n:.1} GiB"))
            .unwrap_or_else(|| "unknown".into())
    };
    let personal_defaults;
    let headroom_config = match &loaded {
        Ok((config, _)) => config,
        Err(_) => {
            personal_defaults = defaults("personal", &[], input.env);
            &personal_defaults
        }
    };
    let min_ram = headroom_config["min_free_ram_gb"]
        .as_f64()
        .unwrap_or_default();
    let min_disk = headroom_config["min_free_disk_gb"]
        .as_f64()
        .unwrap_or_default();
    let headroom = ram.is_none_or(|n| n >= min_ram) && disk.is_none_or(|n| n >= min_disk);
    add(
        "headroom",
        headroom,
        format!(
            "Free RAM {} (min {min_ram} GiB), free disk {} (min {min_disk} GiB){}",
            describe(ram),
            describe(disk),
            if loaded.is_err() {
                " using Personal computer thresholds"
            } else {
                ""
            }
        ),
    );
    add(
        "reset-credits-lock",
        loaded.is_ok(),
        if loaded.is_ok() {
            "Locked off"
        } else {
            "Machine configuration refused"
        }
        .into(),
    );
    let passed = checks.iter().filter(|check| check["ok"] == true).count();
    let ok = passed == checks.len();
    let mut summary = format!("Autopilot doctor: {passed}/{} checks passed.", checks.len());
    for check in &checks {
        summary.push_str(&format!(
            "\n{} {}: {}",
            if check["ok"] == true { "PASS" } else { "FAIL" },
            check["name"].as_str().unwrap_or(""),
            check["detail"].as_str().unwrap_or("")
        ));
    }
    make_reply(
        i32::from(!ok),
        &summary,
        json!({"ok": ok, "checks": checks,
        "machineConfigPath": path, "profile": loaded.ok().map(|(cfg, _)| cfg["profile"].clone()),
        "detectedClis": clis}),
        as_json,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changing_the_primary_keeps_a_signed_in_cross_family_reviewer() {
        let provider = |name, family, logged_in_hint| Cli {
            name,
            kind: name,
            family,
            bin_path: PathBuf::from(name),
            logged_in_hint,
            account_pool: false,
            sign_in_command: name,
        };
        let clis = [
            provider("claude", "anthropic", true),
            provider("codex", "openai", true),
            provider("gemini", "google", false),
        ];
        for (builder, reviewer) in [("claude", "codex"), ("codex", "claude")] {
            let roles = default_roles(&clis, Some((builder, builder)));
            assert_eq!(roles["builder"]["cli"], builder);
            assert_eq!(roles["reviewer"]["cli"], reviewer);
        }
    }
}

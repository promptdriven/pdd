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
    family: &'static str,
    bin_path: PathBuf,
    logged_in_hint: bool,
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
    std::env::split_paths(env.get("PATH")?)
        .filter(|dir| !dir.as_os_str().is_empty())
        .map(|dir| dir.join(name))
        .find(|candidate| {
            fs::metadata(candidate).is_ok_and(|meta| {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    meta.is_file() && meta.permissions().mode() & 0o111 != 0
                }
                #[cfg(not(unix))]
                meta.is_file()
            })
        })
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
    result.exit_code == Some(0) && !result.timed_out && !result.output_limit_exceeded
}

fn detect(env: &Env, cwd: &Path, status_timeout: Option<u64>) -> Vec<Cli> {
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
    [
        (
            "claude",
            "anthropic",
            claude_login,
            Some(["auth", "status"]),
        ),
        (
            "codex",
            "openai",
            nonempty(&codex_home.join("auth.json")),
            Some(["login", "status"]),
        ),
        (
            "agy",
            "google",
            ["antigravity-oauth-token", "auth.json", "oauth_creds.json"]
                .iter()
                .any(|name| nonempty(&agy_home.join(name)))
                || nonempty(&home.join(".config/antigravity/credentials.json"))
                || (cfg!(target_os = "macos") && nonempty(&agy_home.join("jetski_state.pbtxt"))),
            None,
        ),
        (
            "gemini",
            "google",
            nonempty(&gemini_home.join(".gemini/oauth_creds.json")),
            None,
        ),
    ]
    .into_iter()
    .filter_map(|(name, family, hint, auth)| {
        let bin_path = executable(env, name)?;
        let logged_in_hint = hint
            || status_timeout.zip(auth).is_some_and(|(timeout, args)| {
                probe(
                    &bin_path,
                    &args,
                    cwd,
                    &build_child_env(env, Some(env), Some(name)),
                    timeout,
                )
            });
        Some(Cli {
            name,
            family,
            bin_path,
            logged_in_hint,
        })
    })
    .collect()
}

fn profile(raw: &str) -> Result<&'static str, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "laptop" => Ok("laptop"),
        "server" | "vm" | "dedicated server" => Ok("server"),
        "custom" => Ok("custom"),
        _ => Err("profile must be laptop, server or custom".into()),
    }
}

fn default_roles(clis: &[Cli], preferred: Option<&str>) -> Value {
    let mut pool: Vec<_> = clis.iter().filter(|cli| cli.logged_in_hint).collect();
    if pool.is_empty() {
        pool.extend(clis);
    }
    let primary = preferred
        .or_else(|| pool.first().map(|cli| cli.name))
        .unwrap_or("");
    let primary_family = clis
        .iter()
        .find(|cli| cli.name == primary)
        .map(|cli| cli.family);
    let reviewer = pool
        .iter()
        .find(|cli| cli.name != primary && Some(cli.family) != primary_family)
        .map(|cli| cli.name)
        .unwrap_or(primary);
    let fast = pool
        .iter()
        .find(|cli| matches!(cli.name, "gemini" | "claude"))
        .map(|cli| cli.name)
        .unwrap_or(primary);
    json!({
        "intake": {"cli": primary, "model": "", "effort": "high"},
        "builder": {"cli": primary, "model": "", "effort": "medium"},
        "reviewer": {"cli": reviewer, "model": "", "effort": "high"},
        "fast": {"cli": fast, "model": "", "effort": "low"}
    })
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
        None | Some(Value::Null) => "laptop",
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
                if let Some(command) = value["roles"][role].get("command") {
                    roles.get_mut(role).unwrap()["command"] = command.clone();
                }
                if roles[role]["cli"] == "" {
                    roles.get_mut(role).unwrap()["cli"] = detected_roles[role]["cli"].clone();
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
    let clis = detect(input.env, input.cwd, check_status.then_some(800));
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
    config.os_low_priority = settings["os_low_priority"] == true;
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
    if workflow.source == "bundled" {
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

fn set_role(config: &mut Value, role: &str, choice: &str) {
    let mut options = choice.splitn(3, ':');
    for key in ["cli", "model", "effort"] {
        if let Some(value) = options.next() {
            config["roles"][role][key] = json!(value.trim());
        }
    }
}

pub(crate) fn setup(
    input: &AutopilotCommandInput<'_>,
    as_json: bool,
) -> Result<AutopilotCommandReply, String> {
    let path = config_path(input.env);
    read(&path)?;
    let clis = detect(input.env, input.cwd, Some(5000));
    let flag = |name| flag_str(input.flags, &[name]);
    let interactive = !as_json
        && !flag_bool(input.flags, &["yes"])
        && flag("profile").is_none()
        && io::stdin().is_terminal();
    let mut selected = flag("profile").unwrap_or("laptop").to_owned();
    if interactive {
        let answer = ask("1/3 Machine type (Laptop or Dedicated Server) [laptop]")?;
        if !answer.is_empty() {
            selected = answer;
        }
    }
    let mut config = defaults(profile(&selected)?, &clis, input.env);
    let detected = clis
        .iter()
        .map(|cli| {
            format!(
                "{} ({})",
                cli.name,
                if cli.logged_in_hint {
                    "signed-in hint"
                } else {
                    "needs login"
                }
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    if interactive {
        let primary = config["roles"]["builder"]["cli"].as_str().unwrap_or("");
        let choices = if detected.is_empty() {
            "none detected"
        } else {
            &detected
        };
        let answer = ask(&format!("2/3 AI CLIs: {choices}. Enter a primary CLI or comma-separated role=CLI[:MODEL[:EFFORT]] choices [{primary}]"))?;
        if !answer.is_empty() && !answer.contains('=') {
            let primary = answer.split(':').next().unwrap_or_default().trim();
            config["roles"] = default_roles(&clis, Some(primary));
            for role in ["intake", "builder"] {
                set_role(&mut config, role, &answer);
            }
        } else if !answer.is_empty() {
            for choice in answer.split(',') {
                let (role, value) = choice
                    .split_once('=')
                    .ok_or("Expected role=CLI[:MODEL[:EFFORT]]")?;
                let role = role.trim();
                if !ROLES.contains(&role) {
                    return Err(format!("Unknown role {role}"));
                }
                set_role(&mut config, role, value.trim());
            }
        }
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
    let note = if clis.is_empty() {
        " No supported AI CLI was detected. Install and sign in to Claude, Codex, Antigravity or Gemini."
    } else if !clis.iter().any(|cli| cli.logged_in_hint) {
        " Sign in to your AI CLI before running Autopilot."
    } else {
        ""
    };
    Ok(make_reply(
        0,
        &format!(
            "Saved {} ({}).{note}",
            path.display(),
            config["profile"].as_str().unwrap_or("")
        ),
        json!({"ok": true, "path": path, "config": config, "detectedClis": clis}),
        as_json,
    ))
}

pub(crate) fn doctor(input: &AutopilotCommandInput<'_>, as_json: bool) -> AutopilotCommandReply {
    let path = config_path(input.env);
    let clis = detect(input.env, input.cwd, Some(5000));
    let loaded = load(&path, &clis, input.env);
    let mut checks = Vec::new();
    let mut add = |name: &str, ok: bool, detail: String| {
        checks.push(json!({"name": name, "ok": ok, "detail": detail}))
    };
    match &loaded {
        Ok((config, true)) => add(
            "machine-config",
            true,
            format!("{} ({})", path.display(), config["profile"]),
        ),
        Ok(_) => add(
            "machine-config",
            true,
            "Using laptop defaults. Run pdd autopilot setup to save.".into(),
        ),
        Err(e) => add("machine-config", false, e.clone()),
    }
    let signed_in = clis.iter().filter(|cli| cli.logged_in_hint).count();
    add(
        "ai-clis",
        signed_in > 0,
        if clis.is_empty() {
            "No supported AI CLI detected.".into()
        } else {
            clis.iter()
                .map(|cli| {
                    format!(
                        "{} ({})",
                        cli.name,
                        if cli.logged_in_hint {
                            "signed-in hint"
                        } else {
                            "needs login"
                        }
                    )
                })
                .collect::<Vec<_>>()
                .join(", ")
        },
    );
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
    let laptop_defaults;
    let headroom_config = match &loaded {
        Ok((config, _)) => config,
        Err(_) => {
            laptop_defaults = defaults("laptop", &[], input.env);
            &laptop_defaults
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
                " using Laptop thresholds"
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
            family,
            bin_path: PathBuf::from(name),
            logged_in_hint,
        };
        let clis = [
            provider("claude", "anthropic", true),
            provider("codex", "openai", true),
            provider("gemini", "google", false),
        ];
        for (builder, reviewer) in [("claude", "codex"), ("codex", "claude")] {
            let roles = default_roles(&clis, Some(builder));
            assert_eq!(roles["builder"]["cli"], builder);
            assert_eq!(roles["reviewer"]["cli"], reviewer);
        }
    }
}

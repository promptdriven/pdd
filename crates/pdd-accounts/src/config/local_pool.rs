// Prompt: prompts/cli/login-pool.prompt.md

//! Local `pool.json` loader, cooldown ledger, agent auth status parsers, and login selector
//! matching `src/autopilot/local-pool.mjs` and `src/shared/agent-process.mjs`.

use crate::cloud::codex_limits::{read_codex_limits, CodexLimitsResult};
use crate::cloud::state::resolve_explicit_home_dir;
use crate::core::types::{
    config_var_for_kind, folder_key_for_kind, login_environment, now_epoch_ms,
    parse_iso_to_epoch_ms, LoginSpec, ALL_CONFIG_VARS, ALL_FOLDER_KEYS, KINDS,
    POOL_FALLBACK_COOLDOWN_MS,
};
use pdd_infra::fs_safe::{
    read_bounded_utf8, read_json_object_quiet, resolve_absolute, write_atomic_private,
};
use pdd_infra::redact::{remember_secrets_from_json, strip_ansi};
use pdd_infra::subprocess::{run_direct_command, ExecResult};
use regex::Regex;
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_POOL_BYTES: usize = 65_536;

fn bad_pool(msg: &str) -> String {
    format!("Invalid login pool: {msg}")
}

fn has_control_chars(s: &str) -> bool {
    s.chars()
        .any(|c| (c as u32) <= 0x1f || ((c as u32) >= 0x7f && (c as u32) <= 0x9f))
}

fn secret_env_key_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:_TOKEN|_SECRET|_API_KEY|_PASSWORD|_CREDENTIAL|^SECRET_|API_KEY$|^OPENAI_API_KEY$|^ANTHROPIC_API_KEY$|^GEMINI_API_KEY$|^GOOGLE_API_KEY$|^CLAUDE_CODE_OAUTH_TOKEN$|^CODEX_ACCESS_TOKEN$)",
        )
        .expect("re")
    })
}

fn expand_pool_home(value: &str, home: Option<&str>) -> Result<String, String> {
    if value == "~" || value.starts_with("~/") {
        let Some(h) = home.filter(|s| !s.is_empty()) else {
            return Err(bad_pool("HOME is required for tilde paths."));
        };
        if value == "~" {
            Ok(h.to_string())
        } else {
            Ok(Path::new(h)
                .join(&value[2..])
                .to_string_lossy()
                .into_owned())
        }
    } else {
        Ok(value.to_string())
    }
}

pub fn resolve_pool_path(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pool_path: Option<&str>,
) -> Result<Option<PathBuf>, String> {
    let resolved_home = resolve_explicit_home_dir(env);
    let home = resolved_home.as_deref().and_then(Path::to_str);
    if let Some(raw) = pool_path {
        if raw.trim().is_empty() || has_control_chars(raw) {
            return Err(bad_pool("pool path must be a nonblank path or off."));
        }
        let trimmed = raw.trim();
        if trimmed == "off" || trimmed == "none" {
            return Ok(None);
        }
        let expanded = expand_pool_home(trimmed, home)?;
        return Ok(Some(resolve_absolute(&cwd.join(expanded))));
    }
    let mut candidates = Vec::new();
    let xdg = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            home.filter(|h| !h.is_empty())
                .map(|h| Path::new(h).join(".config"))
        });
    if let Some(x) = xdg {
        candidates.push(x.join("pdd").join("pool.json"));
    }
    if let Some(h) = home.filter(|h| !h.is_empty()) {
        candidates.push(Path::new(h).join(".pdd").join("pool.json"));
    }
    for cand in candidates {
        match fs::symlink_metadata(&cand) {
            Ok(_) => return Ok(Some(cand)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(_) => return Err(bad_pool("cannot inspect pool file.")),
        }
    }
    Ok(None)
}

#[derive(Debug, Clone)]
pub struct LoadedLoginPool {
    configured: bool,
    pool_path: Option<PathBuf>,
    reset: String,
    weekly_stop_percent: f64,
    logins: Vec<LoginSpec>,
}

impl LoadedLoginPool {
    pub fn configured(&self) -> bool {
        self.configured
    }

    pub fn pool_path(&self) -> Option<&Path> {
        self.pool_path.as_deref()
    }

    pub fn reset(&self) -> &str {
        &self.reset
    }

    pub fn weekly_stop_percent(&self) -> f64 {
        self.weekly_stop_percent
    }

    pub fn logins(&self) -> &[LoginSpec] {
        &self.logins
    }
}

fn normalize_fallback(
    fallback_agent: Option<&LoginSpec>,
    env: &BTreeMap<String, String>,
) -> LoginSpec {
    if let Some(fb) = fallback_agent {
        let kind = if KINDS.contains(&fb.kind()) {
            fb.kind()
        } else {
            "codex"
        };
        let cfg_var = config_var_for_kind(kind).map(String::from);
        let cfg_dir = cfg_var
            .as_deref()
            .and_then(|v| env.get(v))
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());
        return LoginSpec::new(
            fb.id().to_string(),
            kind.to_string(),
            fb.command().to_string(),
            fb.model().map(String::from),
            fb.plan().map(String::from),
            fb.credits(),
            fb.allow_reset(),
            false,
            cfg_var,
            cfg_dir,
            fb.env().clone(),
        );
    }
    let cfg_var = config_var_for_kind("codex").map(String::from);
    let cfg_dir = cfg_var
        .as_deref()
        .and_then(|v| env.get(v))
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    LoginSpec::new(
        "codex".to_string(),
        "codex".to_string(),
        "codex".to_string(),
        None,
        None,
        false,
        false,
        false,
        cfg_var,
        cfg_dir,
        BTreeMap::new(),
    )
}

pub fn load_login_pool(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pool_path: Option<&str>,
    fallback_agent: Option<&LoginSpec>,
) -> Result<LoadedLoginPool, String> {
    static ID_RE: OnceLock<Regex> = OnceLock::new();
    static ENV_KEY_RE: OnceLock<Regex> = OnceLock::new();
    let Some(resolved) = resolve_pool_path(cwd, env, pool_path)? else {
        return Ok(LoadedLoginPool {
            configured: false,
            pool_path: None,
            reset: "never".to_string(),
            weekly_stop_percent: 97.0,
            logins: vec![normalize_fallback(fallback_agent, env)],
        });
    };
    let info = match fs::symlink_metadata(&resolved) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(bad_pool(&format!(
                "file not found at {}.",
                resolved.display()
            )));
        }
        Err(_) => return Err(bad_pool("cannot inspect pool file.")),
    };
    if !info.file_type().is_file() || info.file_type().is_symlink() {
        return Err(bad_pool(
            "pool file must be a regular file and not a symlink.",
        ));
    }
    if info.len() as usize > MAX_POOL_BYTES {
        return Err(bad_pool("pool file exceeds 65536 bytes."));
    }
    let raw = read_bounded_utf8(&resolved, MAX_POOL_BYTES, true)
        .map_err(|_| bad_pool("cannot read pool file."))?;
    let parsed: Value =
        serde_json::from_str(&raw).map_err(|_| bad_pool("pool file must contain valid JSON."))?;
    let Some(cfg) = parsed.as_object() else {
        return Err(bad_pool(
            "expected an object with logins, optional weeklyStopPercent and optional reset.",
        ));
    };
    if cfg
        .keys()
        .any(|k| !matches!(k.as_str(), "reset" | "weeklyStopPercent" | "logins"))
    {
        return Err(bad_pool(
            "expected an object with logins, optional weeklyStopPercent and optional reset.",
        ));
    }
    let mut reset_policy = "never".to_string();
    if let Some(reset_val) = cfg.get("reset") {
        match reset_val.as_str() {
            Some(v @ ("never" | "manual" | "allow")) => {
                reset_policy = v.to_string();
            }
            _ => {
                return Err(bad_pool(
                    "reset must be \"never\", \"manual\", or \"allow\"; Autopilot never auto-spends reset credits.",
                ));
            }
        }
    }
    let mut weekly_stop = 97.0;
    if let Some(w_val) = cfg.get("weeklyStopPercent") {
        let Some(w) = w_val.as_f64() else {
            return Err(bad_pool(
                "weeklyStopPercent must be a finite number in (0, 100].",
            ));
        };
        if !w.is_finite() || w <= 0.0 || w > 100.0 {
            return Err(bad_pool(
                "weeklyStopPercent must be a finite number in (0, 100].",
            ));
        }
        weekly_stop = w;
    }
    let Some(logins_arr) = cfg.get("logins").and_then(Value::as_array) else {
        return Err(bad_pool(
            "logins must be a non-empty array of at most 24 entries.",
        ));
    };
    if logins_arr.is_empty() || logins_arr.len() > 24 {
        return Err(bad_pool(
            "logins must be a non-empty array of at most 24 entries.",
        ));
    }

    let id_re = ID_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9._-]{1,80}$").expect("re"));
    let env_key_re =
        ENV_KEY_RE.get_or_init(|| Regex::new(r"^[A-Za-z_][A-Za-z0-9_]*$").expect("re"));
    let resolved_home = resolve_explicit_home_dir(env);
    let home = resolved_home.as_deref().and_then(Path::to_str);
    let base_dir = resolved.parent().unwrap_or(cwd);
    let mut seen_ids = BTreeSet::new();
    let mut logins = Vec::with_capacity(logins_arr.len());

    for item in logins_arr {
        let Some(obj) = item.as_object() else {
            return Err(bad_pool("invalid login entry."));
        };
        for k in obj.keys() {
            let allowed = matches!(
                k.as_str(),
                "id" | "kind"
                    | "command"
                    | "model"
                    | "plan"
                    | "credits"
                    | "allowReset"
                    | "allow_reset"
                    | "paused"
                    | "env"
            ) || ALL_FOLDER_KEYS.contains(&k.as_str());
            if !allowed {
                return Err(bad_pool("invalid login entry."));
            }
        }
        let kind = obj
            .get("kind")
            .and_then(Value::as_str)
            .filter(|k| KINDS.contains(k))
            .ok_or_else(|| {
                bad_pool(&format!(
                    "unknown login kind {} (expected codex, claude, gemini or agy).",
                    obj.get("kind").unwrap_or(&Value::Null)
                ))
            })?;
        let id = match obj.get("id") {
            None => kind.to_string(),
            Some(v) => v
                .as_str()
                .filter(|s| id_re.is_match(s))
                .ok_or_else(|| bad_pool("login id must match [A-Za-z0-9._-]{1,80}."))?
                .to_string(),
        };
        if !seen_ids.insert(id.clone()) {
            return Err(bad_pool(&format!("duplicate login id \"{id}\".")));
        }
        let raw_cmd = match obj.get("command") {
            None => kind,
            Some(v) => v
                .as_str()
                .filter(|s| !s.trim().is_empty() && s.len() <= 4096 && !has_control_chars(s))
                .ok_or_else(|| bad_pool(&format!("invalid command for login {id}.")))?,
        };
        let mut command = expand_pool_home(raw_cmd.trim(), home)?;
        if !Path::new(&command).is_absolute() && command.contains('/') {
            command = resolve_absolute(&base_dir.join(&command))
                .to_string_lossy()
                .into_owned();
        }
        let model = match obj.get("model") {
            None => None,
            Some(v) => {
                let s = v
                    .as_str()
                    .filter(|s| !s.trim().is_empty() && s.len() <= 200 && !has_control_chars(s))
                    .ok_or_else(|| bad_pool(&format!("invalid model for login {id}.")))?;
                Some(s.trim().to_string())
            }
        };
        let plan = match obj.get("plan") {
            None => None,
            Some(v) => {
                let s = v
                    .as_str()
                    .filter(|s| !s.trim().is_empty() && s.len() <= 64 && !has_control_chars(s))
                    .ok_or_else(|| bad_pool(&format!("invalid plan for login {id}.")))?;
                Some(s.trim().to_ascii_lowercase())
            }
        };
        let check_bool = |key: &str| -> Result<bool, String> {
            match obj.get(key) {
                None => Ok(false),
                Some(Value::Bool(b)) => Ok(*b),
                Some(_) => Err(bad_pool(&format!("{key} must be boolean for login {id}."))),
            }
        };
        let credits = check_bool("credits")?;
        let allow_reset_camel = check_bool("allowReset")?;
        let allow_reset_snake = check_bool("allow_reset")?;
        let paused = check_bool("paused")?;

        let own_folder_key = folder_key_for_kind(kind).unwrap_or("configHome");
        for fk in [
            "codexHome",
            "claudeConfigDir",
            "geminiCliHome",
            "appDataDir",
        ] {
            if fk != own_folder_key && obj.contains_key(fk) {
                return Err(bad_pool(&format!(
                    "{fk} cannot be set on {kind} login {id}."
                )));
            }
        }
        if obj.contains_key(own_folder_key) && obj.contains_key("configHome") {
            return Err(bad_pool(&format!(
                "set either {own_folder_key} or configHome on login {id}, not both."
            )));
        }
        let raw_folder = obj.get(own_folder_key).or_else(|| obj.get("configHome"));
        let config_dir = match raw_folder {
            None => None,
            Some(v) => {
                let s = v
                    .as_str()
                    .filter(|s| !s.trim().is_empty() && s.len() <= 4096 && !has_control_chars(s))
                    .ok_or_else(|| bad_pool(&format!("invalid profile folder for login {id}.")))?;
                let expanded = expand_pool_home(s.trim(), home)?;
                Some(
                    resolve_absolute(&base_dir.join(expanded))
                        .to_string_lossy()
                        .into_owned(),
                )
            }
        };

        let mut child_env = BTreeMap::new();
        if let Some(env_val) = obj.get("env") {
            let Some(env_obj) = env_val.as_object() else {
                return Err(bad_pool(&format!("invalid env map for login {id}.")));
            };
            if env_obj.len() > 32 {
                return Err(bad_pool(&format!("invalid env map for login {id}.")));
            }
            for (k, v) in env_obj {
                let Some(vs) = v.as_str() else {
                    return Err(bad_pool(&format!("invalid env entry {k} on login {id}.")));
                };
                if !env_key_re.is_match(k) || vs.len() > 4096 || vs.contains('\0') {
                    return Err(bad_pool(&format!("invalid env entry {k} on login {id}.")));
                }
                if secret_env_key_re().is_match(k) || ALL_CONFIG_VARS.contains(&k.as_str()) {
                    return Err(bad_pool(&format!(
                        "env key {k} is not permitted in pool.json; keep credentials in local CLI profile folders."
                    )));
                }
                child_env.insert(k.clone(), expand_pool_home(vs, home)?);
            }
        }

        logins.push(LoginSpec::new(
            id,
            kind.to_string(),
            command,
            model,
            plan,
            credits,
            allow_reset_camel || allow_reset_snake,
            paused,
            config_var_for_kind(kind).map(String::from),
            config_dir,
            child_env,
        ));
    }

    Ok(LoadedLoginPool {
        configured: true,
        pool_path: Some(resolved),
        reset: reset_policy,
        weekly_stop_percent: weekly_stop,
        logins,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CooldownEntry {
    until: i64,
    reset_at: Option<i64>,
    reason: String,
    at: i64,
}

impl CooldownEntry {
    pub fn until(&self) -> i64 {
        self.until
    }

    pub fn reset_at(&self) -> Option<i64> {
        self.reset_at
    }

    pub fn reason(&self) -> &str {
        &self.reason
    }

    pub fn at(&self) -> i64 {
        self.at
    }
}

fn pool_state_path(state_root: &Path) -> PathBuf {
    state_root.join("login-pool.json")
}

pub fn read_pool_cooldowns(state_root: &Path, now_ms: i64) -> BTreeMap<String, CooldownEntry> {
    let Some(raw) = read_json_object_quiet(&pool_state_path(state_root)) else {
        return BTreeMap::new();
    };
    let Some(logins) = raw.get("logins").and_then(Value::as_object) else {
        return BTreeMap::new();
    };
    let mut active = BTreeMap::new();
    for (id, row) in logins {
        let Some(obj) = row.as_object() else {
            continue;
        };
        let Some(until) = obj.get("until").and_then(Value::as_i64) else {
            continue;
        };
        if until > now_ms {
            let reason: String = obj
                .get("reason")
                .and_then(Value::as_str)
                .unwrap_or("quota")
                .chars()
                .take(200)
                .collect();
            active.insert(
                id.clone(),
                CooldownEntry {
                    until,
                    reset_at: obj.get("resetAt").and_then(Value::as_i64),
                    reason,
                    at: obj.get("at").and_then(Value::as_i64).unwrap_or(now_ms),
                },
            );
        }
    }
    active
}

pub fn mark_login_exhausted(
    state_root: Option<&Path>,
    login_id: &str,
    reset_at: Option<i64>,
    reason: &str,
    now_ms: i64,
) -> CooldownEntry {
    let valid_reset = reset_at.filter(|&r| r > now_ms);
    let until = valid_reset.unwrap_or(now_ms + POOL_FALLBACK_COOLDOWN_MS);
    let clean_reason: String = if reason.trim().is_empty() {
        "quota".to_string()
    } else {
        reason.trim().chars().take(200).collect()
    };
    let entry = CooldownEntry {
        until,
        reset_at: valid_reset,
        reason: clean_reason,
        at: now_ms,
    };
    if let Some(root) = state_root {
        if !login_id.is_empty() {
            let mut logins = read_pool_cooldowns(root, now_ms);
            logins.insert(login_id.to_string(), entry.clone());
            let mut map = Map::new();
            for (k, v) in logins {
                map.insert(
                    k,
                    json!({
                        "until": v.until,
                        "resetAt": v.reset_at,
                        "reason": v.reason,
                        "at": v.at,
                    }),
                );
            }
            let payload = format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({ "logins": map }))
                    .unwrap_or_else(|_| "{}".to_string())
            );
            let _ = write_atomic_private(&pool_state_path(root), payload.as_bytes(), 0o700, 0o600);
        }
    }
    entry
}

pub fn clear_pool_cooldowns(state_root: &Path) {
    let _ = fs::remove_file(pool_state_path(state_root));
}

pub fn parse_agent_auth_status(agent: &str, result: &ExecResult) -> &'static str {
    static NEG_RE: OnceLock<Regex> = OnceLock::new();
    static POS_RE: OnceLock<Regex> = OnceLock::new();
    let Some(code) = result.exit_code() else {
        return "unavailable";
    };
    if agent == "claude" {
        if let Ok(val) = serde_json::from_str::<Value>(result.stdout()) {
            match val.get("loggedIn").and_then(Value::as_bool) {
                Some(true) if code == 0 => return "ready",
                Some(false) if code == 0 || code == 1 => return "signed_out",
                _ => {}
            }
        }
        return "unavailable";
    }
    if agent != "codex" {
        return "unavailable";
    }
    let text = strip_ansi(&format!("{}\n{}", result.stdout(), result.stderr()));
    let neg_re = NEG_RE.get_or_init(|| {
        Regex::new(r"(?i)\bnot\s+(?:logged|signed)\s+in\b|\b(?:login|sign[ -]?in)\s+required\b")
            .expect("re")
    });
    let pos_re =
        POS_RE.get_or_init(|| Regex::new(r"(?i)\blogged in\b|\bapi key configured\b").expect("re"));
    let negative = neg_re.is_match(&text);
    let affirmative = neg_re.replace_all(&text, "");
    let positive = pos_re.is_match(&affirmative);
    if positive && negative {
        return "unavailable";
    }
    if (code == 0 || code == 1) && negative {
        return "signed_out";
    }
    if code == 0 && positive {
        "ready"
    } else {
        "unavailable"
    }
}

pub fn agy_status(result: &ExecResult) -> &'static str {
    static SIGN_IN_RE: OnceLock<Regex> = OnceLock::new();
    let Some(code) = result.exit_code() else {
        return "unavailable";
    };
    if code == 0 && !result.stdout().trim().is_empty() {
        return "ready";
    }
    let re = SIGN_IN_RE.get_or_init(|| Regex::new(r"(?i)\bsign in\b").expect("re"));
    if code == 1 && re.is_match(&format!("{}{}", result.stdout(), result.stderr())) {
        "signed_out"
    } else {
        "unavailable"
    }
}

fn has_expired_claude_credentials_file(env: &BTreeMap<String, String>, now_ms: i64) -> bool {
    if env
        .get("CLAUDE_CODE_OAUTH_TOKEN")
        .is_some_and(|s| !s.is_empty())
        || env.get("ANTHROPIC_API_KEY").is_some_and(|s| !s.is_empty())
    {
        return false;
    }
    let base = env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| resolve_explicit_home_dir(env).map(|h| h.join(".claude")));
    let Some(base_dir) = base else {
        return false;
    };
    if let Some(settings) = read_json_object_quiet(&base_dir.join("settings.json")) {
        remember_secrets_from_json(&Value::Object(settings.clone()));
        let has_override = settings
            .get("env")
            .and_then(|e| e.get("CLAUDE_CODE_OAUTH_TOKEN"))
            .and_then(Value::as_str)
            .is_some_and(|s| !s.is_empty())
            || settings
                .get("env")
                .and_then(|e| e.get("ANTHROPIC_API_KEY"))
                .and_then(Value::as_str)
                .is_some_and(|s| !s.is_empty())
            || settings
                .get("apiKeyHelper")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.is_empty());
        if has_override {
            return false;
        }
    }
    if let Some(creds) = read_json_object_quiet(&base_dir.join(".credentials.json")) {
        remember_secrets_from_json(&Value::Object(creds.clone()));
        let oauth = creds
            .get("claudeAiOauth")
            .and_then(Value::as_object)
            .unwrap_or(&creds);
        let raw_exp = oauth.get("expiresAt").or_else(|| oauth.get("expires_at"));
        let exp_ms = match raw_exp {
            Some(Value::Number(n)) => n.as_f64().map(|v| {
                if v > 1e11 {
                    v as i64
                } else {
                    (v * 1000.0) as i64
                }
            }),
            Some(Value::String(s)) => {
                let t = s.trim();
                if let Ok(v) = t.parse::<f64>() {
                    if v.is_finite() && v > 0.0 {
                        Some(if v > 1e11 {
                            v as i64
                        } else {
                            (v * 1000.0) as i64
                        })
                    } else {
                        None
                    }
                } else {
                    parse_iso_to_epoch_ms(t)
                }
            }
            _ => None,
        };
        let has_refresh = oauth
            .get("refreshToken")
            .or_else(|| oauth.get("refresh_token"))
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty());
        if exp_ms.is_some_and(|ms| ms <= now_ms) && !has_refresh {
            return true;
        }
    }
    false
}

fn default_probe_login(
    login: &LoginSpec,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> (bool, &'static str) {
    if login.kind() == "claude" && has_expired_claude_credentials_file(env, now_ms) {
        return (false, "expired");
    }
    let mut probe_env = env.clone();
    crate::wrappers::session::remove_herdr_pdd_wrapper(&mut probe_env);
    if login.kind() == "codex" || login.kind() == "claude" {
        let args: Vec<String> = if login.kind() == "codex" {
            vec!["login".to_string(), "status".to_string()]
        } else {
            vec![
                "auth".to_string(),
                "status".to_string(),
                "--json".to_string(),
            ]
        };
        let res = run_direct_command(login.command(), &args, cwd, &probe_env, 10_000);
        if res.spawn_error().is_some() {
            return (false, "unavailable");
        }
        return if parse_agent_auth_status(login.kind(), &res) == "ready" {
            (true, "")
        } else {
            (false, "signed_out")
        };
    }
    if login.kind() == "agy" {
        let res = run_direct_command(
            login.command(),
            &["models".to_string()],
            cwd,
            &probe_env,
            10_000,
        );
        if res.spawn_error().is_some() {
            return (false, "unavailable");
        }
        return if agy_status(&res) == "ready" {
            (true, "")
        } else {
            (false, "signed_out")
        };
    }
    if login.kind() == "gemini" {
        let res = run_direct_command(
            login.command(),
            &["--version".to_string()],
            cwd,
            &probe_env,
            10_000,
        );
        if res.exit_code() != Some(0) {
            return (false, "missing");
        }
        if env.get("GEMINI_API_KEY").is_some_and(|s| !s.is_empty())
            || env.get("GOOGLE_API_KEY").is_some_and(|s| !s.is_empty())
            || env.get("GOOGLE_GENAI_USE_VERTEXAI").map(String::as_str) == Some("true")
            || env.get("GOOGLE_GENAI_USE_GCA").map(String::as_str) == Some("true")
        {
            return (true, "");
        }
        let base = env
            .get("GEMINI_CLI_HOME")
            .map(PathBuf::from)
            .or_else(|| resolve_explicit_home_dir(env))
            .unwrap_or_default();
        for cand in [
            base.join(".gemini").join("oauth_creds.json"),
            base.join("oauth_creds.json"),
        ] {
            if let Some(creds) = read_json_object_quiet(&cand) {
                remember_secrets_from_json(&Value::Object(creds.clone()));
                if creds
                    .get("refresh_token")
                    .and_then(Value::as_str)
                    .is_some_and(|s| !s.is_empty())
                {
                    return (true, "");
                }
            }
        }
        return (false, "signed_out");
    }
    (false, "unavailable")
}

#[derive(Debug, Clone)]
pub struct PoolSelection {
    state: String,
    limited: bool,
    configured: bool,
    pool_path: Option<PathBuf>,
    pool_size: usize,
    login: Option<LoginSpec>,
    env: BTreeMap<String, String>,
    reset_at: Option<i64>,
    cooling: Vec<(String, i64, String)>,
    unavailable: Vec<(String, String)>,
}

impl PoolSelection {
    pub fn state(&self) -> &str {
        &self.state
    }

    pub fn limited(&self) -> bool {
        self.limited
    }

    pub fn configured(&self) -> bool {
        self.configured
    }

    pub fn pool_path(&self) -> Option<&Path> {
        self.pool_path.as_deref()
    }

    pub fn pool_size(&self) -> usize {
        self.pool_size
    }

    pub fn login(&self) -> Option<&LoginSpec> {
        self.login.as_ref()
    }

    pub fn env(&self) -> &BTreeMap<String, String> {
        &self.env
    }

    pub fn reset_at(&self) -> Option<i64> {
        self.reset_at
    }

    pub fn cooling(&self) -> &[(String, i64, String)] {
        &self.cooling
    }

    pub fn unavailable(&self) -> &[(String, String)] {
        &self.unavailable
    }
}

pub struct SelectPoolOptions<'a> {
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub pool_path: Option<&'a str>,
    pub fallback_agent: Option<&'a LoginSpec>,
    pub state_root: Option<&'a Path>,
    pub allow_limited: bool,
    pub allow_credits: bool,
    pub allowed_kinds: Option<&'a [&'a str]>,
    pub now_ms: Option<i64>,
}

pub type ProbeLoginFn<'a> = &'a dyn Fn(&LoginSpec, &BTreeMap<String, String>) -> (bool, String);
pub type ReadLimitsFn<'a> =
    &'a dyn Fn(&LoginSpec, &BTreeMap<String, String>, f64) -> CodexLimitsResult;

pub fn select_pool_login(
    opts: &SelectPoolOptions<'_>,
    probe_override: Option<ProbeLoginFn<'_>>,
    limits_override: Option<ReadLimitsFn<'_>>,
) -> Result<PoolSelection, String> {
    let now = opts.now_ms.unwrap_or_else(now_epoch_ms);
    let pool = load_login_pool(opts.cwd, opts.env, opts.pool_path, opts.fallback_agent)?;

    let active: Vec<&LoginSpec> = pool
        .logins()
        .iter()
        .filter(|l| {
            !l.paused()
                && opts
                    .allowed_kinds
                    .is_none_or(|allowed| allowed.contains(&l.kind()))
        })
        .collect();
    let eligible_count = active
        .iter()
        .filter(|l| opts.allow_credits || !l.is_credit_or_reset())
        .count();

    if opts.allowed_kinds.is_some() && eligible_count == 0 {
        let unavailable = active
            .iter()
            .filter(|l| !opts.allow_credits && l.is_credit_or_reset())
            .map(|l| (l.id().to_string(), "credit_or_reset_guarded".to_string()))
            .collect();
        return Ok(PoolSelection {
            state: "unavailable".to_string(),
            limited: false,
            configured: pool.configured(),
            pool_path: pool.pool_path().map(Path::to_path_buf),
            pool_size: 0,
            login: None,
            env: BTreeMap::new(),
            reset_at: None,
            cooling: Vec::new(),
            unavailable,
        });
    }

    let cooldowns = opts
        .state_root
        .map(|r| read_pool_cooldowns(r, now))
        .unwrap_or_default();
    let mut cooling: Vec<(String, i64, String)> = Vec::new();
    let mut unavailable: Vec<(String, String)> = Vec::new();
    let mut fallback_limited: Option<(LoginSpec, BTreeMap<String, String>)> = None;

    for login in active {
        if !opts.allow_credits && login.is_credit_or_reset() {
            unavailable.push((
                login.id().to_string(),
                "credit_or_reset_guarded".to_string(),
            ));
            continue;
        }
        let cd = cooldowns.get(login.id());
        if let Some(c) = cd {
            if c.until() > now {
                cooling.push((login.id().to_string(), c.until(), c.reason().to_string()));
                if !opts.allow_limited {
                    continue;
                }
            }
        }
        let child_env = login_environment(opts.env, Some(login));
        let (probe_ok, probe_reason) = match probe_override {
            Some(f) => f(login, &child_env),
            None => {
                let (ok, r) = default_probe_login(login, opts.cwd, &child_env, now);
                (ok, r.to_string())
            }
        };
        if !probe_ok {
            unavailable.push((
                login.id().to_string(),
                if probe_reason.is_empty() {
                    "unavailable".to_string()
                } else {
                    probe_reason
                },
            ));
            continue;
        }

        if login.kind() == "codex" {
            let limits = match limits_override {
                Some(f) => f(login, &child_env, pool.weekly_stop_percent()),
                None => read_codex_limits(
                    login.command(),
                    opts.cwd,
                    &child_env,
                    Some(pool.weekly_stop_percent()),
                    10_000,
                ),
            };
            if limits.state() == "limited" {
                let reason = match limits.used_percent() {
                    Some(pct) => format!("usage-limit ({pct}%)"),
                    None => "usage-limit".to_string(),
                };
                let entry = mark_login_exhausted(
                    opts.state_root,
                    login.id(),
                    limits.reset_at(),
                    &reason,
                    now,
                );
                if !cooling.iter().any(|(id, _, _)| id == login.id()) {
                    cooling.push((
                        login.id().to_string(),
                        entry.until(),
                        entry.reason().to_string(),
                    ));
                }
                if opts.allow_limited && fallback_limited.is_none() {
                    fallback_limited = Some((login.clone(), child_env));
                }
                continue;
            }
            if limits.state() == "unknown"
                && (login.plan() == Some("pro") || login.is_credit_or_reset())
            {
                let entry = mark_login_exhausted(
                    opts.state_root,
                    login.id(),
                    None,
                    "pro-limits-unverified",
                    now,
                );
                if !cooling.iter().any(|(id, _, _)| id == login.id()) {
                    cooling.push((
                        login.id().to_string(),
                        entry.until(),
                        entry.reason().to_string(),
                    ));
                }
                continue;
            }
        }

        if cd.is_some_and(|c| c.until() > now) && opts.allow_limited {
            if fallback_limited.is_none() {
                fallback_limited = Some((login.clone(), child_env));
            }
            continue;
        }

        return Ok(PoolSelection {
            state: "ready".to_string(),
            limited: false,
            configured: pool.configured(),
            pool_path: pool.pool_path().map(Path::to_path_buf),
            pool_size: eligible_count,
            login: Some(login.clone()),
            env: child_env,
            reset_at: None,
            cooling,
            unavailable,
        });
    }

    if opts.allow_limited {
        if let Some((fb_login, fb_env)) = fallback_limited {
            return Ok(PoolSelection {
                state: "ready".to_string(),
                limited: true,
                configured: pool.configured(),
                pool_path: pool.pool_path().map(Path::to_path_buf),
                pool_size: eligible_count,
                login: Some(fb_login),
                env: fb_env,
                reset_at: None,
                cooling,
                unavailable,
            });
        }
    }

    let reset_at = cooling.iter().map(|(_, u, _)| *u).min();
    Ok(PoolSelection {
        state: "exhausted".to_string(),
        limited: false,
        configured: pool.configured(),
        pool_path: pool.pool_path().map(Path::to_path_buf),
        pool_size: eligible_count,
        login: None,
        env: BTreeMap::new(),
        reset_at,
        cooling,
        unavailable,
    })
}

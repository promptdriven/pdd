use chrono::DateTime;
use pdd_infra::fs_safe::{read_json_object_quiet, resolve_pdd_state_base, write_atomic_private};
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use url::Url;

const DAY_MS: i64 = 24 * 60 * 60 * 1000;
const ERROR_BACKOFF_MS: i64 = 23 * 60 * 60 * 1000;
const RELEASE_URL: &str = "https://api.github.com/repos/promptdriven/pdd/releases?per_page=10";
const DEFAULT_RUNTIME_ORIGIN: &str = "https://runtime.promptdriven.ai";
pub const VERSION_METADATA_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_VERSION_BODY_BYTES: usize = 64 * 1024;

pub fn parse_release_version(value: &str) -> Option<String> {
    static VER_RE: OnceLock<Regex> = OnceLock::new();
    let re = VER_RE.get_or_init(|| {
        Regex::new(r"^(?:alpha-v|v)?(\d+)\.(\d+)\.(\d+)(?:[-+][\w.-]+)?$").expect("valid regex")
    });
    let caps = re.captures(value.trim())?;
    let maj: u64 = caps[1].parse().ok()?;
    let min: u64 = caps[2].parse().ok()?;
    let pat: u64 = caps[3].parse().ok()?;
    Some(format!("{maj}.{min}.{pat}"))
}

fn compare_semver_desc(a: &str, b: &str) -> std::cmp::Ordering {
    let parse = |s: &str| -> [u64; 3] {
        let mut parts = [0u64; 3];
        for (i, seg) in s.split('.').take(3).enumerate() {
            parts[i] = seg.parse().unwrap_or(0);
        }
        parts
    };
    parse(b).cmp(&parse(a))
}

pub fn is_newer_release(candidate: &str, current: &str) -> bool {
    let (Some(next), Some(base)) = (
        parse_release_version(candidate),
        parse_release_version(current),
    ) else {
        return false;
    };
    compare_semver_desc(&base, &next) == std::cmp::Ordering::Greater
}

fn is_semver_prerelease_tag(tag: &str) -> bool {
    static PRE_RE: OnceLock<Regex> = OnceLock::new();
    let re =
        PRE_RE.get_or_init(|| Regex::new(r"^(?:v)?\d+\.\d+\.\d+-[\w.-]+$").expect("valid regex"));
    re.is_match(tag.trim())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PickedRelease {
    pub tag: String,
    pub version: String,
}

pub fn pick_latest_release(payload: &Value) -> Option<PickedRelease> {
    let items: Vec<&Value> = match payload {
        Value::Array(arr) => arr.iter().collect(),
        Value::Object(_) => vec![payload],
        _ => return None,
    };
    let non_draft: Vec<(&Value, String, String)> = items
        .into_iter()
        .filter_map(|item| {
            let obj = item.as_object()?;
            if obj.get("draft").and_then(|v| v.as_bool()) == Some(true) {
                return None;
            }
            let tag = obj.get("tag_name").and_then(|v| v.as_str())?;
            let ver = parse_release_version(tag)?;
            Some((item, tag.trim().to_string(), ver))
        })
        .collect();
    if non_draft.is_empty() {
        return None;
    }
    let stable: Vec<_> = non_draft
        .iter()
        .filter(|(item, tag, _)| {
            item.get("prerelease").and_then(|v| v.as_bool()) != Some(true)
                && !is_semver_prerelease_tag(tag)
        })
        .cloned()
        .collect();
    let mut pool = if stable.is_empty() { non_draft } else { stable };
    pool.sort_by(|a, b| {
        let cmp = compare_semver_desc(&a.2, &b.2);
        if cmp != std::cmp::Ordering::Equal {
            return cmp;
        }
        let ts = |v: &Value| -> i64 {
            v.get("published_at")
                .and_then(|s| s.as_str())
                .and_then(|s| DateTime::parse_from_rfc3339(s).ok())
                .map(|dt| dt.timestamp_millis())
                .unwrap_or(0)
        };
        ts(b.0).cmp(&ts(a.0))
    });
    let (_, tag, version) = pool.into_iter().next()?;
    Some(PickedRelease { tag, version })
}

fn default_now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

fn default_fetch_latest_release() -> Result<Value, String> {
    let client = reqwest::blocking::Client::builder()
        .timeout(Duration::from_millis(1000))
        .build()
        .map_err(|e| e.to_string())?;
    let resp = client
        .get(RELEASE_URL)
        .header("Accept", "application/vnd.github+json")
        .header("User-Agent", "pdd-cli")
        .send()
        .map_err(|e| e.to_string())?;
    if !resp.status().is_success() {
        return Err(format!("HTTP {}", resp.status().as_u16()));
    }
    resp.json::<Value>().map_err(|e| e.to_string())
}

pub type ReleaseFetchFn<'a> = &'a dyn Fn() -> Result<Value, String>;

pub struct ReleaseNoticeOptions<'a> {
    pub current_version: &'a str,
    pub is_version_command: bool,
    pub interactive: bool,
    pub env: &'a BTreeMap<String, String>,
    pub state_home: Option<&'a Path>,
    pub now_ms: Option<i64>,
    pub fetch_override: Option<Option<ReleaseFetchFn<'a>>>,
    pub package_root: Option<&'a Path>,
}

pub fn check_release_notice(opts: &ReleaseNoticeOptions<'_>) -> Option<String> {
    let base_version = parse_release_version(opts.current_version)?;
    if opts.env.get("PDD_NO_UPDATE_CHECK").map(String::as_str) == Some("1")
        || opts.env.get("PDD_PATH_PROBE").map(String::as_str) == Some("1")
        || opts.env.get("CI").is_some_and(|v| !v.is_empty())
        || opts
            .env
            .get("PDD_AGENT_SESSION")
            .is_some_and(|v| !v.is_empty())
        || opts
            .env
            .get("PDD_AUTOPILOT_CONTEXT")
            .is_some_and(|v| !v.is_empty())
    {
        return None;
    }
    let now = opts.now_ms.unwrap_or_else(default_now_ms);
    let mut effective_env = opts.env.clone();
    if !effective_env.get("HOME").is_some_and(|h| !h.is_empty()) {
        if let Some(h) = dirs::home_dir() {
            effective_env.insert("HOME".to_string(), h.to_string_lossy().into_owned());
        }
    }
    let state_dir: PathBuf = match opts.state_home {
        Some(sh) => sh.join("pdd"),
        None => {
            let p = resolve_pdd_state_base(&effective_env);
            if p.as_os_str().is_empty() {
                return None;
            }
            p
        }
    };
    let cache_file = state_dir.join("release-check.json");
    let mut cache = read_json_object_quiet(&cache_file);

    let checked_at = cache
        .as_ref()
        .and_then(|c| c.get("checkedAt"))
        .and_then(|v| v.as_i64());
    let stale_cache = checked_at.is_none_or(|t| now - t >= DAY_MS);

    let fetch_fn: Option<ReleaseFetchFn<'_>> = match opts.fetch_override {
        Some(Some(f)) => Some(f),
        Some(None) => None,
        None => {
            if opts.interactive {
                Some(&default_fetch_latest_release)
            } else {
                None
            }
        }
    };

    if stale_cache {
        if let Some(fetcher) = fetch_fn {
            match fetcher().and_then(|v| {
                pick_latest_release(&v).ok_or_else(|| "Invalid release tag".to_string())
            }) {
                Ok(picked) => {
                    let notified_at = cache
                        .as_ref()
                        .and_then(|c| c.get("notifiedAt"))
                        .cloned()
                        .unwrap_or(Value::Null);
                    let mut map = serde_json::Map::new();
                    map.insert("checkedAt".to_string(), json!(now));
                    map.insert("latestTag".to_string(), json!(picked.tag));
                    map.insert("latestVersion".to_string(), json!(picked.version));
                    map.insert("notifiedAt".to_string(), notified_at);
                    let text = format!(
                        "{}\n",
                        serde_json::to_string(&Value::Object(map.clone())).unwrap_or_default()
                    );
                    let _ = write_atomic_private(&cache_file, text.as_bytes(), 0o700, 0o600);
                    cache = Some(map);
                }
                Err(_) => {
                    let mut map = cache.unwrap_or_default();
                    map.insert("checkedAt".to_string(), json!(now - ERROR_BACKOFF_MS));
                    let text = format!(
                        "{}\n",
                        serde_json::to_string(&Value::Object(map.clone())).unwrap_or_default()
                    );
                    let _ = write_atomic_private(&cache_file, text.as_bytes(), 0o700, 0o600);
                    cache = Some(map);
                }
            }
        }
    }

    let latest_version = cache
        .as_ref()
        .and_then(|c| c.get("latestVersion"))
        .and_then(|v| v.as_str())
        .and_then(parse_release_version)?;
    if !is_newer_release(&latest_version, &base_version) {
        return None;
    }

    let command = opts
        .package_root
        .map(|root| crate::install::kind::classify_install_kind(root, opts.env, None))
        .filter(|install| install.kind == "pypi")
        .and_then(|install| install.hint)
        .unwrap_or_else(|| "pdd update".to_string());
    let message = format!(
        "A newer PDD release is available ({base_version} -> {latest_version}). To update, run: {command}"
    );
    if opts.is_version_command {
        return Some(message);
    }
    if !opts.interactive {
        return None;
    }
    if let Some(notified_at) = cache
        .as_ref()
        .and_then(|c| c.get("notifiedAt"))
        .and_then(|v| v.as_i64())
    {
        if now - notified_at < DAY_MS {
            return None;
        }
    }
    let mut updated = cache.unwrap_or_default();
    updated.insert("notifiedAt".to_string(), json!(now));
    let text = format!(
        "{}\n",
        serde_json::to_string(&Value::Object(updated)).unwrap_or_default()
    );
    let _ = write_atomic_private(&cache_file, text.as_bytes(), 0o700, 0o600);
    Some(message)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DetailedVersionResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

fn resolve_runtime_origin(env: &BTreeMap<String, String>) -> Option<String> {
    let raw = match env.get("PDD_RUNTIME_URL") {
        Some(v) => v.trim(),
        None => DEFAULT_RUNTIME_ORIGIN,
    };
    if raw.is_empty() {
        return None;
    }
    let parsed = Url::parse(raw).ok()?;
    if parsed.scheme() != "https" && parsed.scheme() != "http" {
        return None;
    }
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return None;
    }
    let host = parsed.host_str()?;
    if parsed.scheme() == "http" && host != "127.0.0.1" && host != "localhost" && host != "::1" {
        return None;
    }
    Some(parsed.origin().ascii_serialization())
}

fn format_format_list(value: Option<&Value>) -> String {
    static ID_RE: OnceLock<Regex> = OnceLock::new();
    let re = ID_RE.get_or_init(|| {
        Regex::new(r"^prompt-runtime\.[a-z0-9][a-z0-9._-]{0,127}$").expect("valid regex")
    });
    let Some(arr) = value.and_then(|v| v.as_array()) else {
        return "unknown".to_string();
    };
    if arr.len() > 32 {
        return "unknown".to_string();
    }
    let mut ids = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(s) = item.as_str() else {
            return "unknown".to_string();
        };
        if !re.is_match(s) {
            return "unknown".to_string();
        }
        ids.push(s);
    }
    if ids.is_empty() {
        "none".to_string()
    } else {
        ids.join(", ")
    }
}

pub type ReadTokenFn<'a> = &'a dyn Fn(&BTreeMap<String, String>) -> Option<String>;
pub type GetMetadataFn<'a> = &'a dyn Fn(&str, &str) -> Option<(u16, String)>;

pub struct DetailedVersionPorts<'a> {
    pub read_token: Option<ReadTokenFn<'a>>,
    pub get_metadata: Option<GetMetadataFn<'a>>,
}

fn default_read_gh_token(env: &BTreeMap<String, String>) -> Option<String> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let args = vec!["auth".to_string(), "token".to_string()];
    let res = run_direct_command("gh", &args, &cwd, env, 2000);
    if res.spawn_error().is_none() && res.exit_code() == Some(0) {
        let t = res.stdout().trim();
        if !t.is_empty() {
            return Some(t.to_string());
        }
    }
    None
}

/// Fetch `/v1/version` metadata enforcing ONE single wall-clock total deadline across
/// TCP connect + response headers + full body read (`test/interpreter-version.test.mjs:117`).
pub fn get_version_metadata_with_deadline(
    origin: &str,
    token: &str,
    total_deadline: Duration,
) -> Option<(u16, String)> {
    let url = Url::parse(origin).ok()?.join("/v1/version").ok()?;
    let token = token.to_string();
    let deadline = Instant::now() + total_deadline;
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let result = (|| {
            let client = reqwest::blocking::Client::builder()
                .connect_timeout(total_deadline)
                .timeout(total_deadline)
                .redirect(reqwest::redirect::Policy::none())
                .build()
                .ok()?;
            let mut resp = client
                .get(url)
                .header("Authorization", format!("Bearer {token}"))
                .send()
                .ok()?;
            let status = resp.status().as_u16();
            let mut raw = Vec::new();
            let mut chunk = [0u8; 4096];
            loop {
                if Instant::now() >= deadline {
                    return None;
                }
                let n = resp.read(&mut chunk).ok()?;
                if n == 0 {
                    break;
                }
                let room = MAX_VERSION_BODY_BYTES.saturating_sub(raw.len());
                if room == 0 {
                    break;
                }
                raw.extend_from_slice(&chunk[..n.min(room)]);
            }
            let body = String::from_utf8(raw).ok()?;
            Some((status, body))
        })();
        let _ = tx.send(result);
    });
    let remaining = deadline.saturating_duration_since(Instant::now());
    rx.recv_timeout(remaining).ok().flatten()
}

fn default_get_version_metadata(origin: &str, token: &str) -> Option<(u16, String)> {
    get_version_metadata_with_deadline(origin, token, VERSION_METADATA_TIMEOUT)
}

pub fn run_detailed_version(
    version: &str,
    env: &BTreeMap<String, String>,
    ports: &DetailedVersionPorts<'_>,
) -> DetailedVersionResult {
    run_detailed_version_with_options(version, env, false, false, ports)
}

pub fn run_detailed_version_with_options(
    version: &str,
    env: &BTreeMap<String, String>,
    verbose: bool,
    json: bool,
    ports: &DetailedVersionPorts<'_>,
) -> DetailedVersionResult {
    static SHA_RE: OnceLock<Regex> = OnceLock::new();
    let sha_re = SHA_RE.get_or_init(|| Regex::new(r"^[a-fA-F0-9]{40}$").expect("valid regex"));

    let prefix = format!("PDD CLI: {version}\n");
    let unknown = if json {
        DetailedVersionResult {
            exit_code: 0,
            stdout: format!(
                "{}\n",
                serde_json::to_string_pretty(&serde_json::json!({
                    "cli_version": version,
                    "interpreter_sha": Value::Null,
                }))
                .unwrap_or_default()
            ),
            stderr: String::new(),
        }
    } else {
        DetailedVersionResult {
            exit_code: 0,
            stdout: format!("{prefix}PDD interpreter: unknown\n"),
            stderr: String::new(),
        }
    };
    let fmt_sha = |sha: &str| -> String {
        if verbose {
            sha.to_string()
        } else {
            sha.chars().take(8).collect()
        }
    };

    let Some(origin) = resolve_runtime_origin(env) else {
        return unknown;
    };
    let token = match ports.read_token {
        Some(f) => f(env),
        None => default_read_gh_token(env),
    };
    let Some(token) = token.filter(|t| !t.trim().is_empty()) else {
        return unknown;
    };
    let answer = match ports.get_metadata {
        Some(f) => f(&origin, &token),
        None => default_get_version_metadata(&origin, &token),
    };
    let Some((200, body)) = answer else {
        return unknown;
    };
    let Ok(Value::Object(metadata)) = serde_json::from_str::<Value>(&body) else {
        return unknown;
    };
    let Some(engine_sha_raw) = metadata
        .get("engine_sha")
        .and_then(|v| v.as_str())
        .filter(|s| sha_re.is_match(s))
    else {
        return unknown;
    };
    let engine_sha = engine_sha_raw.to_ascii_lowercase();
    let has_service = metadata.contains_key("service_sha");
    let service_sha = metadata
        .get("service_sha")
        .and_then(|v| v.as_str())
        .filter(|s| sha_re.is_match(s))
        .map(str::to_ascii_lowercase);
    let formats = metadata.get("formats").and_then(|v| v.as_object());

    if json {
        let mut payload = serde_json::Map::new();
        payload.insert(
            "cli_version".to_string(),
            Value::String(version.to_string()),
        );
        payload.insert("interpreter_sha".to_string(), Value::String(engine_sha));
        if has_service {
            payload.insert(
                "service_sha".to_string(),
                service_sha.map(Value::String).unwrap_or(Value::Null),
            );
        }
        let mut fmt_obj = serde_json::Map::new();
        for key in ["interface", "test", "app_map"] {
            let valid = formats
                .and_then(|f| f.get(key))
                .and_then(valid_format_ids_value);
            fmt_obj.insert(key.to_string(), valid.unwrap_or(Value::Null));
        }
        payload.insert("formats".to_string(), Value::Object(fmt_obj));
        return DetailedVersionResult {
            exit_code: 0,
            stderr: String::new(),
            stdout: format!(
                "{}\n",
                serde_json::to_string_pretty(&Value::Object(payload)).unwrap_or_default()
            ),
        };
    }

    let service_line = if has_service {
        let shown = service_sha
            .as_deref()
            .map(fmt_sha)
            .unwrap_or_else(|| "unknown".to_string());
        format!("PDD service: {shown}\n")
    } else {
        String::new()
    };
    let iface = format_format_list(formats.and_then(|f| f.get("interface")));
    let test_f = format_format_list(formats.and_then(|f| f.get("test")));
    let app_map = format_format_list(formats.and_then(|f| f.get("app_map")));

    DetailedVersionResult {
        exit_code: 0,
        stderr: String::new(),
        stdout: format!(
            "{prefix}PDD interpreter: {}\n{service_line}Interface formats: {iface}\nTest formats: {test_f}\nApp-map formats: {app_map}\n",
            fmt_sha(&engine_sha),
        ),
    }
}

fn valid_format_ids_value(value: &Value) -> Option<Value> {
    static ID_RE: OnceLock<Regex> = OnceLock::new();
    let re = ID_RE.get_or_init(|| {
        Regex::new(r"^prompt-runtime\.[a-z0-9][a-z0-9._-]{0,127}$").expect("valid regex")
    });
    let arr = value.as_array()?;
    if arr.len() > 32 {
        return None;
    }
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item.as_str()?;
        if !re.is_match(s) {
            return None;
        }
        out.push(Value::String(s.to_string()));
    }
    Some(Value::Array(out))
}

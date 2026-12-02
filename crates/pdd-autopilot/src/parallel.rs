//! Parallel worktree resource guards, active worker registry, and candidate selection
//! matching `src/autopilot/parallel-scheduler.mjs` (#3811 + #3816).

use crate::cli_helpers::{flag_str, has_label, AutopilotFlag};
use crate::redaction::autopilot_state_root;
use crate::workflow::{is_valid_branch_ref, WorkflowConfig};
use pdd_infra::fs_safe::{short_hash, write_atomic_private};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

const GIB: f64 = 1024.0 * 1024.0 * 1024.0;
const PROFILE_NAMES: &[&str] = &["laptop", "vm", "custom"];
const PDD_RES_KEYS: &[&str] = &[
    "profile",
    "maxParallel",
    "max_parallel",
    "minFreeRamGb",
    "min_free_ram_gb",
    "minFreeDiskGb",
    "min_free_disk_gb",
    "maxCpuLoad",
    "max_cpu_load",
    "quotaBackoffMs",
    "quota_backoff_ms",
];

#[derive(Debug, Clone, Copy)]
struct ProfilePreset {
    max_parallel: u32,
    min_free_ram_gb: f64,
    min_free_disk_gb: f64,
    max_cpu_load_ratio: f64,
    min_cpu_load_floor: f64,
    quota_backoff_ms: u64,
}

const LAPTOP_PRESET: ProfilePreset = ProfilePreset {
    max_parallel: 2,
    min_free_ram_gb: 4.0,
    min_free_disk_gb: 5.0,
    max_cpu_load_ratio: 0.75,
    min_cpu_load_floor: 2.0,
    quota_backoff_ms: 60_000,
};

const VM_PRESET: ProfilePreset = ProfilePreset {
    max_parallel: 6,
    min_free_ram_gb: 4.0,
    min_free_disk_gb: 15.0,
    max_cpu_load_ratio: 0.9,
    min_cpu_load_floor: 4.0,
    quota_backoff_ms: 60_000,
};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "camelCase")]
pub struct ResourceLimits {
    pub profile: String,
    pub max_parallel: u32,
    pub min_free_ram_gb: f64,
    pub min_free_disk_gb: f64,
    pub max_cpu_load: Option<f64>,
    pub quota_backoff_ms: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ActiveWorkerRecord {
    pub issue: u64,
    pub pid: u32,
    pub worktree_path: String,
    pub started_at: String,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LiveHeadroomMetrics {
    pub free_ram_gb: Option<f64>,
    pub free_disk_gb: Option<f64>,
    pub cpu_load: Option<f64>,
    pub cpu_count: Option<u32>,
    pub pressure_level: Option<u32>,
    pub active_workers: usize,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HeadroomReport {
    pub can_spawn: bool,
    pub effective_limit: u32,
    pub allowed_new: u32,
    pub reasons: Vec<String>,
    pub live: LiveHeadroomMetrics,
    pub pruned_worktrees: Vec<String>,
    pub summary: String,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StatusCapacity {
    pub limits: ResourceLimits,
    pub active_workers: Vec<ActiveWorkerRecord>,
    pub can_spawn: bool,
    pub effective_limit: u32,
    pub allowed_new: u32,
    pub reasons: Vec<String>,
    pub live: LiveHeadroomMetrics,
    pub pruned_worktrees: Vec<String>,
    pub summary: String,
}

fn round1(n: f64) -> f64 {
    (n * 10.0).round() / 10.0
}

fn fmt_gb(n: f64) -> String {
    format!("{:.1} GB", round1(n))
}

fn has_ctrl(s: &str) -> bool {
    s.bytes().any(|b| b < 0x20 || b == 0x7f)
}

pub fn default_worktree_root(cwd: &Path, env: &BTreeMap<String, String>) -> PathBuf {
    let real_repo = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    autopilot_state_root(env)
        .join("worktrees")
        .join(short_hash(&real_repo.to_string_lossy()))
}

pub fn extract_explicit_cli_resources(flags: &BTreeMap<String, AutopilotFlag>) -> Value {
    let mut out = Map::new();
    if let Some(p) = flag_str(flags, &["profile"]) {
        out.insert("profile".to_string(), json!(p));
    }
    if let Some(c) = flag_str(flags, &["concurrency", "maxParallel", "max-parallel"]) {
        out.insert("maxParallel".to_string(), json!(c));
    }
    if let Some(r) = flag_str(flags, &["minFreeRamGb", "min-free-ram-gb"]) {
        out.insert("minFreeRamGb".to_string(), json!(r));
    }
    if let Some(d) = flag_str(flags, &["minFreeDiskGb", "min-free-disk-gb"]) {
        out.insert("minFreeDiskGb".to_string(), json!(d));
    }
    if let Some(cpu) = flag_str(flags, &["maxCpuLoad", "max-cpu-load"]) {
        out.insert("maxCpuLoad".to_string(), json!(cpu));
    }
    Value::Object(out)
}

fn load_pdd_autopilot_resources(
    cwd: &Path,
    base_ref: &str,
    env: &BTreeMap<String, String>,
) -> Option<Value> {
    let branch = base_ref.strip_prefix("origin/").unwrap_or(base_ref);
    if !is_valid_branch_ref(branch) {
        return None;
    }
    let git_ref = format!("origin/{branch}");
    let ls = Command::new("git")
        .args(["ls-tree", "--full-tree", "-z", &git_ref, "--", "pdd.json"])
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .env("GIT_TERMINAL_PROMPT", "0")
        .stdin(Stdio::null())
        .output()
        .ok()?;
    if !ls.status.success() {
        return None;
    }
    let ls_out = String::from_utf8_lossy(&ls.stdout);
    let entries: Vec<&str> = ls_out.split('\0').filter(|s| !s.is_empty()).collect();
    if entries.len() != 1 {
        return None;
    }
    let (meta, path) = entries[0].split_once('\t')?;
    if path != "pdd.json" {
        return None;
    }
    let parts: Vec<&str> = meta.split_whitespace().collect();
    if parts.len() != 3 || parts[1] != "blob" || (parts[0] != "100644" && parts[0] != "100755") {
        return None;
    }
    let cat = Command::new("git")
        .args(["cat-file", "blob", parts[2]])
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .env("GIT_TERMINAL_PROMPT", "0")
        .stdin(Stdio::null())
        .output()
        .ok()?;
    if !cat.status.success() {
        return None;
    }
    let parsed: Value = serde_json::from_slice(&cat.stdout).ok()?;
    parsed
        .get("autopilot")
        .and_then(Value::as_object)
        .and_then(|ap| ap.get("resources"))
        .cloned()
}

fn parse_num_opt(
    raw: Option<&Value>,
    min: f64,
    max: f64,
    integer: bool,
    allow_null: bool,
    name: &str,
) -> Result<Option<f64>, (i32, String, String)> {
    let Some(val) = raw else {
        return Ok(None);
    };
    if val.is_null() {
        if allow_null {
            return Ok(None);
        }
        return Err((
            2,
            format!("Invalid {name}: null"),
            "invalid_flag".to_string(),
        ));
    }
    static NUM_RE: OnceLock<Regex> = OnceLock::new();
    let num_re = NUM_RE.get_or_init(|| Regex::new(r"^-?(?:0|[1-9]\d*)(?:\.\d+)?$").expect("re"));
    let parsed = match val {
        Value::Number(n) => {
            if integer && n.is_f64() {
                f64::NAN
            } else {
                n.as_f64().unwrap_or(f64::NAN)
            }
        }
        Value::String(s) => {
            let t = s.trim();
            if t.is_empty() || !num_re.is_match(t) || (integer && t.contains('.')) {
                f64::NAN
            } else {
                t.parse::<f64>().unwrap_or(f64::NAN)
            }
        }
        _ => f64::NAN,
    };
    if !parsed.is_finite() || parsed < min || parsed > max {
        let kind = if integer { "int" } else { "number" };
        return Err((
            2,
            format!("Invalid {name}: {val} (expected {kind} {min}..{max})"),
            "invalid_flag".to_string(),
        ));
    }
    Ok(Some(if parsed == 0.0 { 0.0 } else { parsed }))
}

fn obj_pick<'a>(obj: Option<&'a Map<String, Value>>, keys: &[&str]) -> Option<&'a Value> {
    let m = obj?;
    for k in keys {
        if let Some(v) = m.get(*k) {
            return Some(v);
        }
    }
    None
}

pub fn resolve_limits_for_repo(
    cwd: &Path,
    base_ref: Option<&str>,
    cfg: &WorkflowConfig,
    flags: &BTreeMap<String, AutopilotFlag>,
    runner: Option<&Value>,
    ignore_runner: bool,
    env: &BTreeMap<String, String>,
) -> Result<ResourceLimits, (i32, String, String)> {
    let pdd_res_val = load_pdd_autopilot_resources(cwd, base_ref.unwrap_or(&cfg.base), env);
    let pdd_obj = match pdd_res_val.as_ref() {
        None => None,
        Some(Value::Object(m)) => {
            for k in m.keys() {
                if !PDD_RES_KEYS.contains(&k.as_str()) {
                    return Err((
                        2,
                        format!("Unknown pdd.json autopilot.resources key \"{k}\""),
                        "invalid_flag".to_string(),
                    ));
                }
            }
            Some(m)
        }
        Some(_) => {
            return Err((
                2,
                "pdd.json autopilot.resources must be an object".to_string(),
                "invalid_flag".to_string(),
            ));
        }
    };

    let cli_val = extract_explicit_cli_resources(flags);
    let cli_obj = cli_val.as_object();
    let cfg_res_val = serde_json::to_value(&cfg.resources).unwrap_or_else(|_| json!({}));
    let cfg_obj = cfg_res_val.as_object();
    let runner_res_obj = if ignore_runner {
        None
    } else {
        runner.and_then(|r| {
            r.get("resourceOverrides")
                .and_then(Value::as_object)
                .or_else(|| r.get("resources").and_then(Value::as_object))
        })
    };

    let higher_profile = obj_pick(cli_obj, &["profile"])
        .or_else(|| obj_pick(pdd_obj, &["profile"]))
        .or_else(|| obj_pick(cfg_obj, &["profile"]));
    let run_obj = if higher_profile.is_none() {
        runner_res_obj
    } else {
        None
    };
    let explicit_profile = higher_profile.or_else(|| obj_pick(run_obj, &["profile"]));
    let raw_profile = match explicit_profile {
        None => "laptop".to_string(),
        Some(Value::String(s)) => s.trim().to_ascii_lowercase(),
        Some(other) => {
            return Err((
                2,
                format!("Invalid profile \"{other}\": expected laptop, vm, or custom"),
                "invalid_flag".to_string(),
            ));
        }
    };
    if !PROFILE_NAMES.contains(&raw_profile.as_str()) {
        return Err((
            2,
            format!("Invalid profile \"{raw_profile}\": expected laptop, vm, or custom"),
            "invalid_flag".to_string(),
        ));
    }
    let preset = if raw_profile == "vm" {
        VM_PRESET
    } else {
        LAPTOP_PRESET
    };
    let host_cpus = std::thread::available_parallelism()
        .map(|n| n.get() as u32)
        .unwrap_or(1)
        .max(1);

    let default_mp = if explicit_profile.is_some() {
        json!(preset.max_parallel)
    } else {
        json!(cfg.max_concurrent.clamp(1, 16))
    };
    let mp_raw = obj_pick(cli_obj, &["maxParallel"])
        .or_else(|| obj_pick(pdd_obj, &["maxParallel", "max_parallel"]))
        .or_else(|| obj_pick(cfg_obj, &["max_parallel", "maxParallel"]))
        .or_else(|| obj_pick(run_obj, &["maxParallel", "max_parallel"]))
        .unwrap_or(&default_mp);
    let max_parallel = parse_num_opt(Some(mp_raw), 1.0, 16.0, true, false, "maxParallel")?
        .unwrap_or(preset.max_parallel as f64) as u32;

    let def_ram = json!(preset.min_free_ram_gb);
    let ram_raw = obj_pick(cli_obj, &["minFreeRamGb"])
        .or_else(|| obj_pick(pdd_obj, &["minFreeRamGb", "min_free_ram_gb"]))
        .or_else(|| obj_pick(cfg_obj, &["min_free_ram_gb", "minFreeRamGb"]))
        .or_else(|| obj_pick(run_obj, &["minFreeRamGb"]))
        .unwrap_or(&def_ram);
    let min_free_ram_gb = parse_num_opt(Some(ram_raw), 0.25, 512.0, false, false, "minFreeRamGb")?
        .unwrap_or(preset.min_free_ram_gb);

    let def_disk = json!(preset.min_free_disk_gb);
    let disk_raw = obj_pick(cli_obj, &["minFreeDiskGb"])
        .or_else(|| obj_pick(pdd_obj, &["minFreeDiskGb", "min_free_disk_gb"]))
        .or_else(|| obj_pick(cfg_obj, &["min_free_disk_gb", "minFreeDiskGb"]))
        .or_else(|| obj_pick(run_obj, &["minFreeDiskGb"]))
        .unwrap_or(&def_disk);
    let min_free_disk_gb =
        parse_num_opt(Some(disk_raw), 0.5, 4096.0, false, false, "minFreeDiskGb")?
            .unwrap_or(preset.min_free_disk_gb);

    let default_cpu_load = 256.0f64.min(round1(
        preset
            .min_cpu_load_floor
            .max((host_cpus as f64) * preset.max_cpu_load_ratio),
    ));
    let def_cpu = json!(default_cpu_load);
    let cpu_raw = obj_pick(cli_obj, &["maxCpuLoad"])
        .or_else(|| obj_pick(pdd_obj, &["maxCpuLoad", "max_cpu_load"]))
        .or_else(|| obj_pick(cfg_obj, &["max_cpu_load", "maxCpuLoad"]))
        .or_else(|| obj_pick(run_obj, &["maxCpuLoad"]))
        .unwrap_or(&def_cpu);
    let max_cpu_load = parse_num_opt(Some(cpu_raw), 0.1, 256.0, false, true, "maxCpuLoad")?;

    let def_q = json!(preset.quota_backoff_ms);
    let q_raw = obj_pick(pdd_obj, &["quotaBackoffMs", "quota_backoff_ms"])
        .or_else(|| obj_pick(cfg_obj, &["quota_backoff_ms", "quotaBackoffMs"]))
        .or_else(|| obj_pick(run_obj, &["quotaBackoffMs"]))
        .unwrap_or(&def_q);
    let quota_backoff_ms =
        parse_num_opt(Some(q_raw), 0.0, 3_600_000.0, true, false, "quotaBackoffMs")?
            .unwrap_or(preset.quota_backoff_ms as f64) as u64;

    Ok(ResourceLimits {
        profile: raw_profile,
        max_parallel,
        min_free_ram_gb,
        min_free_disk_gb,
        max_cpu_load,
        quota_backoff_ms,
    })
}

fn read_available_ram_bytes() -> Option<f64> {
    #[cfg(target_os = "linux")]
    {
        let raw = fs::read_to_string("/proc/meminfo").ok()?;
        let mut avail_kb: Option<f64> = None;
        for line in raw.lines() {
            if let Some(rest) = line.strip_prefix("MemAvailable:") {
                if let Some(tok) = rest.split_whitespace().next() {
                    if let Ok(kb) = tok.parse::<f64>() {
                        avail_kb = Some(kb);
                        break;
                    }
                }
            }
        }
        let host_bytes = avail_kb.map(|kb| kb * 1024.0);
        let cg_free = (|| -> Option<f64> {
            let max_raw = fs::read_to_string("/sys/fs/cgroup/memory.max").ok()?;
            let max_v = max_raw.trim().parse::<f64>().ok()?;
            let cur_raw = fs::read_to_string("/sys/fs/cgroup/memory.current").ok()?;
            let cur_v = cur_raw.trim().parse::<f64>().ok()?;
            Some((max_v - cur_v).max(0.0))
        })();
        match (host_bytes, cg_free) {
            (Some(h), Some(c)) => Some(h.min(c)),
            (Some(h), None) => Some(h),
            (None, Some(c)) => Some(c),
            (None, None) => None,
        }
    }
    #[cfg(target_os = "macos")]
    {
        let out = Command::new("vm_stat").stdin(Stdio::null()).output().ok()?;
        if !out.status.success() {
            return None;
        }
        let text = String::from_utf8_lossy(&out.stdout);
        let mut page_size: f64 = 4096.0;
        let mut free_pages: f64 = 0.0;
        let mut inactive_pages: f64 = 0.0;
        let mut spec_pages: f64 = 0.0;
        for line in text.lines() {
            if let Some(idx) = line.find("page size of ") {
                let after = &line[idx + 13..];
                if let Some(num) = after
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse::<f64>().ok())
                {
                    page_size = num;
                }
            } else if let Some(v) = line.strip_prefix("Pages free:") {
                free_pages = v.trim().trim_end_matches('.').parse().unwrap_or(0.0);
            } else if let Some(v) = line.strip_prefix("Pages inactive:") {
                inactive_pages = v.trim().trim_end_matches('.').parse().unwrap_or(0.0);
            } else if let Some(v) = line.strip_prefix("Pages speculative:") {
                spec_pages = v.trim().trim_end_matches('.').parse().unwrap_or(0.0);
            }
        }
        let total = (free_pages + inactive_pages + spec_pages) * page_size;
        if total > 0.0 {
            Some(total)
        } else {
            None
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        None
    }
}

fn read_cpu_load_1m() -> Option<f64> {
    #[cfg(target_os = "linux")]
    {
        let raw = fs::read_to_string("/proc/loadavg").ok()?;
        raw.split_whitespace().next()?.parse::<f64>().ok()
    }
    #[cfg(target_os = "macos")]
    {
        let out = Command::new("sysctl")
            .args(["-n", "vm.loadavg"])
            .stdin(Stdio::null())
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        let text = String::from_utf8_lossy(&out.stdout);
        let trimmed = text.trim().trim_start_matches('{').trim_end_matches('}');
        trimmed.split_whitespace().next()?.parse::<f64>().ok()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        None
    }
}

fn read_available_disk_bytes(dir: &Path) -> Option<f64> {
    #[cfg(unix)]
    {
        let out = Command::new("df")
            .args(["-Pk"])
            .arg(dir)
            .stdin(Stdio::null())
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        let text = String::from_utf8_lossy(&out.stdout);
        let last = text.lines().last()?;
        let cols: Vec<&str> = last.split_whitespace().collect();
        if cols.len() < 4 {
            return None;
        }
        let avail_kb = cols[3].parse::<f64>().ok()?;
        Some(avail_kb * 1024.0)
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        None
    }
}

fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    #[cfg(unix)]
    {
        let rc = unsafe { libc::kill(pid as libc::pid_t, 0) };
        if rc == 0 {
            true
        } else {
            std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM)
        }
    }
    #[cfg(not(unix))]
    {
        let _ = pid;
        true
    }
}

fn worker_registry_file(state_root: &Path, repo_key: &str) -> Option<PathBuf> {
    let trimmed = repo_key.trim();
    if trimmed.is_empty() || has_ctrl(trimmed) {
        return None;
    }
    Some(state_root.join("workers").join(format!(
        "{}.json",
        short_hash(&trimmed.to_ascii_lowercase())
    )))
}

pub fn read_active_workers(state_root: &Path, repo_key: &str) -> Vec<ActiveWorkerRecord> {
    let Some(file) = worker_registry_file(state_root, repo_key) else {
        return Vec::new();
    };
    let Ok(raw) = fs::read_to_string(&file) else {
        return Vec::new();
    };
    let Ok(parsed) = serde_json::from_str::<Value>(&raw) else {
        return Vec::new();
    };
    let Some(arr) = parsed.get("workers").and_then(Value::as_array) else {
        return Vec::new();
    };
    arr.iter()
        .filter_map(|v| serde_json::from_value::<ActiveWorkerRecord>(v.clone()).ok())
        .filter(|w| is_pid_alive(w.pid))
        .collect()
}

pub fn register_active_worker(state_root: &Path, repo_key: &str, rec: ActiveWorkerRecord) {
    let Some(file) = worker_registry_file(state_root, repo_key) else {
        return;
    };
    let mut workers = read_active_workers(state_root, repo_key);
    workers.retain(|w| w.issue != rec.issue);
    workers.push(rec);
    let payload = json!({ "v": 1, "workers": workers });
    if let Ok(bytes) = serde_json::to_vec_pretty(&payload) {
        let _ = write_atomic_private(&file, &bytes, 0o700, 0o600);
    }
}

pub fn unregister_active_worker(state_root: &Path, repo_key: &str, issue: u64) {
    let Some(file) = worker_registry_file(state_root, repo_key) else {
        return;
    };
    let mut workers = read_active_workers(state_root, repo_key);
    workers.retain(|w| w.issue != issue);
    let payload = json!({ "v": 1, "workers": workers });
    if let Ok(bytes) = serde_json::to_vec_pretty(&payload) {
        let _ = write_atomic_private(&file, &bytes, 0o700, 0o600);
    }
}

pub fn evaluate_machine_headroom(
    cwd: &Path,
    worktree_root: &Path,
    limits: &ResourceLimits,
    active_workers: usize,
) -> HeadroomReport {
    let probe_dir = if worktree_root.is_dir() {
        worktree_root
    } else {
        cwd
    };
    let ram_bytes = read_available_ram_bytes();
    let disk_bytes = read_available_disk_bytes(probe_dir);
    let raw_load = read_cpu_load_1m();
    let cpu_count = std::thread::available_parallelism()
        .ok()
        .map(|n| n.get() as u32);
    let free_ram_gb = ram_bytes.map(|b| round1(b / GIB));
    let free_disk_gb = disk_bytes.map(|b| round1(b / GIB));
    let cpu_load = raw_load.map(round1);

    let mut reasons = Vec::new();
    let mut effective_limit = limits.max_parallel;
    let active_u32 = active_workers as u32;

    match ram_bytes {
        None => {
            effective_limit = effective_limit.min(1);
            reasons.push("capped to 1: free RAM unavailable".to_string());
        }
        Some(b) if b / GIB < limits.min_free_ram_gb => {
            effective_limit = effective_limit.min(active_u32);
            reasons.push(format!(
                "capped by free RAM: {} < {} min",
                fmt_gb(b / GIB),
                fmt_gb(limits.min_free_ram_gb)
            ));
        }
        _ => {}
    }
    if let Some(d) = disk_bytes {
        if d / GIB < limits.min_free_disk_gb {
            effective_limit = effective_limit.min(active_u32);
            reasons.push(format!(
                "capped by free disk: {} < {} min",
                fmt_gb(d / GIB),
                fmt_gb(limits.min_free_disk_gb)
            ));
        }
    }
    if let (Some(max_l), Some(rl)) = (limits.max_cpu_load, raw_load) {
        if rl > max_l {
            effective_limit = effective_limit.min(active_u32);
            reasons.push(format!(
                "capped by CPU load: {} > {} max",
                cpu_load.unwrap_or(rl),
                max_l
            ));
        }
    }

    let allowed_new = effective_limit.saturating_sub(active_u32);
    let summary = if reasons.is_empty() {
        format!("workers={active_workers}/{}", limits.max_parallel)
    } else {
        format!(
            "workers={active_workers}/{} ({})",
            limits.max_parallel,
            reasons.join("; ")
        )
    };

    HeadroomReport {
        can_spawn: allowed_new > 0,
        effective_limit,
        allowed_new,
        reasons,
        live: LiveHeadroomMetrics {
            free_ram_gb,
            free_disk_gb,
            cpu_load,
            cpu_count,
            pressure_level: Some(0),
            active_workers,
        },
        pruned_worktrees: Vec::new(),
        summary,
    }
}

pub fn compute_status_capacity(
    cwd: &Path,
    state_root: &Path,
    repo_key: &str,
    cfg: &WorkflowConfig,
    runner: Option<&Value>,
    env: &BTreeMap<String, String>,
) -> StatusCapacity {
    let empty_flags = BTreeMap::new();
    let limits =
        resolve_limits_for_repo(cwd, Some(&cfg.base), cfg, &empty_flags, runner, false, env)
            .unwrap_or_else(|_| ResourceLimits {
                profile: "laptop".to_string(),
                max_parallel: LAPTOP_PRESET.max_parallel,
                min_free_ram_gb: LAPTOP_PRESET.min_free_ram_gb,
                min_free_disk_gb: LAPTOP_PRESET.min_free_disk_gb,
                max_cpu_load: Some(2.0),
                quota_backoff_ms: LAPTOP_PRESET.quota_backoff_ms,
            });
    let workers = read_active_workers(state_root, repo_key);
    let wt_root = default_worktree_root(cwd, env);
    let hr = evaluate_machine_headroom(cwd, &wt_root, &limits, workers.len());
    StatusCapacity {
        limits,
        active_workers: workers,
        can_spawn: hr.can_spawn,
        effective_limit: hr.effective_limit,
        allowed_new: hr.allowed_new,
        reasons: hr.reasons,
        live: hr.live,
        pruned_worktrees: hr.pruned_worktrees,
        summary: hr.summary,
    }
}

pub fn extract_open_pr_issues(
    open_pulls: Option<&[Value]>,
    gql_pulls: Option<&Value>,
    repo_full_name: &str,
) -> HashSet<u64> {
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    static TITLE_RE: OnceLock<Regex> = OnceLock::new();
    static BRANCH_RE: OnceLock<Regex> = OnceLock::new();
    let close_re = CLOSE_RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s+#([1-9]\d*)\b").expect("re")
    });
    let title_re = TITLE_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:Fix|Feat|Feature|Refactor|Test|Docs|Chore)\s+#([1-9]\d*)\b")
            .expect("re")
    });
    let branch_re = BRANCH_RE
        .get_or_init(|| Regex::new(r"(?i)(?:^|[/-])issue-([1-9]\d*)(?:$|[/-])").expect("re"));
    let repo_lo = repo_full_name.trim().to_ascii_lowercase();
    let mut set = HashSet::new();

    let scan_refs = |refs: Option<&[Value]>, out: &mut HashSet<u64>| {
        let Some(arr) = refs else { return };
        for r in arr {
            if let Some(n) = r.as_u64().filter(|n| *n > 0) {
                out.insert(n);
                continue;
            }
            if let Some(obj) = r.as_object() {
                let nwo = obj
                    .get("repository")
                    .and_then(|v| v.get("nameWithOwner"))
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_ascii_lowercase();
                if !nwo.is_empty() && !repo_lo.is_empty() && nwo != repo_lo {
                    continue;
                }
                if let Some(n) = obj.get("number").and_then(Value::as_u64).filter(|n| *n > 0) {
                    out.insert(n);
                }
            }
        }
    };

    if let Some(pulls) = open_pulls {
        for p in pulls {
            let Some(obj) = p.as_object() else { continue };
            if obj.get("state").and_then(Value::as_str).unwrap_or("open") != "open" {
                continue;
            }
            let body = obj.get("body").and_then(Value::as_str).unwrap_or("");
            for cap in close_re.captures_iter(body) {
                if let Ok(n) = cap[1].parse::<u64>() {
                    set.insert(n);
                }
            }
            let title = obj
                .get("title")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim();
            if let Some(cap) = title_re.captures(title) {
                if let Ok(n) = cap[1].parse::<u64>() {
                    set.insert(n);
                }
            }
            let head_ref = p.pointer("/head/ref").and_then(Value::as_str).unwrap_or("");
            if let Some(cap) = branch_re.captures(head_ref) {
                if let Ok(n) = cap[1].parse::<u64>() {
                    set.insert(n);
                }
            }
            scan_refs(
                p.pointer("/closingIssuesReferences/nodes")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    .or_else(|| {
                        obj.get("closing_issues")
                            .and_then(Value::as_array)
                            .map(Vec::as_slice)
                    }),
                &mut set,
            );
        }
    }
    if let Some(nodes) = gql_pulls
        .and_then(|v| v.pointer("/data/repository/pullRequests/nodes"))
        .and_then(Value::as_array)
    {
        for n in nodes {
            scan_refs(
                n.pointer("/closingIssuesReferences/nodes")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice),
                &mut set,
            );
        }
    }
    set
}

pub fn select_tick_candidates(
    open_issues: &[Value],
    open_pulls: Option<&[Value]>,
    gql_pulls: Option<&Value>,
    repo_full_name: &str,
    cfg: &WorkflowConfig,
    ledger_rows: &[Value],
) -> Vec<Value> {
    let mut planner_rank: HashMap<u64, usize> = HashMap::new();
    if let Some(latest_cluster) = ledger_rows.iter().rev().find(|e| {
        e.get("event").and_then(Value::as_str) == Some("cluster")
            && e.get("bundles").is_some_and(Value::is_array)
    }) {
        if let Some(ind) = latest_cluster.get("independent").and_then(Value::as_array) {
            for item in ind {
                let n = item
                    .as_u64()
                    .or_else(|| item.get("issue").and_then(Value::as_u64))
                    .unwrap_or(0);
                if n > 0 && !planner_rank.contains_key(&n) {
                    let next = planner_rank.len();
                    planner_rank.insert(n, next);
                }
            }
        }
        if let Some(buns) = latest_cluster.get("bundles").and_then(Value::as_array) {
            for b in buns {
                let p = b.get("parent").and_then(Value::as_u64).unwrap_or(0);
                if p > 0 && !planner_rank.contains_key(&p) {
                    let next = planner_rank.len();
                    planner_rank.insert(p, next);
                }
            }
        }
    }

    let mut quiet_skips: HashMap<u64, (String, bool)> = HashMap::new();
    for e in ledger_rows {
        if e.get("event").and_then(Value::as_str) != Some("tick") {
            continue;
        }
        let Some(n) = e.get("issue").and_then(Value::as_u64).filter(|n| *n > 0) else {
            continue;
        };
        if e.get("status").and_then(Value::as_str) == Some("out-of-scope") {
            let upd = e
                .get("issueUpdatedAt")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let had = e.get("hadLabel").and_then(Value::as_bool) == Some(true);
            quiet_skips.insert(n, (upd, had));
        } else {
            quiet_skips.remove(&n);
        }
    }

    let open_pr_set = extract_open_pr_issues(open_pulls, gql_pulls, repo_full_name);
    let cfg_lbl = cfg.label.to_ascii_lowercase();
    let excl_set: HashSet<String> = cfg
        .exclude_labels
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .collect();
    let fallback_rank = planner_rank.len();

    let mut cands: Vec<Value> = open_issues
        .iter()
        .filter(|it| {
            let n = it.get("number").and_then(Value::as_u64).unwrap_or(0);
            let has_cfg = has_label(it, &cfg_lbl);
            if has_label(it, "pdd:working")
                || open_pr_set.contains(&n)
                || (cfg.require_label && !has_cfg)
            {
                return false;
            }
            if !excl_set.is_empty() {
                if let Some(labels) = it.get("labels").and_then(Value::as_array) {
                    let has_excl = labels.iter().any(|l| {
                        let name = l
                            .as_str()
                            .or_else(|| l.get("name").and_then(Value::as_str))
                            .unwrap_or("");
                        excl_set.contains(&name.to_ascii_lowercase())
                    });
                    if has_excl {
                        return false;
                    }
                }
            }
            if let Some((sk_upd, sk_had)) = quiet_skips.get(&n) {
                let cur_upd = it.get("updated_at").and_then(Value::as_str).unwrap_or("");
                if cur_upd == sk_upd && !(has_cfg && !*sk_had) {
                    return false;
                }
            }
            true
        })
        .cloned()
        .collect();

    cands.sort_by_key(|it| {
        let n = it.get("number").and_then(Value::as_u64).unwrap_or(0);
        let rank = planner_rank.get(&n).copied().unwrap_or(fallback_rank);
        (!has_label(it, &cfg_lbl), rank)
    });
    cands
}

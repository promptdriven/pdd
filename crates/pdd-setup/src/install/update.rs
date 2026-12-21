// Prompt: prompts/cli/cli-update.prompt.md

use super::kind::{
    canonical_dir, classify_install_kind_with_owner_uid, classify_non_self_updatable_native_bin,
    detect_native_pdd_binary, format_npm_install_command, format_npm_uninstall_command,
    has_legacy_unscoped_pdd, is_native_binary, is_native_binary_magic, npm_command_for_install,
    quote_shell_arg, resolve_installed_bin_entry, resolve_installed_root, scrub_volta_env,
    InstallClassification, PathOwnerUidFn, PythonUpgrade,
};
use super::native_release::download_and_replace_native_binary;
pub use super::native_release::{find_native_release_asset, NativeReleaseAsset};
use super::path_diag::{format_host_install_warnings, DiagnoseHostOptions, ProbeSpawnFn};
use crate::release::{is_newer_release, parse_release_version, pick_latest_release};
use crate::skills::{find_skills, parse_abs_env_path, SyncSkillsOptions, BUNDLED_VERSION};
use pdd_infra::fs_safe::{read_json_object_quiet, resolve_pdd_state_base};
use pdd_infra::subprocess::{lookup_env_ci, run_direct_command, ExecResult};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

mod preview;
pub use preview::preview_cli_update;

fn skip_label(kind: &str) -> &'static str {
    match kind {
        "git-checkout" => "a Git checkout",
        "homebrew" => "a Homebrew installation",
        "cargo" => "a Cargo installation",
        "pypi" => "a Python (PyPI) installation",
        "pnpm" => "a pnpm-managed installation",
        "npx" => "an ephemeral npx cache",
        "local-project" => "a local project node_modules installation",
        "unowned-prefix" => "a non-user-owned npm prefix",
        _ => "this installation",
    }
}

pub type GithubFetchFn<'a> = &'a dyn Fn(&str) -> Result<Value, String>;

pub(super) fn default_github_fetch(endpoint: &str) -> Result<Value, String> {
    let client = reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .timeout(Duration::from_millis(10000))
        .build()
        .map_err(|e| e.to_string())?;
    let resp = client
        .get(format!("https://api.github.com/{endpoint}"))
        .header("Accept", "application/vnd.github+json")
        .header("User-Agent", "pdd-cli")
        .send()
        .map_err(|e| e.to_string())?;
    if !resp.status().is_success() {
        return Err(format!("HTTP {}", resp.status().as_u16()));
    }
    serde_json::from_reader(resp.take(4 * 1024 * 1024)).map_err(|e| e.to_string())
}

fn default_spawn(
    program: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> ExecResult {
    run_direct_command(program, args, cwd, env, timeout_ms)
}

fn query_github_json(
    endpoint: &str,
    env: &BTreeMap<String, String>,
    cwd: &Path,
    fetch_override: Option<GithubFetchFn<'_>>,
    spawn_override: Option<ProbeSpawnFn<'_>>,
) -> Result<Value, String> {
    let mut fetch_err: Option<String> = None;
    let try_fetch = fetch_override.is_some() || spawn_override.is_none();
    if try_fetch {
        let res = match fetch_override {
            Some(f) => f(endpoint),
            None => default_github_fetch(endpoint),
        };
        match res {
            Ok(val) => return Ok(val),
            Err(err) => {
                fetch_err = Some(err.clone());
                if spawn_override.is_none() && fetch_override.is_some() {
                    return Err(err);
                }
            }
        }
    }
    let spawn = spawn_override.unwrap_or(&default_spawn);
    let args = vec!["api".to_string(), endpoint.to_string()];
    let reply = spawn("gh", &args, cwd, env, 10000);
    if reply.signal().is_some() || reply.exit_code() != Some(0) || reply.spawn_error().is_some() {
        let detail = [
            reply.stderr().trim(),
            reply.stdout().trim(),
            reply.spawn_error().unwrap_or(""),
            fetch_err.as_deref().unwrap_or(""),
        ]
        .into_iter()
        .find(|s| !s.is_empty())
        .unwrap_or("gh api failed");
        let first = detail.lines().next().unwrap_or(detail);
        return Err(first.to_string());
    }
    serde_json::from_str(if reply.stdout().trim().is_empty() {
        "null"
    } else {
        reply.stdout()
    })
    .map_err(|e| e.to_string())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpdateTarget {
    pub channel: String,
    pub r#ref: String,
    pub version: Option<String>,
    pub sha: Option<String>,
    pub npm_spec: Option<String>,
    pub spec: String,
}

fn find_picked_release_object(payload: &Value, tag: &str) -> Value {
    match payload {
        Value::Array(arr) => arr
            .iter()
            .find(|item| item.get("tag_name").and_then(Value::as_str).map(str::trim) == Some(tag))
            .cloned()
            .unwrap_or(Value::Null),
        Value::Object(_) => payload.clone(),
        _ => Value::Null,
    }
}

fn resolve_release_update_target_with_release(
    env: &BTreeMap<String, String>,
    cwd: &Path,
    fetch_override: Option<GithubFetchFn<'_>>,
    spawn_override: Option<ProbeSpawnFn<'_>>,
) -> Result<(UpdateTarget, Value), String> {
    let payload = query_github_json(
        "repos/promptdriven/pdd/releases?per_page=10",
        env,
        cwd,
        fetch_override,
        spawn_override,
    )?;
    let picked = pick_latest_release(&payload)
        .ok_or_else(|| "Could not find a valid PDD release tag".to_string())?;
    let release_obj = find_picked_release_object(&payload, &picked.tag);
    let npm_spec = format!("@promptdriven/pdd@{}", picked.version);
    Ok((
        UpdateTarget {
            channel: "release".to_string(),
            r#ref: picked.tag,
            version: Some(picked.version),
            sha: None,
            npm_spec: Some(npm_spec.clone()),
            spec: npm_spec,
        },
        release_obj,
    ))
}

pub fn resolve_release_update_target(
    env: &BTreeMap<String, String>,
    cwd: &Path,
    fetch_override: Option<GithubFetchFn<'_>>,
    spawn_override: Option<ProbeSpawnFn<'_>>,
) -> Result<UpdateTarget, String> {
    resolve_release_update_target_with_release(env, cwd, fetch_override, spawn_override)
        .map(|(target, _)| target)
}

struct NpmActionResult {
    ok: bool,
    raw: String,
    detail: String,
    stdout: String,
}

fn run_npm_action(
    spawn_fn: ProbeSpawnFn<'_>,
    install: &InstallClassification,
    action: &str,
    spec: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> NpmActionResult {
    let repairing = action == "repair";
    let mut invocation = npm_command_for_install(
        install,
        if repairing { "install" } else { action },
        spec,
        env,
    );
    // The native program lives in an optional platform package. Ask for it on every install,
    // so an `omit=optional` npm config cannot leave the updated pdd without it.
    if repairing || action == "install" {
        invocation
            .args
            .insert(invocation.args.len() - 1, "--include=optional".to_string());
    }
    let res = spawn_fn(
        &invocation.command,
        &invocation.args,
        cwd,
        &invocation.env,
        timeout_ms,
    );
    let ok = res.exit_code() == Some(0) && res.spawn_error().is_none() && res.signal().is_none();
    let sig_note = res
        .signal()
        .map(|s| format!("killed by {s}"))
        .unwrap_or_default();
    let err_msg = res.spawn_error().unwrap_or(&sig_note);
    let raw = format!("{}\n{}\n{err_msg}", res.stderr(), res.stdout());
    let first = [res.stderr().trim(), res.stdout().trim(), err_msg]
        .into_iter()
        .find(|s| !s.is_empty())
        .unwrap_or("");
    let detail = if first.is_empty() {
        format!("npm {action} failed")
    } else {
        first.lines().next().unwrap_or(first).to_string()
    };
    NpmActionResult {
        ok,
        raw,
        detail,
        stdout: res.stdout().to_string(),
    }
}

fn is_usable_platform_binary(path: &Path) -> bool {
    let Ok(metadata) = fs::metadata(path) else {
        return false;
    };
    if !metadata.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if metadata.permissions().mode() & 0o111 == 0 {
            return false;
        }
    }
    let Ok(file) = fs::File::open(path) else {
        return false;
    };
    let mut header = Vec::with_capacity(64);
    if file.take(64).read_to_end(&mut header).is_err() || header.len() < 4 {
        return false;
    }
    if header.starts_with(b"#!") {
        return true;
    }
    match std::env::consts::OS {
        "linux" => {
            let machine = if cfg!(target_arch = "x86_64") {
                0x3e
            } else {
                0xb7
            };
            header.len() == 64
                && header.starts_with(b"\x7fELF")
                && header[5] == 1
                && u16::from_le_bytes([header[18], header[19]]) == machine
        }
        "macos" => {
            header.len() >= 32
                && !header.starts_with(b"\x7fELF")
                && !header.starts_with(b"MZ")
                && is_native_binary_magic(&[header[0], header[1], header[2], header[3]])
        }
        "windows" => header.len() == 64 && header.starts_with(b"MZ"),
        _ => false,
    }
}

pub(super) fn resolve_npm_native_pdd_binary(package: &Path) -> Option<PathBuf> {
    let (platform, binary) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => ("linux-x64", "pdd"),
        ("linux", "aarch64") => ("linux-arm64", "pdd"),
        ("macos", "x86_64") => ("darwin-x64", "pdd"),
        ("macos", "aarch64") => ("darwin-arm64", "pdd"),
        ("windows", "x86_64") => ("win32-x64", "pdd.exe"),
        _ => return None,
    };
    let native_name = format!("pdd-{platform}");
    let nested = package
        .join("node_modules/@promptdriven")
        .join(&native_name);
    let hoisted = package.parent().map(|parent| parent.join(&native_name));
    let version = read_json_object_quiet(&package.join("package.json"));
    let expected = version
        .as_ref()
        .and_then(|p| p.get("version"))
        .and_then(Value::as_str)?;
    let native = std::iter::once(nested)
        .chain(hoisted)
        .find(|native| native.join("package.json").is_file())?;
    let manifest = read_json_object_quiet(&native.join("package.json"));
    if manifest
        .as_ref()
        .and_then(|p| p.get("version"))
        .and_then(Value::as_str)
        != Some(expected)
    {
        return None;
    }
    let bin_path = native.join("bin").join(binary);
    is_usable_platform_binary(&bin_path).then_some(bin_path)
}

// Match the npm launcher's platform packages. A caller's executable override is not
// evidence that the npm installation itself has its native runtime.
fn npm_native_installed(package: &Path) -> Option<bool> {
    let _platform_supported = matches!(
        (std::env::consts::OS, std::env::consts::ARCH),
        ("linux", "x86_64")
            | ("linux", "aarch64")
            | ("macos", "x86_64")
            | ("macos", "aarch64")
            | ("windows", "x86_64")
    );
    if !_platform_supported {
        return None;
    }
    Some(resolve_npm_native_pdd_binary(package).is_some())
}

pub(super) fn read_npm_release_version(
    spawn_fn: ProbeSpawnFn<'_>,
    install: &InstallClassification,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Option<String>, String> {
    static MISSING_VERSION: OnceLock<Regex> = OnceLock::new();
    let reply = run_npm_action(
        spawn_fn,
        install,
        "view",
        "@promptdriven/pdd@latest",
        cwd,
        env,
        15000,
    );
    if !reply.ok {
        let missing = MISSING_VERSION.get_or_init(|| Regex::new(r"\b(?:E404|ETARGET)\b").unwrap());
        return if missing.is_match(&reply.raw) {
            Ok(None)
        } else {
            Err(reply.detail)
        };
    }
    if reply.stdout.trim().is_empty() {
        return Ok(None);
    }
    // npm 10 and 11 print "x.y.z"; npm 12 prints ["x.y.z"].
    let version = serde_json::from_str::<String>(&reply.stdout)
        .or_else(|_| serde_json::from_str::<[String; 1]>(&reply.stdout).map(|[version]| version))
        .ok()
        .filter(|version| parse_release_version(version).as_deref() == Some(version.as_str()));
    version
        .map(Some)
        .ok_or_else(|| "npm did not return a stable release version".to_string())
}

#[derive(Debug, Clone)]
pub struct SkippedSkillItem {
    pub folder: String,
    pub stale: String,
    pub details: String,
    pub recovery: String,
}

#[derive(Debug, Clone)]
pub struct FailedSkillItem {
    pub folder: String,
    pub reason: String,
    pub recovery: String,
}

#[derive(Debug, Clone, Default)]
pub struct CliUpdateResult {
    pub exit_code: i32,
    pub cli_updated: bool,
    pub from_version: Option<String>,
    pub to_version: Option<String>,
    pub updated_skills: Vec<String>,
    pub skipped_skills: Vec<SkippedSkillItem>,
    pub failed_skills: Vec<FailedSkillItem>,
}

struct ParsedSetupOutput {
    lines: Vec<String>,
    updated_skills: Vec<String>,
    skipped_skills: Vec<SkippedSkillItem>,
    updated_mcp: Vec<String>,
}

fn parse_setup_update_output(raw_stdout: &str) -> ParsedSetupOutput {
    static INSTALLED_RE: OnceLock<Regex> = OnceLock::new();
    static REMOVED_RE: OnceLock<Regex> = OnceLock::new();
    static STALE_RE: OnceLock<Regex> = OnceLock::new();
    static RETIRED_RE: OnceLock<Regex> = OnceLock::new();
    static MCP_RE: OnceLock<Regex> = OnceLock::new();

    let installed_re = INSTALLED_RE.get_or_init(|| {
        Regex::new(r"^(?:Installed|Updated) \d+ PDD skills? (?:to|in) (.+): ").expect("valid regex")
    });
    let removed_re = REMOVED_RE.get_or_init(|| {
        Regex::new(r"^Removed retired PDD skills from (.+): ").expect("valid regex")
    });
    let stale_re = STALE_RE.get_or_init(|| {
        Regex::new(r"^PDD skills in (.+?) (are older than|differ from) ").expect("valid regex")
    });
    let retired_re = RETIRED_RE.get_or_init(|| {
        Regex::new(r"^Retired PDD skills remain in (.+?) \(pdd ").expect("valid regex")
    });
    let mcp_re = MCP_RE.get_or_init(|| {
        Regex::new(r"^Updated PDD (?:Simulator )?MCP tools ").expect("valid regex")
    });

    let lines: Vec<String> = raw_stdout
        .lines()
        .map(|l| l.trim_end().to_string())
        .filter(|l| !l.is_empty())
        .collect();
    let mut updated_set = Vec::new();
    let mut seen_updated = HashSet::new();
    let mut skipped_skills = Vec::new();
    let mut updated_mcp = Vec::new();

    for line in &lines {
        if let Some(caps) = installed_re.captures(line) {
            let folder = caps[1].to_string();
            if seen_updated.insert(folder.clone()) {
                updated_set.push(folder);
            }
            continue;
        }
        if let Some(caps) = removed_re.captures(line) {
            let folder = caps[1].to_string();
            if seen_updated.insert(folder.clone()) {
                updated_set.push(folder);
            }
            continue;
        }
        if let Some(caps) = stale_re.captures(line) {
            skipped_skills.push(SkippedSkillItem {
                folder: caps[1].to_string(),
                stale: if &caps[2] == "differ from" {
                    "differs".to_string()
                } else {
                    "older".to_string()
                },
                details: line.clone(),
                recovery: "pdd setup".to_string(),
            });
            continue;
        }
        if let Some(caps) = retired_re.captures(line) {
            skipped_skills.push(SkippedSkillItem {
                folder: caps[1].to_string(),
                stale: "older".to_string(),
                details: line.clone(),
                recovery: "pdd setup".to_string(),
            });
            continue;
        }
        if mcp_re.is_match(line) {
            updated_mcp.push(line.clone());
        }
    }

    ParsedSetupOutput {
        lines,
        updated_skills: updated_set,
        skipped_skills,
        updated_mcp,
    }
}

pub struct CliUpdateOptions<'a> {
    pub env: &'a BTreeMap<String, String>,
    pub package_root: &'a Path,
    pub current_bin: Option<&'a Path>,
    pub home: Option<&'a Path>,
    pub cwd: &'a Path,
    pub state_home: Option<&'a Path>,
    pub uid_override: Option<Option<u32>>,
    pub fetch_override: Option<GithubFetchFn<'a>>,
    pub spawn_override: Option<ProbeSpawnFn<'a>>,
    pub skip_host_warnings: bool,
    pub skip_delegated_setup: bool,
}

fn current_exe_if_pdd_binary() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let stem = exe.file_stem()?.to_str()?;
    if stem.eq_ignore_ascii_case("pdd") && is_native_binary(&exe) {
        Some(exe)
    } else {
        None
    }
}

/// Classify the active CLI install, checking the running native executable BEFORE
/// inspecting `package_root` (`PDD_PACKAGE_ROOT`) so a native Rust `pdd` binary can NEVER
/// be misclassified as `"npm-global"` and overwritten by `npm install -g`.
pub(super) fn resolve_update_install(
    opts: &CliUpdateOptions<'_>,
    owner_uid_override: Option<PathOwnerUidFn<'_>>,
) -> (InstallClassification, Option<PathBuf>) {
    // When invoked through the npm launcher (`PDD_LAUNCHER=npm-native`) or the PyPI launcher
    // (`PDD_LAUNCHER=pypi-native`), `pdd update` classifies the launcher's package root (e.g.
    // `git-checkout`, `npm-global` or `pypi`). Standalone native binaries set neither and
    // always resolve as `native-binary` first (preserving wave-C item 3).
    let launched_via_package = matches!(
        opts.env.get("PDD_LAUNCHER").map(String::as_str),
        Some("npm-native" | "pypi-native")
    );
    // A directly invoked npm platform binary still belongs to its enclosing package.
    // Never trust a package-root override alone to select a different installation.
    let packaged_binary = opts.current_bin.is_some_and(|bin| {
        bin.starts_with(opts.package_root)
            && opts
                .package_root
                .ends_with("node_modules/@promptdriven/pdd")
            && resolve_npm_native_pdd_binary(opts.package_root).as_deref() == Some(bin)
    });
    let explicit_native = if launched_via_package || packaged_binary {
        None
    } else {
        opts.current_bin
            .filter(|p| is_native_binary(p))
            .map(Path::to_path_buf)
            .or_else(current_exe_if_pdd_binary)
    };
    if let Some(native_bin) = explicit_native {
        // A pdd-cli wheel binary (`.../pdd_cli/_bin/pdd`) run directly, or through a symlink,
        // is still a PyPI install.
        let real_bin = fs::canonicalize(&native_bin).unwrap_or_else(|_| native_bin.clone());
        let wheel_root = real_bin
            .parent()
            .and_then(|bin_dir| (bin_dir.file_name()? == "_bin").then_some(bin_dir.parent()?));
        if let Some(root) = wheel_root {
            let install = classify_install_kind_with_owner_uid(
                root,
                opts.env,
                opts.uid_override,
                owner_uid_override,
            );
            if matches!(install.kind.as_str(), "pypi" | "git-checkout") {
                return (install, None);
            }
        }
        if let Some(refused) = classify_non_self_updatable_native_bin(&native_bin, &real_bin) {
            return (refused, None);
        }
        let real_root =
            fs::canonicalize(opts.package_root).unwrap_or_else(|_| opts.package_root.to_path_buf());
        let prefix = native_bin
            .parent()
            .map(Path::to_path_buf)
            .or_else(|| Some(real_root.clone()));
        return (
            InstallClassification {
                kind: "native-binary".to_string(),
                prefix,
                volta_home: None,
                npm_bin: None,
                package_name: None,
                is_legacy_unscoped: false,
                real_package_root: Some(real_root),
                hint: None,
            },
            Some(native_bin),
        );
    }
    let install = classify_install_kind_with_owner_uid(
        opts.package_root,
        opts.env,
        opts.uid_override,
        owner_uid_override,
    );
    let detected_bin = if install.kind == "native-binary" {
        install
            .real_package_root
            .as_deref()
            .and_then(detect_native_pdd_binary)
            .or_else(|| detect_native_pdd_binary(opts.package_root))
    } else {
        None
    };
    if let Some(ref bin) = detected_bin {
        let real_bin = fs::canonicalize(bin).unwrap_or_else(|_| bin.clone());
        if let Some(refused) = classify_non_self_updatable_native_bin(bin, &real_bin) {
            return (refused, None);
        }
    }
    (install, detected_bin)
}

fn resolve_native_current_version(real_pkg_root: &Path) -> String {
    if detect_native_pdd_binary(real_pkg_root).is_none() {
        return BUNDLED_VERSION.to_string();
    }
    read_json_object_quiet(&real_pkg_root.join("package.json"))
        .and_then(|p| {
            p.get("version")
                .and_then(|v| v.as_str())
                .map(str::to_string)
        })
        .filter(|v| parse_release_version(v).is_some())
        .unwrap_or_else(|| BUNDLED_VERSION.to_string())
}

fn clear_release_check_cache(opts: &CliUpdateOptions<'_>, state_root: &Path) {
    let mut cache_paths = HashSet::new();
    if !state_root.as_os_str().is_empty() {
        cache_paths.insert(state_root.join("release-check.json"));
    }
    let env_state = resolve_pdd_state_base(opts.env);
    if !env_state.as_os_str().is_empty() {
        cache_paths.insert(env_state.join("release-check.json"));
    }
    for cp in cache_paths {
        let _ = fs::remove_file(cp);
    }
}

fn sync_user_skills_in_process(
    skill_pkg_root: Option<&Path>,
    opts: &CliUpdateOptions<'_>,
    resolved_home: &Path,
    state_root: &Path,
    updated_skills: &mut Vec<String>,
    skipped_skills: &mut Vec<SkippedSkillItem>,
    failed_skills: &mut Vec<FailedSkillItem>,
) {
    let claude_dir = parse_abs_env_path(opts.env, "CLAUDE_CONFIG_DIR");
    let codex_home = parse_abs_env_path(opts.env, "CODEX_HOME");
    let sync_res = crate::project::sync_owned_user_skills_and_global_blocks(&SyncSkillsOptions {
        package_root: skill_pkg_root,
        home: resolved_home,
        claude_config_dir: claude_dir.as_deref(),
        codex_home: codex_home.as_deref(),
        state_root: (!state_root.as_os_str().is_empty()).then_some(state_root),
        env: opts.env,
        force: true,
    });
    for p in sync_res.updated {
        updated_skills.push(p.to_string_lossy().into_owned());
    }
    for (folder, err) in sync_res.errors {
        failed_skills.push(FailedSkillItem {
            folder: folder.to_string_lossy().into_owned(),
            reason: err,
            recovery: "pdd setup".to_string(),
        });
    }
    let failed_canon: HashSet<PathBuf> = failed_skills
        .iter()
        .map(|f| canonical_dir(Path::new(&f.folder)))
        .collect();
    let mut seen_skip = HashSet::new();
    if let Ok(rows) = find_skills(
        skill_pkg_root,
        opts.cwd,
        resolved_home,
        claude_dir.as_deref(),
        codex_home.as_deref(),
    ) {
        for row in rows {
            let Some(folder) = row.found.as_deref().or(row.root.as_deref()) else {
                continue;
            };
            let has_stale = row.found.is_some() && row.stale.is_some();
            let has_retired = !row.retired_skills.is_empty();
            if !has_stale && !has_retired {
                continue;
            }
            let key = canonical_dir(folder);
            if failed_canon.contains(&key) || !seen_skip.insert(key) {
                continue;
            }
            let mut detail_parts: Vec<String> = row
                .stale_skills
                .iter()
                .map(|s| {
                    let ver = s.version.as_deref().unwrap_or("unknown");
                    if s.state == "older" {
                        format!("{} is {ver}", s.name)
                    } else {
                        format!("{} differs (version {ver})", s.name)
                    }
                })
                .collect();
            for r in &row.retired_skills {
                let ver = r
                    .version
                    .as_deref()
                    .map(|v| format!(" ({v})"))
                    .unwrap_or_default();
                detail_parts.push(format!("retired {}{ver}", r.name));
            }
            let recovery = if row.scope.as_deref() == Some("project") {
                "npx skills add promptdriven/pdd -a codex -a claude-code -y"
            } else if has_retired && !has_stale {
                "pdd setup"
            } else {
                "npx skills add promptdriven/pdd -g -a codex -a claude-code -y"
            };
            skipped_skills.push(SkippedSkillItem {
                folder: folder.to_string_lossy().into_owned(),
                stale: row.stale.unwrap_or_else(|| "older".to_string()),
                details: detail_parts.join(", "),
                recovery: recovery.to_string(),
            });
        }
    }
}

struct DelegatedSetupOutcome {
    used: bool,
    lines: Vec<String>,
    updated_skills: Vec<String>,
    skipped_skills: Vec<SkippedSkillItem>,
    failed_skills: Vec<FailedSkillItem>,
    updated_mcp: Vec<String>,
    stderr: String,
}

fn run_delegated_setup_update(
    spawn_fn: ProbeSpawnFn<'_>,
    delegate_bin: &Path,
    child_env: &BTreeMap<String, String>,
    cwd: &Path,
    fallback_folder: &Path,
    recovery: &str,
) -> DelegatedSetupOutcome {
    let cmd = delegate_bin.to_string_lossy().into_owned();
    let run_setup = |flag: &str| {
        let args = ["setup".to_string(), flag.to_string()];
        spawn_fn(&cmd, &args, cwd, child_env, 60000)
    };
    let mut flag = "--update";
    let mut setup_res = run_setup(flag);
    if setup_res.exit_code() == Some(2) && setup_res.stderr().contains(flag) {
        // PDD 0.1.60 and earlier used this flag for the same setup operation.
        flag = "--upgrade";
        setup_res = run_setup(flag);
    }
    let setup_code = setup_res.exit_code().unwrap_or(1);
    if setup_code == 2 && setup_res.stderr().contains(flag) {
        return DelegatedSetupOutcome {
            used: false,
            lines: Vec::new(),
            updated_skills: Vec::new(),
            skipped_skills: Vec::new(),
            failed_skills: Vec::new(),
            updated_mcp: Vec::new(),
            stderr: String::new(),
        };
    }
    let parsed = parse_setup_update_output(setup_res.stdout());
    let delegated_err = setup_res.stderr().trim().to_string();
    let mut failed_skills = Vec::new();
    if setup_code != 0 || setup_res.spawn_error().is_some() || setup_res.signal().is_some() {
        let sig_note = setup_res
            .signal()
            .map(|s| format!("killed by {s}"))
            .unwrap_or_default();
        let detail = [
            delegated_err.as_str(),
            setup_res.spawn_error().unwrap_or(""),
            sig_note.as_str(),
        ]
        .into_iter()
        .find(|s| !s.is_empty())
        .map(|s| s.lines().next().unwrap_or(s).to_string())
        .unwrap_or_else(|| format!("pdd setup --update exited {setup_code}"));
        failed_skills.push(FailedSkillItem {
            folder: fallback_folder.to_string_lossy().into_owned(),
            reason: detail,
            recovery: recovery.to_string(),
        });
    }
    DelegatedSetupOutcome {
        used: true,
        lines: parsed.lines,
        updated_skills: parsed.updated_skills,
        skipped_skills: parsed.skipped_skills,
        failed_skills,
        updated_mcp: parsed.updated_mcp,
        stderr: delegated_err,
    }
}

#[allow(clippy::too_many_arguments)]
fn write_skill_sync_report(
    used_delegated_setup: bool,
    delegated_lines: &[String],
    delegated_err: &str,
    to_version: &str,
    updated_skills: &[String],
    skipped_skills: &[SkippedSkillItem],
    failed_skills: &[FailedSkillItem],
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) {
    if used_delegated_setup {
        for out_line in delegated_lines {
            let _ = writeln!(stdout, "{out_line}");
        }
        if !delegated_err.is_empty() {
            for err_line in delegated_err.lines().filter(|l| !l.is_empty()) {
                let _ = writeln!(stderr, "{err_line}");
            }
            return;
        }
    } else {
        if !updated_skills.is_empty() {
            let _ = writeln!(
                stdout,
                "Updated PDD skills to {to_version} in: {}.",
                updated_skills.join(", ")
            );
        }
        for item in skipped_skills {
            let label = if item.stale == "differs" {
                "customized"
            } else {
                "unmarked"
            };
            let detail = if item.details.is_empty() {
                String::new()
            } else {
                format!(" ({})", item.details)
            };
            let _ = writeln!(
                stdout,
                "Skipped {label} PDD skills in {}{detail} (preserved without overwriting). To update unmarked skills, run: {}",
                item.folder, item.recovery
            );
        }
    }
    for item in failed_skills {
        let _ = writeln!(
            stderr,
            "Failed to update PDD skills in {} ({}). To recover, run: {}",
            item.folder, item.reason, item.recovery
        );
    }
}

/// Read-only release check (`pdd update --check`) that works cleanly for both native Rust
/// binaries and global npm/Volta installs without ever modifying the installation or suggesting
/// `npm install -g` for a native binary.
pub fn check_cli_update<WOut: Write, WErr: Write>(
    opts: &CliUpdateOptions<'_>,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> CliUpdateResult {
    check_cli_update_with_owner_uid(opts, None, stdout, stderr)
}

pub fn check_cli_update_with_owner_uid<WOut: Write, WErr: Write>(
    opts: &CliUpdateOptions<'_>,
    owner_uid_override: Option<PathOwnerUidFn<'_>>,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> CliUpdateResult {
    let (install, _detected_bin) = resolve_update_install(opts, owner_uid_override);
    if let Some((tool, _)) = install.python_upgrade() {
        let _ = writeln!(stdout, "Would run: {}", tool.hint);
        return CliUpdateResult::default();
    }
    if !matches!(
        install.kind.as_str(),
        "native-binary" | "npm-global" | "volta"
    ) {
        return refuse_update(&install, opts, stderr);
    }
    let real_pkg_root = install
        .real_package_root
        .as_deref()
        .unwrap_or(opts.package_root);
    let is_native = install.kind == "native-binary";

    let current_version = if is_native {
        resolve_native_current_version(real_pkg_root)
    } else {
        match read_json_object_quiet(&real_pkg_root.join("package.json"))
            .and_then(|p| {
                p.get("version")
                    .and_then(|v| v.as_str())
                    .map(str::to_string)
            })
            .filter(|v| parse_release_version(v).is_some())
        {
            Some(v) => v,
            None => BUNDLED_VERSION.to_string(),
        }
    };

    let target = resolve_release_update_target_with_release(
        opts.env,
        opts.cwd,
        opts.fetch_override,
        opts.spawn_override,
    );
    let (target, release_obj) = match target {
        Ok(pair) => pair,
        Err(err) => {
            let detail = if err.is_empty() {
                "lookup failed"
            } else {
                &err
            };
            if is_native {
                let _ = writeln!(
                    stderr,
                    "pdd update --dry-run could not check releases ({detail}). Inspect releases at https://github.com/promptdriven/pdd/releases."
                );
            } else {
                let _ = writeln!(
                    stderr,
                    "pdd update --dry-run could not check releases ({detail})."
                );
            }
            return CliUpdateResult {
                exit_code: 1,
                cli_updated: false,
                from_version: Some(current_version.clone()),
                to_version: Some(current_version),
                updated_skills: Vec::new(),
                skipped_skills: Vec::new(),
                failed_skills: Vec::new(),
            };
        }
    };

    let latest_version = target
        .version
        .clone()
        .unwrap_or_else(|| current_version.clone());
    if is_newer_release(&latest_version, &current_version) {
        if is_native {
            let asset_note = find_native_release_asset(
                &release_obj,
                std::env::consts::OS,
                std::env::consts::ARCH,
            )
            .map(|a| format!(" Asset: {}.", a.url))
            .unwrap_or_default();
            let _ = writeln!(
                stdout,
                "Update available: pdd {current_version} -> {latest_version} ({}). Release: https://github.com/promptdriven/pdd/releases/tag/{}.{asset_note}",
                target.r#ref, target.r#ref
            );
        } else {
            let _ = writeln!(
                stdout,
                "Update available: pdd {current_version} -> {latest_version} ({}). Run `pdd update`.",
                target.r#ref
            );
        }
    } else {
        let _ = writeln!(stdout, "pdd {current_version} is already up to date.");
    }

    CliUpdateResult {
        exit_code: 0,
        cli_updated: false,
        from_version: Some(current_version),
        to_version: Some(latest_version),
        updated_skills: Vec::new(),
        skipped_skills: Vec::new(),
        failed_skills: Vec::new(),
    }
}

fn run_native_binary_update<WOut: Write, WErr: Write>(
    install: &InstallClassification,
    detected_bin: Option<&Path>,
    opts: &CliUpdateOptions<'_>,
    resolved_home: &Path,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> CliUpdateResult {
    let real_pkg_root = install
        .real_package_root
        .as_deref()
        .unwrap_or(opts.package_root);
    let native_bin = detected_bin
        .map(Path::to_path_buf)
        .or_else(|| detect_native_pdd_binary(real_pkg_root))
        .or_else(|| std::env::current_exe().ok());
    let bin_display = native_bin
        .as_deref()
        .unwrap_or(real_pkg_root)
        .display()
        .to_string();
    let current_version = resolve_native_current_version(real_pkg_root);

    let fail_native = |stderr: &mut WErr, msg: &str, to: Option<String>| {
        let _ = writeln!(stderr, "{msg}");
        CliUpdateResult {
            exit_code: 1,
            cli_updated: false,
            from_version: Some(current_version.clone()),
            to_version: to,
            updated_skills: Vec::new(),
            skipped_skills: Vec::new(),
            failed_skills: Vec::new(),
        }
    };

    let (target, release_obj) = match resolve_release_update_target_with_release(
        opts.env,
        opts.cwd,
        opts.fetch_override,
        opts.spawn_override,
    ) {
        Ok(pair) => pair,
        Err(err) => {
            let detail = if err.is_empty() {
                "lookup failed"
            } else {
                &err
            };
            let msg = format!(
                "pdd update could not check releases ({detail}). To update manually, download the latest native release from https://github.com/promptdriven/pdd/releases and run: pdd setup"
            );
            return fail_native(stderr, &msg, Some(current_version.clone()));
        }
    };

    let target_version = target
        .version
        .clone()
        .unwrap_or_else(|| current_version.clone());
    let needs_update = is_newer_release(&target_version, &current_version);
    let mut cli_updated = false;
    let mut to_version = current_version.clone();

    if needs_update {
        let os = std::env::consts::OS;
        let arch = std::env::consts::ARCH;
        let asset = find_native_release_asset(&release_obj, os, arch);
        if let (Some(ref found_asset), Some(ref bin_path)) = (&asset, &native_bin) {
            if found_asset.is_direct_binary
                && found_asset.sha256.is_some()
                && opts.fetch_override.is_none()
            {
                match download_and_replace_native_binary(
                    found_asset,
                    bin_path,
                    &current_version,
                    &target_version,
                ) {
                    Ok(()) => {
                        cli_updated = true;
                        to_version = target_version.clone();
                    }
                    Err(err) => {
                        let msg = format!(
                            "pdd update failed to install native release {} ({err}).\n  Release: https://github.com/promptdriven/pdd/releases/tag/{}\n  Fix: Download the native pdd binary for {os}/{arch} and replace {bin_display}, then run: pdd setup --update",
                            target.r#ref, target.r#ref
                        );
                        return fail_native(stderr, &msg, Some(target_version));
                    }
                }
            }
        }
        if !cli_updated {
            let asset_line = asset
                .as_ref()
                .map(|a| format!("\n  Asset: {}", a.url))
                .unwrap_or_default();
            let msg = format!(
                "A newer PDD release is available ({current_version} -> {target_version}, {}), but no verified direct native binary asset for {os}/{arch} was installed automatically.\n  Release: https://github.com/promptdriven/pdd/releases/tag/{}{asset_line}\n  Fix: Download the native pdd binary for {os}/{arch} (or build from source) and replace {bin_display}, then run: pdd setup --update",
                target.r#ref, target.r#ref
            );
            return fail_native(stderr, &msg, Some(target_version));
        }
    }

    let state_root = opts
        .state_home
        .map(|s| s.join("pdd"))
        .unwrap_or_else(|| resolve_pdd_state_base(opts.env));
    clear_release_check_cache(opts, &state_root);

    let mut used_delegated_setup = false;
    let mut updated_skills = Vec::new();
    let mut skipped_skills = Vec::new();
    let mut failed_skills = Vec::new();
    let mut delegated_lines = Vec::new();
    let mut delegated_err = String::new();

    if cli_updated {
        if !opts.skip_delegated_setup {
            if let Some(ref bin_path) = native_bin {
                let spawn_fn: ProbeSpawnFn<'_> = opts.spawn_override.unwrap_or(&default_spawn);
                let mut child_env = opts.env.clone();
                if !resolved_home.as_os_str().is_empty() {
                    child_env.insert(
                        "HOME".to_string(),
                        resolved_home.to_string_lossy().into_owned(),
                    );
                }
                if opts.state_home.is_some()
                    && !child_env.contains_key("PDD_STATE_DIR")
                    && !state_root.as_os_str().is_empty()
                {
                    child_env.insert(
                        "PDD_STATE_DIR".to_string(),
                        state_root.to_string_lossy().into_owned(),
                    );
                }
                child_env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
                let fallback_folder = if !resolved_home.as_os_str().is_empty() {
                    resolved_home
                } else {
                    real_pkg_root
                };
                let delegated = run_delegated_setup_update(
                    spawn_fn,
                    bin_path,
                    &child_env,
                    opts.cwd,
                    fallback_folder,
                    "pdd setup --update",
                );
                if delegated.used {
                    used_delegated_setup = true;
                    delegated_lines = delegated.lines;
                    updated_skills = delegated.updated_skills;
                    skipped_skills = delegated.skipped_skills;
                    failed_skills = delegated.failed_skills;
                    delegated_err = delegated.stderr;
                }
            }
        }
    } else {
        let skill_pkg_root = real_pkg_root
            .join("skills/pdd/SKILL.md")
            .is_file()
            .then_some(real_pkg_root);
        sync_user_skills_in_process(
            skill_pkg_root,
            opts,
            resolved_home,
            &state_root,
            &mut updated_skills,
            &mut skipped_skills,
            &mut failed_skills,
        );
    }

    if cli_updated {
        let _ = writeln!(
            stdout,
            "Updated pdd {current_version} -> {to_version} ({}).",
            target.r#ref
        );
    } else if updated_skills.is_empty() && skipped_skills.is_empty() && failed_skills.is_empty() {
        let _ = writeln!(
            stdout,
            "pdd {to_version} is already up to date. PDD skills are current."
        );
    } else {
        let _ = writeln!(stdout, "pdd {to_version} is already up to date.");
    }

    write_skill_sync_report(
        used_delegated_setup,
        &delegated_lines,
        &delegated_err,
        &to_version,
        &updated_skills,
        &skipped_skills,
        &failed_skills,
        stdout,
        stderr,
    );

    if !opts.skip_host_warnings {
        let has_pkg_json = real_pkg_root.join("package.json").is_file();
        let diag_opts = DiagnoseHostOptions {
            package_root: has_pkg_json.then_some(real_pkg_root),
            current_bin: native_bin.as_deref(),
            cwd: opts.cwd,
            env: opts.env,
            home: (!resolved_home.as_os_str().is_empty()).then_some(resolved_home),
            check_login_shells: true,
            probe_timeout_ms: None,
            max_version_dirs: None,
            max_probes: None,
            system_roots: None,
            login_shells: None,
            uid_override: opts.uid_override,
            spawn_override: None,
        };
        for warning in format_host_install_warnings(&diag_opts) {
            let _ = writeln!(stderr, "{warning}");
        }
    }

    CliUpdateResult {
        exit_code: if failed_skills.is_empty() { 0 } else { 1 },
        cli_updated,
        from_version: Some(current_version),
        to_version: Some(to_version),
        updated_skills,
        skipped_skills,
        failed_skills,
    }
}

fn suggested_user_npm_prefix(
    detected_prefix: Option<&Path>,
    home: Option<&Path>,
) -> (&'static str, &'static str) {
    let default_target = ("~/.npm-global", "$HOME/.npm-global/bin");
    let (Some(prefix), Some(home)) = (detected_prefix, home) else {
        return default_target;
    };
    if home.as_os_str().is_empty() {
        return default_target;
    }
    let default_dir = home.join(".npm-global");
    if prefix == default_dir || canonical_dir(prefix) == canonical_dir(&default_dir) {
        ("~/.local/npm-global", "$HOME/.local/npm-global/bin")
    } else {
        default_target
    }
}

fn refuse_update(
    install: &InstallClassification,
    opts: &CliUpdateOptions<'_>,
    stderr: &mut impl Write,
) -> CliUpdateResult {
    let hint = install
        .hint
        .as_deref()
        .unwrap_or("npm install -g @promptdriven/pdd && pdd setup");
    let root = install
        .real_package_root
        .as_deref()
        .unwrap_or(opts.package_root);
    let effective_home = opts
        .home
        .map(Path::to_path_buf)
        .or_else(|| {
            lookup_env_ci(opts.env, "HOME")
                .or_else(|| lookup_env_ci(opts.env, "USERPROFILE"))
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
        })
        .or_else(dirs::home_dir);
    let pkg_shown = crate::install::path_diag::shorten_home_path(
        &root.to_string_lossy(),
        opts.home.map(|h| h.to_string_lossy()).as_deref(),
    );
    let fix_block = if install.kind == "unowned-prefix" {
        let (target_prefix, target_path_expr) =
            suggested_user_npm_prefix(install.prefix.as_deref(), effective_home.as_deref());
        if hint.starts_with("sudo ") {
            let installed_pkg = install.package_name.as_deref().unwrap_or_else(|| {
                if install.is_legacy_unscoped {
                    "pdd"
                } else if root.ends_with("@promptdriven/pdd") {
                    "@promptdriven/pdd"
                } else if root.file_name().and_then(|n| n.to_str()) == Some("pdd") {
                    "pdd"
                } else {
                    "@promptdriven/pdd"
                }
            });
            let uninstall_cmd = match install.prefix.as_deref() {
                Some(prefix) if !prefix.as_os_str().is_empty() => format!(
                    "sudo npm uninstall -g --prefix {} {installed_pkg}",
                    quote_shell_arg(&prefix.to_string_lossy())
                ),
                _ => format!("sudo npm uninstall -g {installed_pkg}"),
            };
            [
                format!("Run `{hint}` (elevates only npm, not `pdd setup`)."),
                format!("       Or switch to a user-owned npm prefix (`{target_prefix}`) so future upgrades need no sudo:"),
                format!("         npm config set prefix {target_prefix}"),
                format!("         export PATH=\"{target_path_expr}:$PATH\"  # add {target_prefix}/bin to PATH in your shell profile"),
                "         npm install -g @promptdriven/pdd && pdd setup".to_string(),
                format!("         {uninstall_cmd}"),
            ]
            .join("\n")
        } else {
            format!(
                "Run `{hint}` using a user-owned npm prefix (`npm config set prefix {target_prefix}`, then add `{target_prefix}/bin` to `PATH`), or upgrade as the directory owner."
            )
        }
    } else {
        format!("Run `{hint}`.")
    };
    let _ = writeln!(
        stderr,
        "pdd update skips {} ({pkg_shown}).\n  Invariant: pdd update requires a supported, user-owned installation.\n  Fix: {fix_block}\n  Rerun: pdd --version",
        skip_label(&install.kind),
    );
    CliUpdateResult {
        exit_code: 1,
        ..CliUpdateResult::default()
    }
}

fn run_python_update(
    tool: &PythonUpgrade,
    venv: &Path,
    package_root: &Path,
    opts: &CliUpdateOptions<'_>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> CliUpdateResult {
    let mut result = CliUpdateResult {
        exit_code: 1,
        ..CliUpdateResult::default()
    };
    let Some(store) = tool.store(venv) else {
        let _ = writeln!(
            stderr,
            "pdd update could not resolve the tool store. Run `{}`.",
            tool.hint
        );
        return result;
    };
    let spawn = opts.spawn_override.unwrap_or(&default_spawn);
    let mut env = opts.env.clone();
    env.insert(
        tool.store_var.to_string(),
        store.to_string_lossy().into_owned(),
    );
    let args: Vec<String> = tool.args.iter().map(|arg| (*arg).to_string()).collect();
    let upgrade = spawn(tool.program, &args, opts.cwd, &env, 300_000);
    let _ = write!(stdout, "{}", upgrade.stdout());
    let _ = write!(stderr, "{}", upgrade.stderr());
    if !upgrade.ok() {
        let reason = if upgrade.spawn_error_code() == Some("ENOENT") {
            format!("{} is unavailable on PATH", tool.program)
        } else {
            command_failure(&upgrade)
        };
        let _ = writeln!(
            stderr,
            "pdd update could not run `{}` ({reason}). Run `{}` manually.",
            tool.hint, tool.hint
        );
        return result;
    }

    let state_root = opts
        .state_home
        .map(|s| s.join("pdd"))
        .unwrap_or_else(|| resolve_pdd_state_base(opts.env));
    clear_release_check_cache(opts, &state_root);
    if opts.skip_delegated_setup {
        result.exit_code = 0;
        return result;
    }

    let (entry_rel, native_rel) = if cfg!(windows) {
        ("Scripts/pdd.exe", "_bin/pdd.exe")
    } else {
        ("bin/pdd", "_bin/pdd")
    };
    let entry = venv.join(entry_rel);
    let entry = if entry.is_file() {
        entry
    } else {
        package_root.join(native_rel)
    };
    env.insert("PDD_LAUNCHER".to_string(), "pypi-native".to_string());
    env.insert(
        "PDD_PACKAGE_ROOT".to_string(),
        package_root.to_string_lossy().into_owned(),
    );
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    if let Some(home) = opts.home {
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    }
    if opts.state_home.is_some() {
        env.entry("PDD_STATE_DIR".to_string())
            .or_insert_with(|| state_root.to_string_lossy().into_owned());
    }
    let args = ["setup".to_string(), "--update".to_string()];
    let setup = spawn(&entry.to_string_lossy(), &args, opts.cwd, &env, 60_000);
    let parsed = parse_setup_update_output(setup.stdout());
    result.updated_skills = parsed.updated_skills;
    result.skipped_skills = parsed.skipped_skills;
    let _ = write!(stdout, "{}", setup.stdout());
    let _ = write!(stderr, "{}", setup.stderr());
    if !setup.ok() {
        let reason = command_failure(&setup);
        let recovery = "pdd setup --update";
        let _ = writeln!(stderr, "pdd update finished the package upgrade but setup failed ({reason}). Run `{recovery}`.");
        result.failed_skills.push(FailedSkillItem {
            folder: package_root.to_string_lossy().into_owned(),
            reason,
            recovery: recovery.to_string(),
        });
        return result;
    }

    result.exit_code = 0;
    result
}

fn command_failure(result: &ExecResult) -> String {
    if result.timed_out() {
        "timed out".to_string()
    } else if let Some(error) = result.spawn_error() {
        error.to_string()
    } else if let Some(signal) = result.signal() {
        format!("killed by {signal}")
    } else {
        format!("exit status {}", result.exit_code().unwrap_or(1))
    }
}

pub fn run_cli_update<WOut: Write, WErr: Write>(
    opts: &CliUpdateOptions<'_>,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> CliUpdateResult {
    run_cli_update_with_owner_uid(opts, None, stdout, stderr)
}

pub fn run_cli_update_with_owner_uid<WOut: Write, WErr: Write>(
    opts: &CliUpdateOptions<'_>,
    owner_uid_override: Option<PathOwnerUidFn<'_>>,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> CliUpdateResult {
    static EEXIST_RE: OnceLock<Regex> = OnceLock::new();
    let eexist_re = EEXIST_RE.get_or_init(|| Regex::new(r"\bEEXIST\b").expect("valid regex"));

    let resolved_home = opts
        .home
        .map(Path::to_path_buf)
        .or_else(|| {
            lookup_env_ci(opts.env, "HOME")
                .or_else(|| lookup_env_ci(opts.env, "USERPROFILE"))
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
        })
        .or_else(dirs::home_dir)
        .unwrap_or_default();

    let (install, detected_bin) = resolve_update_install(opts, owner_uid_override);
    let _claim = if matches!(
        install.kind.as_str(),
        "npm-global" | "volta" | "native-binary"
    ) || install.python_upgrade().is_some()
    {
        let Some(claim) = super::activation::claim(
            &install,
            detected_bin.as_deref(),
            opts.uid_override,
            owner_uid_override,
        ) else {
            let _ = writeln!(stderr, "pdd update could not lock this installation. Check ownership and permissions or retry after another update finishes.");
            return CliUpdateResult {
                exit_code: 1,
                ..Default::default()
            };
        };
        Some(claim)
    } else {
        None
    };
    if let Some((tool, venv)) = install.python_upgrade() {
        let root = install
            .real_package_root
            .as_deref()
            .unwrap_or(opts.package_root);
        return run_python_update(tool, venv, root, opts, stdout, stderr);
    }
    if install.kind == "native-binary" {
        return run_native_binary_update(
            &install,
            detected_bin.as_deref(),
            opts,
            &resolved_home,
            stdout,
            stderr,
        );
    }
    let fail = |stderr: &mut WErr, msg: &str, from: Option<String>, to: Option<String>| {
        let _ = writeln!(stderr, "{msg}");
        CliUpdateResult {
            exit_code: 1,
            cli_updated: false,
            from_version: from,
            to_version: to,
            updated_skills: Vec::new(),
            skipped_skills: Vec::new(),
            failed_skills: Vec::new(),
        }
    };

    if install.kind != "npm-global" && install.kind != "volta" {
        return refuse_update(&install, opts, stderr);
    }

    let real_pkg_root = install
        .real_package_root
        .as_deref()
        .unwrap_or(opts.package_root);
    let current_version =
        read_json_object_quiet(&real_pkg_root.join("package.json")).and_then(|p| {
            p.get("version")
                .and_then(|v| v.as_str())
                .map(str::to_string)
        });
    let Some(current_version) = current_version.filter(|v| parse_release_version(v).is_some())
    else {
        return fail(
            stderr,
            "pdd update could not read the installed pdd version. To reinstall, run: npm install -g @promptdriven/pdd && pdd setup",
            None,
            None,
        );
    };

    let target = match resolve_release_update_target(
        opts.env,
        opts.cwd,
        opts.fetch_override,
        opts.spawn_override,
    ) {
        Ok(t) => t,
        Err(err) => {
            let msg = format!(
                "pdd update could not check releases ({}). To update manually, run: npm install -g @promptdriven/pdd && pdd setup",
                if err.is_empty() { "lookup failed" } else { &err }
            );
            return fail(
                stderr,
                &msg,
                Some(current_version.clone()),
                Some(current_version),
            );
        }
    };

    let spawn_fn: ProbeSpawnFn<'_> = opts.spawn_override.unwrap_or(&default_spawn);
    let is_volta = install.kind == "volta";
    let legacy_volta_unscoped = is_volta
        && (install.is_legacy_unscoped || has_legacy_unscoped_pdd(&install, opts.uid_override));
    let missing_native = npm_native_installed(real_pkg_root) == Some(false);
    let mut publishing = false;
    let registry_version = if let Some(release) = target.version.as_deref().filter(|release| {
        legacy_volta_unscoped || missing_native || is_newer_release(release, &current_version)
    }) {
        let version = match read_npm_release_version(spawn_fn, &install, opts.cwd, opts.env) {
            Ok(version) => version,
            // An uninstall followed by a failed install would leave no pdd, so a legacy migration still stops here.
            Err(error) if legacy_volta_unscoped => return fail(
                stderr,
                &format!("pdd update could not check the npm registry ({error}). Try again in a few minutes."),
                Some(current_version.clone()),
                Some(current_version),
            ),
            // Otherwise continue with the newer of the release and installed versions and let npm report any real error.
            Err(error) => {
                let version = if is_newer_release(&current_version, release) {
                    current_version.clone()
                } else {
                    release.to_string()
                };
                let _ = writeln!(stderr, "pdd update could not read the npm registry version ({error}). Continuing with pdd {version}.");
                Some(version)
            }
        };
        publishing = version
            .as_deref()
            .is_none_or(|version| is_newer_release(release, version));
        if publishing {
            let _ = writeln!(
                stderr,
                "pdd {release} is still publishing to npm. Try again in a few minutes."
            );
        } else if missing_native
            && version
                .as_deref()
                .is_some_and(|v| is_newer_release(&current_version, v))
        {
            let _ = writeln!(stderr, "npm does not yet serve pdd {current_version} to restore its native engine. Try again in a few minutes.");
            publishing = true;
        }
        version
    } else {
        None
    };
    let repair_current = missing_native
        && !legacy_volta_unscoped
        && registry_version.as_deref() == Some(&current_version);
    let mut cli_updated = false;
    let spec = registry_version
        .as_deref()
        .filter(|version| {
            repair_current
                || is_newer_release(version, &current_version)
                || (legacy_volta_unscoped && !is_newer_release(&current_version, version))
        })
        .map(|version| format!("@promptdriven/pdd@{version}"));

    if let Some(spec) = spec.as_deref() {
        if legacy_volta_unscoped {
            let uninstall = run_npm_action(
                spawn_fn,
                &install,
                "uninstall",
                "pdd",
                opts.cwd,
                opts.env,
                60000,
            );
            if !uninstall.ok {
                let msg = format!(
                    "pdd update failed to remove the unscoped pdd package under Volta ({}). To migrate manually, run: {} && {} && pdd setup",
                    uninstall.detail,
                    format_npm_uninstall_command(&install),
                    format_npm_install_command(&install, spec)
                );
                return fail(
                    stderr,
                    &msg,
                    Some(current_version.clone()),
                    Some(current_version),
                );
            }
        }
        let attempt = run_npm_action(
            spawn_fn,
            &install,
            if repair_current { "repair" } else { "install" },
            spec,
            opts.cwd,
            opts.env,
            120000,
        );
        if !attempt.ok {
            let retry_install = format_npm_install_command(&install, spec);
            if eexist_re.is_match(&attempt.raw) {
                let prefix_bin = install
                    .prefix
                    .as_deref()
                    .unwrap_or_else(|| Path::new(""))
                    .join("bin/pdd");
                let msg = format!(
                    "pdd update hit an existing bin/pdd collision at {} ({}).\n  Invariant: global npm refuses to overwrite an unscoped \"pdd\" or foreign bin/pdd binary.\n  Fix: Run `npm uninstall -g pdd` to remove the conflicting package.\n  Rerun: {retry_install} && pdd setup",
                    prefix_bin.display(),
                    attempt.detail
                );
                return fail(
                    stderr,
                    &msg,
                    Some(current_version.clone()),
                    Some(current_version),
                );
            }
            let msg = format!(
                "pdd update failed to install {spec} ({}). To retry, run: {retry_install} && pdd setup",
                attempt.detail
            );
            return fail(
                stderr,
                &msg,
                Some(current_version.clone()),
                Some(current_version),
            );
        }
        cli_updated = true;
    }

    let base_dir = install.volta_home.as_deref().or(install.prefix.as_deref());
    let target_pkg_root = if cli_updated {
        resolve_installed_root(Some(&install.kind), base_dir, Some(real_pkg_root))
    } else {
        None
    }
    .unwrap_or_else(|| real_pkg_root.to_path_buf());
    let to_version = read_json_object_quiet(&target_pkg_root.join("package.json"))
        .and_then(|p| {
            p.get("version")
                .and_then(|v| v.as_str())
                .map(str::to_string)
        })
        .unwrap_or_else(|| {
            if cli_updated {
                registry_version
                    .clone()
                    .unwrap_or_else(|| current_version.clone())
            } else {
                current_version.clone()
            }
        });

    // npm can still skip the platform package (for example a failed optional download).
    // Without it the new pdd cannot start, so stop with the exact command that repairs it.
    if cli_updated && npm_native_installed(&target_pkg_root) == Some(false) {
        let fix = format!(
            "{} --include=optional",
            format_npm_install_command(&install, &format!("@promptdriven/pdd@{to_version}"))
        );
        let reason = format!("npm installed pdd {to_version}, but its matching native package is missing or unusable. Run: {fix}");
        return CliUpdateResult {
            cli_updated,
            ..fail(stderr, &reason, Some(current_version), Some(to_version))
        };
    }

    let state_root = opts
        .state_home
        .map(|s| s.join("pdd"))
        .unwrap_or_else(|| resolve_pdd_state_base(opts.env));
    clear_release_check_cache(opts, &state_root);

    let bin_entry = if opts.skip_delegated_setup {
        None
    } else {
        resolve_installed_bin_entry(&target_pkg_root)
    };
    let mut used_delegated_setup = false;
    let mut updated_skills = Vec::new();
    let mut skipped_skills = Vec::new();
    let mut failed_skills = Vec::new();
    let mut updated_mcp = Vec::new();
    let mut delegated_lines = Vec::new();
    let mut delegated_err = String::new();

    if let Some(ref entry) = bin_entry {
        // Pure-native rule: never delegate `setup --update` to `node` or `.mjs`/`.js` scripts;
        // when the npm package entry is a JS launcher, delegate directly to its installed native
        // platform binary so the newly installed version performs post-update skill migration.
        let is_js_script = entry
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("mjs") || e.eq_ignore_ascii_case("js"));
        let native_delegate = if is_js_script {
            resolve_npm_native_pdd_binary(&target_pkg_root)
        } else {
            Some(entry.clone())
        };
        if let Some(delegate_bin) = native_delegate {
            let mut child_env = if is_volta {
                scrub_volta_env(opts.env, install.volta_home.as_deref())
            } else {
                opts.env.clone()
            };
            if is_js_script {
                child_env.insert(
                    "PDD_PACKAGE_ROOT".to_string(),
                    target_pkg_root.to_string_lossy().into_owned(),
                );
            }
            if !resolved_home.as_os_str().is_empty() {
                child_env.insert(
                    "HOME".to_string(),
                    resolved_home.to_string_lossy().into_owned(),
                );
            }
            if opts.state_home.is_some()
                && !child_env.contains_key("PDD_STATE_DIR")
                && !state_root.as_os_str().is_empty()
            {
                child_env.insert(
                    "PDD_STATE_DIR".to_string(),
                    state_root.to_string_lossy().into_owned(),
                );
            }
            child_env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());

            let fallback_folder = if !resolved_home.as_os_str().is_empty() {
                resolved_home.as_path()
            } else {
                target_pkg_root.as_path()
            };
            let delegated = run_delegated_setup_update(
                spawn_fn,
                &delegate_bin,
                &child_env,
                opts.cwd,
                fallback_folder,
                "pdd setup",
            );
            if delegated.used {
                used_delegated_setup = true;
                delegated_lines = delegated.lines;
                updated_skills = delegated.updated_skills;
                skipped_skills = delegated.skipped_skills;
                failed_skills = delegated.failed_skills;
                updated_mcp = delegated.updated_mcp;
                delegated_err = delegated.stderr;
            }
        }
    }

    if !used_delegated_setup {
        sync_user_skills_in_process(
            Some(&target_pkg_root),
            opts,
            &resolved_home,
            &state_root,
            &mut updated_skills,
            &mut skipped_skills,
            &mut failed_skills,
        );
    }

    if repair_current {
        let _ = writeln!(
            stdout,
            "Reinstalled pdd {to_version} from npm to restore the native engine."
        );
    } else if cli_updated {
        let label = if registry_version == target.version {
            &target.r#ref
        } else {
            "npm"
        };
        let _ = writeln!(
            stdout,
            "Updated pdd {current_version} -> {to_version} ({label})."
        );
    } else if publishing {
        let _ = writeln!(stdout, "Kept pdd {to_version}.");
    } else if updated_skills.is_empty()
        && updated_mcp.is_empty()
        && skipped_skills.is_empty()
        && failed_skills.is_empty()
        && delegated_lines.is_empty()
    {
        let _ = writeln!(
            stdout,
            "pdd {to_version} is already up to date. PDD skills are current."
        );
    } else {
        let _ = writeln!(stdout, "pdd {to_version} is already up to date.");
    }

    write_skill_sync_report(
        used_delegated_setup,
        &delegated_lines,
        &delegated_err,
        &to_version,
        &updated_skills,
        &skipped_skills,
        &failed_skills,
        stdout,
        stderr,
    );

    if !opts.skip_host_warnings {
        let diag_opts = DiagnoseHostOptions {
            package_root: Some(&target_pkg_root),
            current_bin: None,
            cwd: opts.cwd,
            env: opts.env,
            home: (!resolved_home.as_os_str().is_empty()).then_some(resolved_home.as_path()),
            check_login_shells: true,
            probe_timeout_ms: None,
            max_version_dirs: None,
            max_probes: None,
            system_roots: None,
            login_shells: None,
            uid_override: opts.uid_override,
            spawn_override: None,
        };
        for warning in format_host_install_warnings(&diag_opts) {
            let _ = writeln!(stderr, "{warning}");
        }
    }

    CliUpdateResult {
        exit_code: if failed_skills.is_empty() { 0 } else { 1 },
        cli_updated,
        from_version: Some(current_version),
        to_version: Some(to_version),
        updated_skills,
        skipped_skills,
        failed_skills,
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn npm_native_requires_a_matching_platform_package() {
        let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
            ("linux", "x86_64") => "linux-x64",
            ("linux", "aarch64") => "linux-arm64",
            ("macos", "x86_64") => "darwin-x64",
            ("macos", "aarch64") => "darwin-arm64",
            _ => return,
        };
        let temp = tempfile::tempdir().unwrap();
        let package = temp.path().join("pdd");
        let write_executable = |path: &Path| {
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, b"#!/bin/sh\nexit 0\n").unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
        };
        write_executable(&package.join("bin/native").join(platform).join("pdd"));
        fs::write(package.join("package.json"), r#"{"version":"0.1.64"}"#).unwrap();
        assert_eq!(npm_native_installed(&package), Some(false));

        let native_name = format!("pdd-{platform}");
        for native in [
            temp.path().join(&native_name),
            package.join("node_modules/@promptdriven").join(native_name),
        ] {
            write_executable(&native.join("bin/pdd"));
            let manifest = native.join("package.json");
            for invalid in [r#"{}"#, r#"{"version":"0.1.63"}"#] {
                fs::write(&manifest, invalid).unwrap();
                assert_eq!(npm_native_installed(&package), Some(false));
            }
            fs::write(&manifest, r#"{"version":"0.1.64"}"#).unwrap();
            assert_eq!(npm_native_installed(&package), Some(true));
            fs::remove_dir_all(native).unwrap();
        }
    }

    #[test]
    fn delegated_setup_update_spawns_new_native_binary_and_parses_output() {
        let temp = tempfile::tempdir().unwrap();
        let fake_new_bin = temp.path().join("bin/pdd");
        fs::create_dir_all(fake_new_bin.parent().unwrap()).unwrap();
        fs::write(
            &fake_new_bin,
            "#!/bin/sh\nif [ \"$1\" = \"setup\" ] && [ \"$2\" = \"--update\" ]; then\n  echo \"Updated 2 PDD skills in ~/.agents/skills: pdd, autopilot\"\n  echo \"Updated PDD MCP tools for Codex in ~/.codex/config.toml.\"\n  exit 0\nfi\nexit 9\n",
        )
        .unwrap();
        fs::set_permissions(&fake_new_bin, fs::Permissions::from_mode(0o755)).unwrap();

        let mut child_env = BTreeMap::new();
        child_env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
        let outcome = run_delegated_setup_update(
            &default_spawn,
            &fake_new_bin,
            &child_env,
            temp.path(),
            temp.path(),
            "pdd setup --update",
        );
        assert!(outcome.used);
        assert!(outcome.failed_skills.is_empty());
        assert_eq!(outcome.updated_skills, vec!["~/.agents/skills"]);
        assert_eq!(outcome.updated_mcp.len(), 1);
    }
}

// Prompt: prompts/cli/path-diagnostic.prompt.md

mod discovery;
mod python_meta;

pub(crate) use discovery::{
    clean_diag_text, is_executable_file, resolve_safe_home, safe_quote_shell_path,
};
pub use discovery::{resolve_canonical_pdd_target, shorten_home_path, ResolvedPddTarget};

use super::kind::norm_path;
use crate::skills::BUNDLED_VERSION;
use discovery::{
    clamp_timeout, classify_binary_install, collect_candidate_paths, find_unscoped_npm_pdd,
    maybe_map_manager_shim_to_current, path_list, pdd_bin_names, remediation_for_install,
    safe_realpath, ClassifiedBinary,
};
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::subprocess::{run_direct_command, ExecResult};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

const DEFAULT_MAX_VERSION_DIRS: usize = 32;
const DEFAULT_MAX_PROBES: usize = 12;
const LOGIN_PROBE_CMD: &str = r#"p=$(command -v pdd 2>/dev/null) && case "$p" in /*|./*|../*) printf "\n__PDD_WHICH__=%s\n" "$p" ;; esac"#;
const LOGIN_WHICH_PREFIX: &str = "__PDD_WHICH__=";

pub type ProbeSpawnFn<'a> =
    &'a dyn Fn(&str, &[String], &Path, &BTreeMap<String, String>, u64) -> ExecResult;

fn default_spawn(
    program: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> ExecResult {
    run_direct_command(program, args, cwd, env, timeout_ms)
}

fn probe_binary_version(
    bin_path: &Path,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    spawn_impl: ProbeSpawnFn<'_>,
    timeout_ms: u64,
) -> (Option<String>, bool) {
    let mut probe_env = env.clone();
    probe_env.insert("PDD_PATH_PROBE".to_string(), "1".to_string());
    probe_env.insert("PDD_PATH_DIAG_DONE".to_string(), "1".to_string());
    probe_env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    let args = vec!["--version".to_string()];
    let reply = spawn_impl(
        &bin_path.to_string_lossy(),
        &args,
        cwd,
        &probe_env,
        timeout_ms,
    );
    if reply.timed_out() || matches!(reply.signal(), Some("SIGTERM" | "SIGKILL")) {
        return (None, true);
    }
    if reply.exit_code() == Some(0) && reply.spawn_error().is_none() {
        let raw = if !reply.stdout().trim().is_empty() {
            reply.stdout().trim()
        } else {
            reply.stderr().trim()
        };
        let first = clean_diag_text(raw.lines().next().unwrap_or(""));
        if !first.is_empty() {
            return (Some(first), false);
        }
    }
    (None, false)
}

fn parse_login_probe_stdout(stdout: &str) -> Option<String> {
    for line in stdout.lines().rev() {
        let trimmed = line.trim();
        let Some(value) = trimmed.strip_prefix(LOGIN_WHICH_PREFIX) else {
            continue;
        };
        let value = value.trim();
        if value.is_empty()
            || value.chars().any(|c| {
                let code = c as u32;
                code < 0x20 || code == 0x7f
            })
        {
            continue;
        }
        if value.starts_with('/') || value.starts_with("./") || value.starts_with("../") {
            return Some(value.to_string());
        }
    }
    None
}

#[derive(Debug, Clone, Serialize)]
pub struct CurrentInstallInfo {
    pub path: String,
    #[serde(rename = "realPath")]
    pub real_path: String,
    #[serde(rename = "packageRoot")]
    pub package_root: String,
    pub version: Option<String>,
    pub kind: String,
    pub prefix: Option<String>,
    #[serde(rename = "packageName")]
    pub package_name: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HostInstallRecord {
    pub path: String,
    pub aliases: Vec<String>,
    #[serde(rename = "realPath")]
    pub real_path: String,
    pub version: Option<String>,
    #[serde(rename = "versionTimedOut")]
    pub version_timed_out: bool,
    pub kind: String,
    pub prefix: Option<String>,
    #[serde(rename = "packageName")]
    pub package_name: Option<String>,
    pub source: String,
    #[serde(rename = "onPath")]
    pub on_path: bool,
    #[serde(rename = "pathIndex")]
    pub path_index: Option<usize>,
    #[serde(rename = "isCurrent")]
    pub is_current: bool,
    #[serde(rename = "shadowsCurrent")]
    pub shadows_current: bool,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct PathSelectedInfo {
    pub path: String,
    #[serde(rename = "realPath")]
    pub real_path: String,
    pub version: Option<String>,
    #[serde(rename = "isCurrent")]
    pub is_current: bool,
    pub kind: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct LoginShellProbe {
    pub shell: String,
    pub name: String,
    pub status: String,
    #[serde(rename = "resolvedPath")]
    pub resolved_path: Option<String>,
    #[serde(rename = "realPath")]
    pub real_path: Option<String>,
    pub version: Option<String>,
    pub kind: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct UnscopedNpmInfo {
    pub foreign: Option<String>,
    pub legacy: Option<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct HostInstallDiagnosis {
    pub current: CurrentInstallInfo,
    pub installs: Vec<HostInstallRecord>,
    #[serde(rename = "pathSelected")]
    pub path_selected: Option<PathSelectedInfo>,
    #[serde(rename = "shadowedOnPath")]
    pub shadowed_on_path: bool,
    pub duplicates: Vec<HostInstallRecord>,
    #[serde(rename = "unscopedNpm")]
    pub unscoped_npm: UnscopedNpmInfo,
    #[serde(rename = "loginShells")]
    pub login_shells: Vec<LoginShellProbe>,
    #[serde(rename = "shellSplits")]
    pub shell_splits: Vec<LoginShellProbe>,
    #[serde(rename = "hasConflict")]
    pub has_conflict: bool,
}

pub struct DiagnoseHostOptions<'a> {
    pub package_root: Option<&'a Path>,
    pub current_bin: Option<&'a Path>,
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub home: Option<&'a Path>,
    pub check_login_shells: bool,
    pub probe_timeout_ms: Option<u64>,
    pub max_version_dirs: Option<usize>,
    pub max_probes: Option<usize>,
    pub system_roots: Option<&'a [PathBuf]>,
    pub login_shells: Option<&'a [String]>,
    pub uid_override: Option<Option<u32>>,
    pub spawn_override: Option<ProbeSpawnFn<'a>>,
}

struct InternalRecord {
    pub_rec: HostInstallRecord,
    volta_home: Option<String>,
}

/// When `pdd` was launched via the npm native launcher (`PDD_LAUNCHER=npm-native`)
/// from a platform package (`.../node_modules/@promptdriven/pdd-<os>-<cpu>/bin/pdd`),
/// returns `<package_root>/bin/pdd.mjs` so `pdd setup` and `pdd doctor` agree on
/// the user-facing npm entrypoint rather than the internal platform binary.
/// A `pdd` started some other way can inherit `PDD_LAUNCHER` from an npm-launched
/// parent, so this also requires that `current_bin` sits inside a platform package.
pub(crate) fn resolve_npm_launcher_entry(
    current_bin: Option<&Path>,
    package_root: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    if env.get("PDD_LAUNCHER").map(String::as_str) != Some("npm-native") {
        return None;
    }
    let in_platform_package = current_bin.is_some_and(|bin| {
        let real = safe_realpath(bin).unwrap_or_else(|| bin.to_path_buf());
        norm_path(&real.to_string_lossy()).contains("/node_modules/@promptdriven/pdd-")
    });
    if !in_platform_package {
        return None;
    }
    package_root
        .map(|r| r.join("bin").join("pdd.mjs"))
        .filter(|entry| entry.is_file())
}

pub fn diagnose_host_installs(opts: &DiagnoseHostOptions<'_>) -> HostInstallDiagnosis {
    let home = resolve_safe_home(opts.home, opts.env);
    let timeout = clamp_timeout(opts.probe_timeout_ms);
    let max_version_dirs = opts
        .max_version_dirs
        .filter(|&n| n > 0)
        .unwrap_or(DEFAULT_MAX_VERSION_DIRS);
    let max_probes = opts.max_probes.unwrap_or(DEFAULT_MAX_PROBES);
    let recursion_guarded = opts.env.get("PDD_PATH_DIAG_DONE").map(String::as_str) == Some("1")
        || opts.env.get("PDD_PATH_PROBE").map(String::as_str) == Some("1");
    let has_injected_spawn = opts.spawn_override.is_some();
    let spawn_fn: ProbeSpawnFn<'_> = opts.spawn_override.unwrap_or(&default_spawn);

    let default_exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("pdd"));
    let npm_entry = resolve_npm_launcher_entry(opts.current_bin, opts.package_root, opts.env);
    let current_bin = npm_entry
        .or_else(|| opts.current_bin.map(Path::to_path_buf))
        .or_else(|| opts.package_root.map(|r| r.join("bin").join("pdd.mjs")))
        .unwrap_or_else(|| default_exe.clone());
    let package_root = opts
        .package_root
        .map(Path::to_path_buf)
        .or_else(|| current_bin.parent().map(Path::to_path_buf))
        .unwrap_or_else(|| opts.cwd.to_path_buf());

    let mut current_resolved = resolve_canonical_pdd_target(
        &current_bin,
        opts.env,
        (!home.is_empty()).then(|| Path::new(home.as_str())),
    );
    let current_real = current_resolved.real_path.clone();
    let current_pkg_root = safe_realpath(&package_root).unwrap_or_else(|| package_root.clone());
    let current_pkg = read_json_object_quiet(&current_pkg_root.join("package.json"));
    if current_pkg.is_some() {
        current_resolved.package_root = Some(current_pkg_root.clone());
    }
    let current_class = classify_binary_install(
        &current_bin,
        &current_real,
        &current_resolved,
        opts.env,
        opts.uid_override,
    );
    let current_version = current_pkg
        .as_ref()
        .and_then(|p| p.get("version").and_then(|v| v.as_str()))
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .or_else(|| current_class.version.clone())
        .or_else(|| {
            // The running binary knows its own version (a PyPI wheel has no package.json).
            let running = std::env::current_exe().ok().and_then(|p| safe_realpath(&p));
            (running.as_deref() == Some(current_real.as_path()))
                .then(|| BUNDLED_VERSION.to_string())
        })
        .or_else(|| {
            if opts.package_root.is_none() {
                Some(BUNDLED_VERSION.to_string())
            } else {
                None
            }
        });
    let current_pkg_name = current_class.package_name.clone().or_else(|| {
        current_pkg
            .as_ref()
            .and_then(|p| p.get("name").and_then(|v| v.as_str()).map(str::to_string))
    });

    let current = CurrentInstallInfo {
        path: current_bin.to_string_lossy().into_owned(),
        real_path: current_real.to_string_lossy().into_owned(),
        package_root: current_pkg_root.to_string_lossy().into_owned(),
        version: current_version,
        kind: current_class.kind.clone(),
        prefix: current_class.prefix.clone(),
        package_name: current_pkg_name,
    };

    let raw_candidates = collect_candidate_paths(
        opts.cwd,
        opts.env,
        &home,
        opts.system_roots,
        max_version_dirs,
    );

    let mut probes_used = 0usize;
    let mut by_canonical: HashMap<String, InternalRecord> = HashMap::new();
    let mut path_selected: Option<PathSelectedInfo> = None;
    let current_key = norm_path(&current_real.to_string_lossy());

    let register_candidate = |bin_path: &Path,
                              source: &str,
                              path_index: Option<usize>,
                              by_canonical: &mut HashMap<String, InternalRecord>,
                              probes_used: &mut usize|
     -> HostInstallRecord {
        let resolved = resolve_canonical_pdd_target(
            bin_path,
            opts.env,
            (!home.is_empty()).then(|| Path::new(home.as_str())),
        );
        let shim_current = maybe_map_manager_shim_to_current(
            bin_path,
            &resolved.real_path,
            &current_real,
            opts.env,
        );
        let effective_real = shim_current.as_deref().unwrap_or(&resolved.real_path);
        let canonical_key = norm_path(&effective_real.to_string_lossy());
        let is_current = !current_key.is_empty() && canonical_key == current_key;
        let bin_str = bin_path.to_string_lossy().into_owned();

        if let Some(rec) = by_canonical.get_mut(&canonical_key) {
            if bin_str != rec.pub_rec.path && !rec.pub_rec.aliases.contains(&bin_str) {
                rec.pub_rec.aliases.push(bin_str.clone());
            }
            if let Some(pi) = path_index {
                rec.pub_rec.on_path = true;
                if rec.pub_rec.path_index.is_none_or(|cur| pi < cur) {
                    rec.pub_rec.path_index = Some(pi);
                    if rec.pub_rec.path != bin_str {
                        let old = std::mem::replace(&mut rec.pub_rec.path, bin_str.clone());
                        rec.pub_rec.aliases.retain(|a| a != &bin_str);
                        rec.pub_rec.aliases.insert(0, old);
                    }
                }
            }
            return rec.pub_rec.clone();
        }

        let info = if is_current {
            ClassifiedBinary {
                kind: current.kind.clone(),
                prefix: current.prefix.clone(),
                volta_home: current_class.volta_home.clone(),
                package_name: current.package_name.clone(),
                version: current.version.clone(),
            }
        } else {
            classify_binary_install(
                bin_path,
                &resolved.real_path,
                &resolved,
                opts.env,
                opts.uid_override,
            )
        };

        let mut version = info.version.clone();
        let mut version_timed_out = false;
        if !is_current && version.is_none() && !recursion_guarded && *probes_used < max_probes {
            *probes_used += 1;
            let (v, to) = probe_binary_version(bin_path, opts.cwd, opts.env, spawn_fn, timeout);
            version = v;
            version_timed_out = to;
        }

        let real_str = effective_real.to_string_lossy().into_owned();
        let remediation = remediation_for_install(&bin_str, &real_str, &info, is_current, &home);
        let pub_rec = HostInstallRecord {
            path: bin_str,
            aliases: Vec::new(),
            real_path: real_str,
            version,
            version_timed_out,
            kind: info.kind,
            prefix: info.prefix,
            package_name: info.package_name,
            source: if is_current {
                "current".to_string()
            } else {
                source.to_string()
            },
            on_path: path_index.is_some(),
            path_index,
            is_current,
            shadows_current: false,
            remediation,
        };
        let ret = pub_rec.clone();
        by_canonical.insert(
            canonical_key,
            InternalRecord {
                pub_rec,
                volta_home: info.volta_home,
            },
        );
        ret
    };

    for item in &raw_candidates {
        let rec = register_candidate(
            &item.path,
            &item.source,
            item.path_index,
            &mut by_canonical,
            &mut probes_used,
        );
        if item.path_index == Some(1) && path_selected.is_none() {
            path_selected = Some(PathSelectedInfo {
                path: item.path.to_string_lossy().into_owned(),
                real_path: rec.real_path,
                version: rec.version,
                is_current: rec.is_current,
                kind: rec.kind,
            });
        }
    }

    if !by_canonical.contains_key(&current_key) {
        by_canonical.insert(
            current_key.clone(),
            InternalRecord {
                pub_rec: HostInstallRecord {
                    path: current.path.clone(),
                    aliases: Vec::new(),
                    real_path: current.real_path.clone(),
                    version: current.version.clone(),
                    version_timed_out: false,
                    kind: current.kind.clone(),
                    prefix: current.prefix.clone(),
                    package_name: current.package_name.clone(),
                    source: "current".to_string(),
                    on_path: false,
                    path_index: None,
                    is_current: true,
                    shadows_current: false,
                    remediation: None,
                },
                volta_home: current_class.volta_home.clone(),
            },
        );
    }

    let default_shells = vec!["/bin/zsh".to_string(), "/bin/bash".to_string()];
    let explicit_shell_list = opts.login_shells.is_some();
    let configured_shells = opts.login_shells.unwrap_or(&default_shells);
    let mut login_shells = Vec::new();

    for shell_path in configured_shells {
        let name = Path::new(shell_path)
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| shell_path.clone());
        let mk = |status: &str| LoginShellProbe {
            shell: shell_path.clone(),
            name: name.clone(),
            status: status.to_string(),
            resolved_path: None,
            real_path: None,
            version: None,
            kind: None,
            remediation: None,
        };
        if !opts.check_login_shells || recursion_guarded {
            login_shells.push(mk("skipped"));
            continue;
        }
        if !(has_injected_spawn && explicit_shell_list)
            && !is_executable_file(Path::new(shell_path))
        {
            login_shells.push(mk("skipped"));
            continue;
        }

        let mut probe_env = opts.env.clone();
        probe_env.insert("PDD_PATH_PROBE".to_string(), "1".to_string());
        probe_env.insert("PDD_PATH_DIAG_DONE".to_string(), "1".to_string());
        probe_env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
        let args = vec!["-lc".to_string(), LOGIN_PROBE_CMD.to_string()];
        let reply = spawn_fn(shell_path, &args, opts.cwd, &probe_env, timeout);

        if reply.timed_out() || matches!(reply.signal(), Some("SIGTERM" | "SIGKILL")) {
            login_shells.push(mk("timeout"));
            continue;
        }
        if reply.spawn_error().is_some() || reply.exit_code() != Some(0) {
            login_shells.push(mk("not-found"));
            continue;
        }
        let Some(found_path) = parse_login_probe_stdout(reply.stdout()) else {
            login_shells.push(mk("not-found"));
            continue;
        };
        let resolved_found = if Path::new(&found_path).is_absolute() {
            PathBuf::from(&found_path)
        } else {
            opts.cwd.join(&found_path)
        };
        if !has_injected_spawn && !is_executable_file(&resolved_found) {
            login_shells.push(mk("not-found"));
            continue;
        }

        let rec = register_candidate(
            &resolved_found,
            &format!("login-{name}"),
            None,
            &mut by_canonical,
            &mut probes_used,
        );
        login_shells.push(LoginShellProbe {
            shell: shell_path.clone(),
            name,
            status: if rec.is_current {
                "match".to_string()
            } else {
                "mismatch".to_string()
            },
            resolved_path: Some(resolved_found.to_string_lossy().into_owned()),
            real_path: Some(rec.real_path),
            version: rec.version,
            kind: Some(rec.kind),
            remediation: if rec.is_current {
                None
            } else {
                rec.remediation
            },
        });
    }

    let current_path_index = by_canonical
        .get(&current_key)
        .and_then(|r| r.pub_rec.path_index);
    let shadowed_on_path = path_selected.as_ref().is_some_and(|p| !p.is_current);

    let mut installs: Vec<HostInstallRecord> = by_canonical
        .into_values()
        .map(|mut rec| {
            let shadows = !rec.pub_rec.is_current
                && rec.pub_rec.on_path
                && match (current_path_index, rec.pub_rec.path_index) {
                    (None, _) => true,
                    (Some(cur_i), Some(rec_i)) => rec_i < cur_i,
                    _ => false,
                };
            rec.pub_rec.shadows_current = shadows;
            let _ = rec.volta_home;
            rec.pub_rec
        })
        .collect();

    installs.sort_by(|a, b| {
        b.is_current
            .cmp(&a.is_current)
            .then_with(|| b.on_path.cmp(&a.on_path))
            .then_with(|| match (a.path_index, b.path_index) {
                (Some(ai), Some(bi)) => ai.cmp(&bi),
                _ => std::cmp::Ordering::Equal,
            })
            .then_with(|| a.path.cmp(&b.path))
    });

    let duplicates: Vec<HostInstallRecord> =
        installs.iter().filter(|i| !i.is_current).cloned().collect();
    let shell_splits: Vec<LoginShellProbe> = login_shells
        .iter()
        .filter(|s| s.status == "mismatch")
        .cloned()
        .collect();

    let path_only_paths: Vec<PathBuf> = raw_candidates
        .iter()
        .filter(|c| c.path_index.is_some())
        .map(|c| c.path.clone())
        .collect();
    let (raw_foreign, raw_legacy) = find_unscoped_npm_pdd(opts.cwd, opts.env, &path_only_paths);
    let legacy_bin_key = raw_legacy.as_deref().map(|l| {
        let b = Path::new(l).join("bin").join("pdd.mjs");
        norm_path(&safe_realpath(&b).unwrap_or(b).to_string_lossy())
    });
    let legacy_in_dups = legacy_bin_key
        .as_deref()
        .is_some_and(|k| duplicates.iter().any(|d| norm_path(&d.real_path) == k));
    let unscoped_legacy = raw_legacy
        .filter(|_| legacy_bin_key.as_deref() != Some(current_key.as_str()) && !legacy_in_dups);
    let unscoped_remediation = (raw_foreign.is_some() || unscoped_legacy.is_some())
        .then(|| "npm uninstall -g pdd && npm install -g @promptdriven/pdd".to_string());
    let unscoped_npm = UnscopedNpmInfo {
        foreign: raw_foreign,
        legacy: unscoped_legacy,
        remediation: unscoped_remediation,
    };

    let has_conflict = shadowed_on_path
        || !duplicates.is_empty()
        || !shell_splits.is_empty()
        || unscoped_npm.foreign.is_some()
        || unscoped_npm.legacy.is_some();

    HostInstallDiagnosis {
        current,
        installs,
        path_selected,
        shadowed_on_path,
        duplicates,
        unscoped_npm,
        login_shells,
        shell_splits,
        has_conflict,
    }
}

pub fn format_dual_install_warnings(
    diagnosis: &HostInstallDiagnosis,
    home: Option<&str>,
) -> Vec<String> {
    if !diagnosis.has_conflict {
        return Vec::new();
    }
    let fmt = |p: &str| clean_diag_text(&shorten_home_path(p, home));
    let mut lines = vec![
        "⚠ Competing pdd installs or shell PATH split detected (run `pdd doctor` for full details):"
            .to_string(),
    ];
    for dup in &diagnosis.duplicates {
        let ver = dup
            .version
            .as_deref()
            .map(clean_diag_text)
            .unwrap_or_else(|| {
                if dup.version_timed_out {
                    "version timed out".to_string()
                } else {
                    "version unknown".to_string()
                }
            });
        let tag = if dup.shadows_current {
            "shadows PATH".to_string()
        } else if dup.on_path {
            "on PATH".to_string()
        } else {
            clean_diag_text(&dup.kind)
        };
        let fix = dup
            .remediation
            .as_deref()
            .map(|r| format!(" — fix: {}", clean_diag_text(r)))
            .unwrap_or_default();
        lines.push(format!("  • {} ({ver}, {tag}){fix}", fmt(&dup.path)));
    }
    for split in &diagnosis.shell_splits {
        let ver = split
            .version
            .as_deref()
            .map(|v| format!(" ({})", clean_diag_text(v)))
            .unwrap_or_default();
        let curr_ver = diagnosis
            .current
            .version
            .as_deref()
            .map(|v| format!(" ({})", clean_diag_text(v)))
            .unwrap_or_default();
        let fix = split
            .remediation
            .as_deref()
            .map(|r| format!(" — fix: {}", clean_diag_text(r)))
            .unwrap_or_default();
        let resolved = split.resolved_path.as_deref().unwrap_or("");
        lines.push(format!(
            "  • {} -lc resolves {}{ver} instead of {}{curr_ver}{fix}",
            clean_diag_text(&split.name),
            fmt(resolved),
            fmt(&diagnosis.current.path)
        ));
    }
    if let Some(ref f) = diagnosis.unscoped_npm.foreign {
        let rem = diagnosis.unscoped_npm.remediation.as_deref().unwrap_or("");
        lines.push(format!(
            "  • Unrelated npm package \"pdd\" at {} — fix: {}",
            fmt(f),
            clean_diag_text(rem)
        ));
    }
    if let Some(ref l) = diagnosis.unscoped_npm.legacy {
        let rem = diagnosis.unscoped_npm.remediation.as_deref().unwrap_or("");
        lines.push(format!(
            "  • Unscoped npm package \"pdd\" at {} — fix: {}",
            fmt(l),
            clean_diag_text(rem)
        ));
    }
    lines
}

pub fn format_host_install_warnings(opts: &DiagnoseHostOptions<'_>) -> Vec<String> {
    if opts.env.get("PDD_PATH_DIAG_DONE").map(String::as_str) == Some("1")
        || opts.env.get("PDD_PATH_PROBE").map(String::as_str) == Some("1")
    {
        return Vec::new();
    }
    let home = resolve_safe_home(opts.home, opts.env);
    let diagnosis = diagnose_host_installs(opts);
    format_dual_install_warnings(&diagnosis, (!home.is_empty()).then_some(home.as_str()))
}

pub fn path_diagnostic(
    package_root: Option<&Path>,
    current_bin: Option<&Path>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    mode: &str,
) -> Vec<String> {
    if env.get("PDD_PATH_PROBE").map(String::as_str) == Some("1")
        || env.get("PDD_PATH_DIAG_DONE").map(String::as_str) == Some("1")
    {
        return Vec::new();
    }
    let home = resolve_safe_home(None, env);
    // A package root without package.json (a PyPI wheel's pdd_cli folder) runs this binary.
    let package = package_root
        .and_then(|root| Some((root, read_json_object_quiet(&root.join("package.json"))?)));
    let (version, running) = if let Some((root, pkg)) = package {
        let Some(ver) = pkg
            .get("version")
            .and_then(|v| v.as_str())
            .filter(|s| !s.is_empty())
        else {
            return Vec::new();
        };
        let js_bin = root.join("bin").join("pdd.mjs");
        let bin = if is_executable_file(&js_bin) {
            js_bin
        } else {
            current_bin.map(Path::to_path_buf).unwrap_or(js_bin)
        };
        if !is_executable_file(&bin) {
            return Vec::new();
        }
        (ver.to_string(), bin)
    } else {
        let bin = current_bin
            .map(Path::to_path_buf)
            .or_else(|| std::env::current_exe().ok())
            .unwrap_or_default();
        if bin.as_os_str().is_empty() || !is_executable_file(&bin) {
            return Vec::new();
        }
        (BUNDLED_VERSION.to_string(), bin)
    };

    let mut paths = Vec::new();
    let mut seen = HashSet::new();
    let mut seen_canonical = HashSet::new();
    for dir in path_list(env, cwd) {
        for name in pdd_bin_names() {
            let p = dir.join(name);
            if is_executable_file(&p) && seen.insert(p.clone()) {
                let canon_key = std::fs::canonicalize(&p)
                    .map(|c| norm_path(&c.to_string_lossy()))
                    .unwrap_or_else(|_| norm_path(&p.to_string_lossy()));
                if seen_canonical.insert(canon_key) {
                    paths.push(p);
                }
            }
        }
    }
    let current = safe_realpath(&running);
    let current_norm = current.as_deref().map(|p| norm_path(&p.to_string_lossy()));
    let selected = paths.first();

    let is_alpha = |p: &Path| -> bool {
        let Some(ref cn) = current_norm else {
            return false;
        };
        if let Some(direct) = safe_realpath(p) {
            if norm_path(&direct.to_string_lossy()) == *cn {
                return true;
            }
        }
        let resolved = resolve_canonical_pdd_target(
            p,
            env,
            (!home.is_empty()).then(|| Path::new(home.as_str())),
        );
        if norm_path(&resolved.real_path.to_string_lossy()) == *cn {
            return true;
        }
        if let Some(ref cur) = current {
            if let Some(mapped) =
                maybe_map_manager_shim_to_current(p, &resolved.real_path, cur, env)
            {
                return norm_path(&mapped.to_string_lossy()) == *cn;
            }
        }
        false
    };

    let shadowed = selected.is_some_and(|s| !is_alpha(s));
    let (foreign_npm, raw_legacy) = find_unscoped_npm_pdd(cwd, env, &paths);
    let legacy_npm = raw_legacy.filter(|l| {
        if mode == "setup" {
            return true;
        }
        let b = Path::new(l).join("bin").join("pdd.mjs");
        let k = safe_realpath(&b)
            .map(|p| norm_path(&p.to_string_lossy()))
            .unwrap_or_default();
        Some(k) != current_norm
    });
    let conflict = shadowed
        || paths.iter().any(|p| !is_alpha(p))
        || foreign_npm.is_some()
        || legacy_npm.is_some();

    if (mode == "version" && !conflict)
        || (mode == "setup" && !conflict && selected.is_some())
        || (mode == "workflow" && !shadowed)
    {
        return Vec::new();
    }

    let mut selected_version = format!("pdd {version}");
    if shadowed {
        selected_version = "version unavailable".to_string();
        if let Some(sel) = selected {
            let (v, _) = probe_binary_version(sel, cwd, env, &default_spawn, 2000);
            if let Some(v) = v {
                selected_version = v;
            }
        }
    }

    let running_str = running.to_string_lossy();
    let absolute = if running_str.ends_with(".mjs") {
        if let Some(node_bin) = env.get("PDD_NODE_EXEC_PATH").filter(|s| !s.is_empty()) {
            format!(
                "{} {}",
                safe_quote_shell_path(node_bin),
                safe_quote_shell_path(&running_str)
            )
        } else {
            safe_quote_shell_path(&running_str)
        }
    } else {
        safe_quote_shell_path(&running_str)
    };
    let selection = match selected {
        Some(sel) => format!(
            "PATH selects: {} ({selected_version}).",
            clean_diag_text(&sel.to_string_lossy())
        ),
        None => "PATH has no executable named pdd.".to_string(),
    };
    if mode == "version" {
        if shadowed {
            return vec![format!("Note: {selection} Run `pdd doctor` for details.")];
        }
        if let Some(other) = paths.iter().find(|p| !is_alpha(p)) {
            return vec![format!(
                "Note: another pdd install exists on PATH at {}; run `pdd doctor` for details.",
                clean_diag_text(&other.to_string_lossy())
            )];
        }
        if foreign_npm.is_some() || legacy_npm.is_some() {
            return vec![
                "Note: a competing unscoped npm \"pdd\" package exists on PATH; run `pdd doctor` for details."
                    .to_string(),
            ];
        }
        return Vec::new();
    }

    if mode == "workflow" {
        return vec![format!(
            "{selection} Running pdd {version}: {}. In workflow chats use \"$PDD_BIN\"; activate environments before correcting PATH.",
            clean_diag_text(&running_str)
        )];
    }

    let mut lines = vec![format!(
        "Running pdd {version}: {}.",
        clean_diag_text(&running_str)
    )];
    for (i, p) in paths.iter().enumerate() {
        lines.push(format!(
            "  PATH {}: {}",
            i + 1,
            clean_diag_text(&p.to_string_lossy())
        ));
    }
    lines.push(selection);

    if conflict || selected.is_none() {
        lines.push(
            "Later environment activation (for example conda) can reorder PATH and shadow this pdd again."
                .to_string(),
        );
        lines.push(format!("Use this pdd directly: {absolute}"));
        if let Some(alpha) = paths.iter().find(|p| {
            p.file_name()
                .map(|n| {
                    let s = n.to_string_lossy();
                    s.eq_ignore_ascii_case("pdd")
                        || s.eq_ignore_ascii_case("pdd.cmd")
                        || s.eq_ignore_ascii_case("pdd.exe")
                })
                .unwrap_or(false)
                && is_alpha(p)
        }) {
            if let Some(dir) = alpha.parent() {
                lines.push(format!(
                    "After environment activation, run: export PATH={}:\"$PATH\"; hash -r",
                    safe_quote_shell_path(&dir.to_string_lossy())
                ));
            }
        }
    }
    if let Some(f) = foreign_npm {
        lines.push(format!(
            "Found the unrelated npm package \"pdd\" at {}. Run: npm uninstall -g pdd && npm install -g @promptdriven/pdd",
            clean_diag_text(&f)
        ));
    }
    if let Some(l) = legacy_npm {
        lines.push(format!(
            "Found unscoped npm package \"pdd\" at {} (blocks @promptdriven/pdd on bin/pdd). Run: npm uninstall -g pdd && npm install -g @promptdriven/pdd",
            clean_diag_text(&l)
        ));
    }
    lines
}

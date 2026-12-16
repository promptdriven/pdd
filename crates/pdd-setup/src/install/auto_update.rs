// Prompt: prompts/cli/cli-update.prompt.md

use super::activation::{claim, newer, owned, record_attempt};
use super::kind::{has_legacy_unscoped_pdd, InstallClassification};
use super::native_release::{download_and_replace_native_binary, find_native_release_asset};
use super::update::{
    default_github_fetch, resolve_npm_native_pdd_binary, resolve_update_install, CliUpdateOptions,
};
use crate::release::pick_latest_release;
use crate::skills::BUNDLED_VERSION;
use pdd_infra::subprocess::lookup_env_ci;
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::Path;

pub const WORKER_ARG: &str = "--internal-auto-update";
type Env = BTreeMap<String, String>;

pub(super) fn allowed(env: &Env, terminals: [bool; 3]) -> bool {
    terminals == [true; 3]
        && ![
            "PDD_NO_AUTO_UPDATE",
            "PDD_NO_UPDATE_CHECK",
            "PDD_PATH_PROBE",
        ]
        .iter()
        .any(|k| lookup_env_ci(env, k) == Some("1"))
        && ![
            "CI",
            "CONTINUOUS_INTEGRATION",
            "GITHUB_ACTIONS",
            "GITLAB_CI",
            "BUILDKITE",
            "TF_BUILD",
            "PDD_AGENT_SESSION",
            "PDD_AUTOPILOT_CONTEXT",
        ]
        .iter()
        .any(|k| lookup_env_ci(env, k).is_some())
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub fn schedule(_: &Env, _: Option<&Path>, _: [bool; 3]) {}

#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn schedule(env: &Env, bin: Option<&Path>, terminals: [bool; 3]) {
    use std::os::unix::process::CommandExt;
    use std::process::{Command, Stdio};

    if !allowed(env, terminals) {
        return;
    }
    let Some(bin) = bin else { return };
    if std::env::current_exe().ok().as_deref() != Some(bin) {
        return;
    }
    let mut child = Command::new(bin);
    child
        .arg(WORKER_ARG)
        .env_clear()
        .envs(env)
        .env("PDD_UPDATE_PARENT", std::process::id().to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    child.process_group(0);
    // The parent exits immediately after dispatch. No pipes or join handles tie it to the worker.
    let _ = child.spawn();
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Channel {
    Npm,
    Volta,
    Uv,
    Pipx,
    Standalone,
}

pub(super) fn identify(
    install: &InstallClassification,
    bin: &Path,
    native: Option<&Path>,
) -> Option<Channel> {
    let real = bin.canonicalize().ok()?;
    if real != bin
        || !owned(bin)
        || !owned(bin.parent()?)
        || bin.file_name()? != if cfg!(windows) { "pdd.exe" } else { "pdd" }
        || bin.ancestors().any(|p| {
            p.join(".git").exists()
                || matches!(
                    p.file_name().and_then(|v| v.to_str()),
                    Some("_npx" | ".pnpm" | "pnpm")
                )
        })
    {
        return None;
    }
    let root = install.real_package_root.as_deref()?;
    let prefix = install.prefix.as_deref()?;
    if install.kind != "native-binary"
        && (!bin.starts_with(prefix)
            || bin
                .ancestors()
                .take_while(|p| *p != prefix)
                .any(|p| !owned(p)))
    {
        return None;
    }
    match install.kind.as_str() {
        "native-binary"
            if native == Some(bin)
                && !bin.ancestors().any(|p| {
                    matches!(
                        p.file_name().and_then(|v| v.to_str()),
                        Some(
                            "node_modules"
                                | "site-packages"
                                | "dist-packages"
                                | "target"
                                | "debug"
                                | "release"
                                | "venvs"
                                | "tools"
                                | "_bin"
                        )
                    )
                }) =>
        {
            Some(Channel::Standalone)
        }
        "npm-global" | "volta"
            if !install.is_legacy_unscoped
                && !has_legacy_unscoped_pdd(install, None)
                && resolve_npm_native_pdd_binary(root)?.as_path() == bin
                && bin.starts_with(root)
                && root.ends_with("lib/node_modules/@promptdriven/pdd")
                && !prefix.components().any(|c| c.as_os_str() == "node_modules") =>
        {
            let manifest = pdd_infra::fs_safe::read_json_object_quiet(&root.join("package.json"))?;
            if manifest.get("name")? != "@promptdriven/pdd"
                || manifest.get("version")? != BUNDLED_VERSION
            {
                return None;
            }
            Some(if install.kind == "volta" {
                Channel::Volta
            } else {
                Channel::Npm
            })
        }
        "pypi" if root.join("_bin/pdd") == bin => {
            let (tool, venv) = install.python_upgrade()?;
            if tool.program == "pipx" {
                // pipx can persist arbitrary URLs and pip arguments in its receipt.
                // Only plain registry installs are safe to replay in a temporary store.
                let receipt =
                    pdd_infra::fs_safe::read_json_object_quiet(&venv.join("pipx_metadata.json"))?;
                let main = receipt.get("main_package")?;
                if main.get("package_or_url")?.as_str()? != "pdd-cli"
                    || !main.get("pip_args")?.as_array()?.is_empty()
                {
                    return None;
                }
            }
            if !owned(tool.store(venv)?) {
                return None;
            }
            Some(if tool.program == "uv" {
                Channel::Uv
            } else {
                Channel::Pipx
            })
        }
        _ => None,
    }
}

pub(super) fn stable_release(payload: Value, current: &str) -> Option<(String, Value)> {
    let stable = Value::Array(
        payload
            .as_array()?
            .iter()
            .filter(|item| {
                let tag = item["tag_name"].as_str().unwrap_or_default();
                item["draft"] != true
                    && item["prerelease"] != true
                    && newer(tag.strip_prefix('v').unwrap_or(tag), current)
            })
            .cloned()
            .collect(),
    );
    let picked = pick_latest_release(&stable)?;
    let release = stable
        .as_array()?
        .iter()
        .find(|r| r["tag_name"] == picked.tag)?;
    let version = picked.tag.strip_prefix('v').unwrap_or(&picked.tag);
    Some((version.into(), release.clone()))
}

pub fn run_worker(env: &Env, root: Option<&Path>, bin: Option<&Path>) -> Option<()> {
    if !allowed(env, [true; 3]) || !env.contains_key("PDD_UPDATE_PARENT") {
        return None;
    }
    let bin = bin?;
    let opts = CliUpdateOptions {
        env,
        package_root: root.unwrap_or(bin.parent()?),
        current_bin: Some(bin),
        home: None,
        cwd: bin.parent()?,
        state_home: None,
        uid_override: None,
        fetch_override: None,
        spawn_override: None,
        skip_host_warnings: true,
        skip_delegated_setup: true,
    };
    let (install, native) = resolve_update_install(&opts, None);
    let channel = identify(&install, bin, native.as_deref())?;
    // Managed package upgrades need a kernel-supported directory exchange.
    if channel != Channel::Standalone && !cfg!(any(target_os = "linux", target_os = "macos")) {
        return None;
    }
    let lock = claim(&install, native.as_deref(), None, None)?;
    record_attempt(&lock, chrono::Utc::now().timestamp())?;
    if matches!(channel, Channel::Uv | Channel::Pipx) {
        return super::managed::python(&install, bin, env);
    }
    let payload = default_github_fetch("repos/promptdriven/pdd/releases?per_page=10").ok()?;
    let (version, release) = stable_release(payload, BUNDLED_VERSION)?;
    if channel == Channel::Standalone {
        let asset =
            find_native_release_asset(&release, std::env::consts::OS, std::env::consts::ARCH)?;
        download_and_replace_native_binary(&asset, bin, BUNDLED_VERSION, &version).ok()
    } else {
        super::managed::npm(&install, bin, env, &version)
    }
}

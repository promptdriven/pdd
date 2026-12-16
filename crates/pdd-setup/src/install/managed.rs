// Prompt: prompts/cli/cli-update.prompt.md

//! Managers only write to disposable stores. Exchange one complete package tree
//! after verifying it, leaving the manager's external launcher at the same path.

use super::activation::{newer, owned, version_matches};
use super::kind::{npm_command_for_install, InstallClassification};
use super::update::{read_npm_release_version, resolve_npm_native_pdd_binary};
use crate::skills::BUNDLED_VERSION;
use pdd_infra::subprocess::run_direct_command;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::Path;
use std::time::Duration;

type Env = BTreeMap<String, String>;

fn manager_env(env: &Env) -> Env {
    // Do not inherit project-specific index, install target or script overrides.
    env.iter()
        .filter(|(key, _)| {
            matches!(
                key.as_str(),
                "PATH" | "HOME" | "LANG" | "TMPDIR" | "HTTPS_PROXY" | "NO_PROXY"
            )
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

fn activate(live: &Path, staged: &Path, bin: &Path, version: &str) -> Option<()> {
    let candidate = staged.join(bin.strip_prefix(live).ok()?);
    if !newer(version, BUNDLED_VERSION)
        || !owned(&candidate)
        || candidate.canonicalize().ok()? != candidate
        || !super::kind::is_native_binary(&candidate)
        || !version_matches(&candidate, version)
        || !owned(bin)
        || !version_matches(bin, BUNDLED_VERSION)
        || !owned(live)
        || !owned(live.parent()?)
        || live.canonicalize().ok()? != live
        || bin.canonicalize().ok()? != bin
        || !owned(staged)
    {
        return None;
    }
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use rustix::fs::{renameat_with, RenameFlags, CWD};
        renameat_with(CWD, staged, CWD, live, RenameFlags::EXCHANGE).ok()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        None
    }
}

#[cfg(unix)]
fn stage_volta(home: &Path, stage: &Path) -> Option<()> {
    fs::create_dir_all(stage.join("tools/user")).ok()?;
    let platform = "tools/user/platform.json";
    fs::copy(home.join(platform), stage.join(platform)).ok()?;
    // Mirror installed runtimes only. Volta can create new versions in the
    // temporary image without adding anything to the live toolchain.
    for image in ["tools/image/node", "tools/image/npm"] {
        let source = home.join(image);
        if !source.try_exists().ok()? && image == "tools/image/npm" {
            continue;
        }
        let target = stage.join(image);
        fs::create_dir_all(&target).ok()?;
        for entry in fs::read_dir(source).ok()? {
            let entry = entry.ok()?;
            std::os::unix::fs::symlink(entry.path(), target.join(entry.file_name())).ok()?;
        }
    }
    // Volta's layout migration looks up the bundled npm version here.
    let inventory = "tools/inventory/node";
    if home.join(inventory).try_exists().ok()? {
        fs::create_dir_all(stage.join(inventory)).ok()?;
        for entry in fs::read_dir(home.join(inventory)).ok()? {
            let entry = entry.ok()?;
            if entry.file_name().to_str()?.ends_with("-npm") && entry.file_type().ok()?.is_file() {
                fs::copy(entry.path(), stage.join(inventory).join(entry.file_name())).ok()?;
            }
        }
    }
    Some(())
}

pub(super) fn npm(
    install: &InstallClassification,
    bin: &Path,
    env: &Env,
    version: &str,
) -> Option<()> {
    if !matches!(install.kind.as_str(), "npm-global" | "volta") || !newer(version, BUNDLED_VERSION)
    {
        return None;
    }
    let live = install.real_package_root.as_deref()?;
    let dir = tempfile::tempdir_in(live.parent()?).ok()?;
    let stage = dir.path();
    let mut isolated = install.clone();
    let relative = live.strip_prefix(install.prefix.as_ref()?).ok()?;
    isolated.prefix = Some(stage.to_owned());
    let mut clean = manager_env(env);
    clean.insert(
        "npm_config_userconfig".into(),
        stage.join("empty.npmrc").to_str()?.into(),
    );
    clean.insert(
        "npm_config_registry".into(),
        "https://registry.npmjs.org/".into(),
    );
    clean.insert(
        "npm_config_globalconfig".into(),
        stage.join("global.npmrc").to_str()?.into(),
    );
    let published =
        read_npm_release_version(&run_direct_command, &isolated, stage, &clean).ok()??;
    if published != version {
        return None;
    }
    if install.kind == "volta" {
        // Only the registry query uses the live home. Keep package and shim writes private.
        #[cfg(unix)]
        stage_volta(install.volta_home.as_deref()?, stage)?;
        isolated.volta_home = Some(stage.to_owned());
    }
    let mut cmd = npm_command_for_install(
        &isolated,
        "install",
        &format!("@promptdriven/pdd@{version}"),
        &clean,
    );
    cmd.args
        .insert(cmd.args.len() - 1, "--include=optional".into());
    if !run_direct_command(&cmd.command, &cmd.args, stage, &cmd.env, 120_000).ok() {
        return None;
    }
    let staged = stage.join(relative);
    let manifest = pdd_infra::fs_safe::read_json_object_quiet(&staged.join("package.json"))?;
    if manifest.get("version")? != version
        || manifest.get("name")? != "@promptdriven/pdd"
        || !staged.join("bin/pdd.mjs").is_file()
        || resolve_npm_native_pdd_binary(&staged)? != staged.join(bin.strip_prefix(live).ok()?)
    {
        return None;
    }
    activate(live, &staged, bin, version)
}

fn wheel(dir: &Path) -> Option<String> {
    let client = reqwest::blocking::Client::builder()
        .timeout(Duration::from_secs(30))
        .redirect(reqwest::redirect::Policy::none())
        .build()
        .ok()?;
    let response = client
        .get("https://pypi.org/pypi/pdd-cli/json")
        .send()
        .ok()?
        .error_for_status()
        .ok()?;
    let meta: Value = serde_json::from_reader(response.take(8 * 1024 * 1024)).ok()?;
    let version = meta["info"]["version"].as_str()?;
    if !newer(version, BUNDLED_VERSION) {
        return None;
    }
    let arch = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => "arm64",
        (_, arch) => arch,
    };
    let platform = if cfg!(target_os = "macos") {
        "macosx"
    } else {
        "manylinux"
    };
    let asset = meta["urls"].as_array()?.iter().find(|v| {
        let name = v["filename"].as_str().unwrap_or_default();
        v["yanked"] == false
            && name.starts_with(&format!("pdd_cli-{version}-py3-none-{platform}"))
            && name.ends_with(&format!("_{arch}.whl"))
    })?;
    let name = asset["filename"].as_str()?;
    let url = url::Url::parse(asset["url"].as_str()?).ok()?;
    if url.scheme() != "https"
        || url.host_str() != Some("files.pythonhosted.org")
        || !url.username().is_empty()
        || url.password().is_some()
        || url.port().is_some()
        || url.path_segments()?.next_back()? != name
        || name.contains(['/', '\\'])
    {
        return None;
    }
    let mut bytes = Vec::new();
    client
        .get(url)
        .send()
        .ok()?
        .error_for_status()
        .ok()?
        .take(256 * 1024 * 1024)
        .read_to_end(&mut bytes)
        .ok()?;
    if !hex::encode(Sha256::digest(&bytes))
        .eq_ignore_ascii_case(asset["digests"]["sha256"].as_str()?)
    {
        return None;
    }
    fs::write(dir.join(name), bytes).ok()?;
    Some(version.into())
}

#[cfg(unix)]
fn copy_environment(from: &Path, to: &Path) -> Option<()> {
    fs::create_dir_all(to).ok()?;
    for entry in fs::read_dir(from).ok()? {
        let entry = entry.ok()?;
        let dest = to.join(entry.file_name());
        let kind = entry.file_type().ok()?;
        if kind.is_dir() {
            copy_environment(&entry.path(), &dest)?;
        } else if kind.is_file() {
            fs::copy(entry.path(), dest).ok()?;
        } else if kind.is_symlink() {
            let link = fs::read_link(entry.path()).ok()?;
            if !(entry.file_name() == "lib64" && link == Path::new("lib")
                || entry.file_name().to_str()?.starts_with("python") && entry.path().is_file())
            {
                return None;
            }
            std::os::unix::fs::symlink(link, dest).ok()?;
        } else {
            return None;
        }
    }
    Some(())
}

// Console-script shebangs and tool receipts can contain absolute paths.
fn relocate(tree: &Path, from: &Path, to: &Path) -> Option<()> {
    for entry in fs::read_dir(tree.join("bin")).ok()? {
        let entry = entry.ok()?;
        if entry.file_type().ok()?.is_file() && entry.file_name().to_str()?.starts_with("pdd") {
            rewrite(&entry.path(), from, to)?;
        }
    }
    for name in ["uv-receipt.toml", "pipx_metadata.json"] {
        let file = tree.join(name);
        if file.is_file() {
            rewrite(&file, from, to)?;
        }
    }
    Some(())
}

fn rewrite(path: &Path, from: &Path, to: &Path) -> Option<()> {
    let contents = fs::read_to_string(path).ok()?;
    if contents.contains(from.to_str()?) {
        fs::write(path, contents.replace(from.to_str()?, to.to_str()?)).ok()?;
    }
    Some(())
}

pub(super) fn python(install: &InstallClassification, bin: &Path, env: &Env) -> Option<()> {
    upgrade_python(install, bin, env, wheel)
}

pub(super) fn upgrade_python(
    install: &InstallClassification,
    bin: &Path,
    env: &Env,
    fetch: impl FnOnce(&Path) -> Option<String>,
) -> Option<()> {
    let (tool, live) = install.python_upgrade()?;
    let dir = tempfile::tempdir_in(live.parent()?).ok()?;
    let store = dir.path();
    let staged = store.join(if tool.program == "uv" {
        "pdd-cli"
    } else {
        "venvs/pdd-cli"
    });
    let version = fetch(store)?;
    if !newer(&version, BUNDLED_VERSION) {
        return None;
    }
    #[cfg(unix)]
    copy_environment(live, &staged)?;
    let root = staged.join(
        install
            .real_package_root
            .as_ref()?
            .strip_prefix(live)
            .ok()?,
    );
    let pth = root.parent()?.join("pipx_shared.pth");
    let shared = tool.store(live)?.join("shared");
    let staged_shared = store.join("shared");
    if tool.program == "pipx" && shared.try_exists().ok()? {
        if !owned(&shared) {
            return None;
        }
        #[cfg(unix)]
        copy_environment(&shared, &staged_shared)?;
        if pth.try_exists().ok()? {
            rewrite(&pth, &shared, &staged_shared)?;
        }
    }
    relocate(&staged, live, &staged)?;
    let mut clean = manager_env(env);
    clean.insert(tool.store_var.into(), store.to_str()?.into());
    clean.insert("UV_TOOL_BIN_DIR".into(), store.join("bin").to_str()?.into());
    clean.insert("PIPX_BIN_DIR".into(), store.join("bin").to_str()?.into());
    clean.insert("PIPX_MAN_DIR".into(), store.join("man").to_str()?.into());
    for prefix in ["PIP", "UV"] {
        clean.insert(format!("{prefix}_NO_INDEX"), "1".into());
        clean.insert(format!("{prefix}_FIND_LINKS"), store.to_str()?.into());
    }
    clean.insert("PIP_CONFIG_FILE".into(), "/dev/null".into());
    // pipx can use uv as its resolver. Confine both backends to the verified wheel.
    clean.insert("UV_OFFLINE".into(), "1".into());
    clean.insert("UV_NO_CACHE".into(), "1".into());
    clean.insert("UV_NO_CONFIG".into(), "1".into());
    clean.insert("UV_LINK_MODE".into(), "copy".into());
    let mut args = tool.args.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    if tool.program == "uv" {
        // uv removes every old install-path in its receipt, even with UV_TOOL_BIN_DIR set.
        // Never expose external launcher paths or saved index options to the staging run.
        fs::write(
            staged.join("uv-receipt.toml"),
            r#"[tool]
requirements = [{ name = "pdd-cli" }]
entrypoints = []
"#,
        )
        .ok()?;
        args.extend([
            "--no-index".into(),
            "--find-links".into(),
            store.to_str()?.into(),
        ]);
    }
    if !run_direct_command(tool.program, &args, store, &clean, 120_000).ok() {
        return None;
    }
    relocate(&staged, &staged, live)?;
    if tool.program == "pipx" && pth.try_exists().ok()? {
        rewrite(&pth, &staged_shared, &shared)?;
    }
    if tool.program == "uv" {
        fs::copy(live.join("uv-receipt.toml"), staged.join("uv-receipt.toml")).ok()?;
    }
    for name in pdd_infra::native_binaries::WRAPPER_BINARIES {
        let rel = Path::new("bin").join(name);
        if live.join(&rel).exists() && !staged.join(rel).is_file() {
            return None;
        }
    }
    if !root
        .parent()?
        .join(format!("pdd_cli-{version}.dist-info/METADATA"))
        .is_file()
        || !staged.join("bin/pdd").is_file()
    {
        return None;
    }
    activate(live, &staged, bin, &version)
}

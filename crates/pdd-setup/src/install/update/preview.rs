// Prompt: prompts/cli/cli-update.prompt.md

use super::{check_cli_update, CliUpdateOptions};
use pdd_runtime::manager::{
    is_higher_semver, preview_registry_release, resolve_runtime_client, ResolveOptions,
    RuntimeClientSource, RUNTIME_CLIENT_NO_INSTALL_ENV, RUNTIME_CLIENT_PACKAGE_NAME,
    RUNTIME_CLIENT_PATH_ENV,
};
use serde::Serialize;
use std::io::{self, Write};

#[derive(Debug, Serialize)]
struct RuntimeClientPreview {
    status: &'static str,
    active_version: Option<String>,
    active_source: &'static str,
    latest_compatible: Option<String>,
    apply_command: Option<&'static str>,
    line: String,
    writes_marker: bool,
    writes_files: bool,
}

fn preview_runtime_client_update(
    opts: &ResolveOptions<'_>,
    registry_release: impl FnOnce() -> Result<Option<String>, &'static str>,
) -> RuntimeClientPreview {
    let active = resolve_runtime_client(opts).ok();
    let override_path = opts
        .env
        .get(RUNTIME_CLIENT_PATH_ENV)
        .map(|path| path.trim())
        .filter(|path| !path.is_empty());
    let active_source = match (override_path, active.as_ref().map(|client| client.source)) {
        (Some(_), _) | (_, Some(RuntimeClientSource::Env)) => "override",
        (_, Some(RuntimeClientSource::Managed)) => "managed",
        (_, Some(RuntimeClientSource::Bundled | RuntimeClientSource::Vendor)) => "bundled",
        (_, None) => "none",
    };
    let active_version = active.map(|client| client.version);
    let identity = match &active_version {
        Some(version) => format!("{RUNTIME_CLIENT_PACKAGE_NAME}@{version} ({active_source})"),
        None => RUNTIME_CLIENT_PACKAGE_NAME.to_string(),
    };
    let (status, latest_compatible, apply_command, line) = if let Some(path) = override_path {
        (
            "override",
            None,
            None,
            format!("{identity} is pinned by {RUNTIME_CLIENT_PATH_ENV} ({path:?}). Managed updates are skipped."),
        )
    } else if opts
        .env
        .get(RUNTIME_CLIENT_NO_INSTALL_ENV)
        .map(String::as_str)
        == Some("1")
    {
        (
            "install_disabled",
            None,
            None,
            format!(
                "Managed updates for {identity} are disabled by {RUNTIME_CLIENT_NO_INSTALL_ENV}=1."
            ),
        )
    } else {
        match registry_release() {
            Err(_) => (
                "check_unavailable",
                None,
                None,
                format!("{identity} — update check could not be completed."),
            ),
            Ok(Some(latest)) if active_version.as_deref().is_none_or(|v| is_higher_semver(&latest, v)) => {
                let current = if active_version.is_some() {
                    identity
                } else {
                    format!("{identity} not installed")
                };
                let line = format!("{current} -> {latest} available. Run `pdd update` to apply.");
                ("update_available", Some(latest), Some("pdd update"), line)
            }
            Ok(latest) if active_version.is_some() => (
                "up_to_date",
                latest,
                None,
                format!("{identity} is up to date."),
            ),
            Ok(_) => (
                "check_unavailable",
                None,
                None,
                format!("No compatible {identity} release was found. The update check could not be completed."),
            ),
        }
    };
    RuntimeClientPreview {
        status,
        active_version,
        active_source,
        latest_compatible,
        apply_command,
        line: format!("Runtime client: {line}"),
        writes_marker: false,
        writes_files: false,
    }
}

/// Preview the CLI and runtime client independently, using the CLI check's exit code.
pub fn preview_cli_update(
    opts: &CliUpdateOptions<'_>,
    json: bool,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> i32 {
    let cli = if json {
        check_cli_update(opts, &mut io::sink(), stderr)
    } else {
        check_cli_update(opts, stdout, stderr)
    };
    let runtime_client = preview_runtime_client_update(
        &ResolveOptions {
            env: opts.env,
            cwd: opts.cwd,
            package_root: Some(opts.package_root),
            current_exe: opts.current_bin,
            allow_first_run_install: false,
        },
        || {
            let scratch = tempfile::tempdir().map_err(|_| "could not isolate the npm probe")?;
            preview_registry_release(opts.env, opts.cwd, scratch.path())
        },
    );
    if json {
        let _ = writeln!(
            stdout,
            "{}",
            serde_json::json!({
                "cli": {
                    "exit_code": cli.exit_code,
                    "from_version": cli.from_version,
                    "to_version": cli.to_version.filter(|_| cli.exit_code == 0),
                },
                "runtime_client": runtime_client,
            })
        );
    } else {
        let _ = writeln!(stdout, "{}", runtime_client.line);
    }
    cli.exit_code
}

#[cfg(test)]
mod tests {
    use super::*;
    use pdd_runtime::manager::RUNTIME_CLIENT_HOME_ENV;
    use std::collections::BTreeMap;
    use std::fs;

    #[test]
    fn registry_result_keeps_the_active_client_and_never_recommends_a_downgrade() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let env = BTreeMap::from([(RUNTIME_CLIENT_HOME_ENV.into(), root.display().to_string())]);
        let opts = ResolveOptions {
            env: &env,
            cwd: root,
            package_root: Some(root),
            current_exe: None,
            allow_first_run_install: false,
        };
        for active_version in [None, Some("2.5.0"), Some("2.6.0"), Some("2.7.0")] {
            if let Some(version) = active_version {
                let current = root.join("current");
                fs::create_dir_all(current.join("src/runtime")).unwrap();
                fs::write(current.join("src/index.mjs"), "").unwrap();
                fs::write(current.join("src/runtime/index.mjs"), "").unwrap();
                fs::write(
                    current.join("package.json"),
                    serde_json::json!({"name": RUNTIME_CLIENT_PACKAGE_NAME, "version": version})
                        .to_string(),
                )
                .unwrap();
            }
            let expected_available = matches!(active_version, None | Some("2.5.0"));
            let release = preview_runtime_client_update(&opts, || Ok(Some("2.6.0".into())));
            assert_eq!(release.active_version.as_deref(), active_version);
            assert_eq!(release.latest_compatible.as_deref(), Some("2.6.0"));
            assert_eq!(
                release.apply_command,
                expected_available.then_some("pdd update")
            );
            assert_eq!(
                release.status,
                if expected_available {
                    "update_available"
                } else {
                    "up_to_date"
                }
            );
            assert!(!release.writes_marker);
            assert!(!release.writes_files);
            let empty = preview_runtime_client_update(&opts, || Ok(None));
            assert_eq!(
                empty.status,
                if active_version.is_some() {
                    "up_to_date"
                } else {
                    "check_unavailable"
                }
            );
            assert_eq!(empty.latest_compatible, None);
            assert_eq!(empty.apply_command, None);
            let offline = preview_runtime_client_update(&opts, || Err("offline"));
            assert_eq!(offline.status, "check_unavailable");
            assert_eq!(offline.active_version.as_deref(), active_version);
            assert_eq!(offline.latest_compatible, None);
            assert!(offline.line.contains("update check could not be completed"));
        }
    }

    #[test]
    fn invalid_explicit_override_takes_precedence_over_no_install() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let mut env = BTreeMap::from([
            (RUNTIME_CLIENT_HOME_ENV.into(), root.display().to_string()),
            (RUNTIME_CLIENT_PATH_ENV.into(), "missing-client".into()),
            (RUNTIME_CLIENT_NO_INSTALL_ENV.into(), "1".into()),
        ]);
        for (status, source, label) in [
            ("override", "override", RUNTIME_CLIENT_PATH_ENV),
            ("install_disabled", "none", RUNTIME_CLIENT_NO_INSTALL_ENV),
        ] {
            let opts = ResolveOptions {
                env: &env,
                cwd: root,
                package_root: Some(root),
                current_exe: None,
                allow_first_run_install: false,
            };
            let preview =
                preview_runtime_client_update(&opts, || panic!("unexpected registry lookup"));
            assert_eq!(preview.status, status);
            assert_eq!(preview.active_source, source);
            assert_eq!(preview.active_version, None);
            assert!(preview.line.contains(label));
            env.remove(RUNTIME_CLIENT_PATH_ENV);
        }
        assert!(fs::read_dir(root).unwrap().next().is_none());
    }
}

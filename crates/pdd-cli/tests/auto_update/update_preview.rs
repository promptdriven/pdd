#![cfg(unix)]

use serde_json::Value;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, Output};

fn executable(path: &Path, script: &str) {
    fs::write(path, script).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn write_client(path: &Path, version: &str) {
    fs::create_dir_all(path.join("src/runtime")).unwrap();
    fs::write(path.join("src/index.mjs"), "").unwrap();
    fs::write(path.join("src/runtime/index.mjs"), "").unwrap();
    fs::write(
        path.join("package.json"),
        serde_json::json!({"name": "@promptdriven/runtime-client", "version": version}).to_string(),
    )
    .unwrap();
}

struct Fixture {
    root: tempfile::TempDir,
}

impl Fixture {
    fn new() -> Self {
        let root = tempfile::tempdir().unwrap();
        let binary = root.path().join("pdd");
        if fs::hard_link(env!("CARGO_BIN_EXE_pdd"), &binary).is_err() {
            fs::copy(env!("CARGO_BIN_EXE_pdd"), &binary).unwrap();
        }
        fs::write(root.path().join("package.json"), r#"{"version":"0.2.6"}"#).unwrap();
        executable(
            &root.path().join("gh"),
            "#!/bin/sh\n[ \"$RELEASE_FAIL\" != 1 ] || exit 1\nprintf '%s\\n' '[{\"tag_name\":\"v0.2.6\"}]'\n",
        );
        executable(
            &root.path().join("npm"),
            r#"#!/bin/sh
[ "$1 $2 $3 $4" = 'view @promptdriven/runtime-client versions --json' ] || exit 91
[ "$5" = '--prefix' ] && [ -d "$6" ] && [ "$6" != "$HOME" ] || exit 92
[ "$7" = '--cache' ] && [ "$8" = "$6/cache" ] || exit 93
[ "$9" = '--logs-dir' ] && [ "${10}" = "$6/logs" ] || exit 94
[ "${14}" = '--no-timing' ] || exit 95
[ "$REGISTRY_FAIL" != 1 ] || exit 1
printf '%s\n' "$REGISTRY_VERSIONS"
"#,
        );
        Self { root }
    }

    fn path(&self) -> &Path {
        self.root.path()
    }

    fn run(&self, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
        let root = self.path();
        let mut command = Command::new(root.join("pdd"));
        command
            .args(args)
            .current_dir(root)
            .env_clear()
            .env("HOME", root)
            .env("PATH", root)
            .env("HTTPS_PROXY", "http://127.0.0.1:0")
            .env(
                "REGISTRY_VERSIONS",
                r#"["2.5.0","2.6.0","2.7.0-beta.1","3.0.0"]"#,
            )
            .envs(extra_env.iter().copied());
        // A sibling test can briefly inherit the writable handle from a fallback copy.
        let mut retries = 0;
        loop {
            match command.output() {
                Err(err) if err.kind() == std::io::ErrorKind::ExecutableFileBusy && retries < 4 => {
                    retries += 1;
                    std::thread::sleep(std::time::Duration::from_millis(15));
                }
                result => return result.unwrap(),
            }
        }
    }
}

#[test]
fn current_cli_reports_a_newer_managed_client_despite_the_daily_cooldown() {
    let fixture = Fixture::new();
    let state = fixture.path().join(".pdd");
    let client = state.join("runtime-client/current");
    write_client(&client, "2.5.0");
    let timestamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
        .to_string();
    let marker = state.join("runtime-client/last-npm-check");
    fs::write(&marker, &timestamp).unwrap();
    let cache = state.join("release-check.json");
    fs::write(&cache, "{}").unwrap();
    let skill = fixture.path().join(".agents/skills/pdd/SKILL.md");
    fs::create_dir_all(skill.parent().unwrap()).unwrap();
    fs::write(&skill, "installed skill").unwrap();
    let watched = [&marker, &cache, &skill, &client.join("package.json")];
    let before = watched.map(|p| {
        (
            fs::read(p).unwrap(),
            p.metadata().unwrap().modified().unwrap(),
        )
    });

    let out = fixture.run(&["update", "--dry-run"], &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("pdd 0.2.6 is already up to date."),
        "{stdout}"
    );
    assert!(
        stdout.contains("@promptdriven/runtime-client@2.5.0 (managed) -> 2.6.0 available"),
        "{stdout}"
    );
    assert!(stdout.contains("Run `pdd update` to apply."), "{stdout}");

    let out = fixture.run(&["update", "--dry-run", "--json"], &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        doc["cli"],
        serde_json::json!({"exit_code": 0, "from_version": "0.2.6", "to_version": "0.2.6"})
    );
    let runtime = &doc["runtime_client"];
    assert_eq!(runtime["status"], "update_available");
    assert_eq!(runtime["active_version"], "2.5.0");
    assert_eq!(runtime["active_source"], "managed");
    assert_eq!(runtime["latest_compatible"], "2.6.0");
    assert_eq!(runtime["apply_command"], "pdd update");
    assert_eq!(runtime["writes_files"], false);
    assert_eq!(runtime["writes_marker"], false);
    assert_eq!(
        watched.map(|p| (
            fs::read(p).unwrap(),
            p.metadata().unwrap().modified().unwrap()
        )),
        before
    );
    assert_eq!(
        fs::read_dir(state.join("runtime-client")).unwrap().count(),
        2
    );
}

#[test]
fn preview_and_apply_select_the_same_release_with_or_without_a_hint() {
    for (hint, expected) in [("", "2.8.0"), ("2.6.0", "2.6.0"), ("2.06.0", "2.8.0")] {
        let fixture = Fixture::new();
        let current = fixture.path().join(".pdd/runtime-client/current");
        write_client(&current, "2.5.0");
        executable(
            &fixture.path().join("npm"),
            r#"#!/bin/sh
case "$1 $2 $3" in
  'view @promptdriven/runtime-client versions')
    printf '%s\n' '["2.5.0","2.6.0","2.8.0"]'
    ;;
  'view @promptdriven/runtime-client@2.6.0 version')
    printf '%s\n' '"2.6.0"'
    ;;
  'install --no-audit --no-fund')
    case "$7" in
      '@promptdriven/runtime-client@>=2.2.0 <3.0.0') version=2.6.0 ;; # npm favors the compatible latest tag
      '@promptdriven/runtime-client@2.6.0') version=2.6.0 ;;
      '@promptdriven/runtime-client@2.8.0') version=2.8.0 ;;
      *) exit 91 ;;
    esac
    version="${STAGED_VERSION:-$version}"
    dest="$6/node_modules/@promptdriven/runtime-client"
    /bin/mkdir -p "$dest/src/runtime" || exit 92
    : > "$dest/src/index.mjs"
    : > "$dest/src/runtime/index.mjs"
    printf '{"name":"@promptdriven/runtime-client","version":"%s"}\n' "$version" > "$dest/package.json"
    ;;
  *) exit 93 ;;
esac
"#,
        );
        let env = [("PDD_RUNTIME_CLIENT_HINT_VERSION", hint)];
        let preview = fixture.run(&["update", "--dry-run", "--json"], &env);
        assert!(preview.status.success(), "{preview:?}");
        let payload: Value = serde_json::from_slice(&preview.stdout).unwrap();
        let runtime = &payload["runtime_client"];
        assert_eq!(runtime["status"], "update_available");
        assert_eq!(runtime["latest_compatible"], expected, "hint {hint:?}");

        let applied = fixture.run(&["update"], &env);
        assert!(applied.status.success(), "{applied:?}");
        assert!(
            String::from_utf8_lossy(&applied.stdout).contains(&format!(
                "Runtime client: @promptdriven/runtime-client@{expected} (managed)"
            )),
            "preview selected {expected}, but apply returned {applied:?}"
        );
        let installed = current.join("node_modules/@promptdriven/runtime-client/package.json");
        let installed_manifest = fs::read(&installed).unwrap();
        let manifest: Value = serde_json::from_slice(&installed_manifest).unwrap();
        assert_eq!(manifest["version"], runtime["latest_compatible"]);

        let mismatched = fixture.run(&["update"], &[env[0], ("STAGED_VERSION", "2.7.0")]);
        assert!(mismatched.status.success(), "{mismatched:?}");
        assert!(
            String::from_utf8_lossy(&mismatched.stderr)
                .contains("Downloaded client differs from the requested release."),
            "{mismatched:?}"
        );
        assert_eq!(fs::read(&installed).unwrap(), installed_manifest);
    }
}

#[test]
fn previews_current_missing_and_unavailable_clients_in_both_formats() {
    let fixture = Fixture::new();
    let client = fixture.path().join(".pdd/runtime-client/current");
    for (installed, env, status, target, text) in [
        (
            None,
            vec![],
            "update_available",
            Some("2.6.0"),
            "not installed -> 2.6.0 available",
        ),
        (
            Some("2.6.0"),
            vec![(
                "REGISTRY_VERSIONS",
                r#"["2.1.9","2.6.0","2.7.0-rc.1","2.7.0+build","2.08.0","v2.9.0","3.0.0","invalid"]"#,
            )],
            "up_to_date",
            Some("2.6.0"),
            "@promptdriven/runtime-client@2.6.0 (managed) is up to date",
        ),
        (
            Some("2.9.0"),
            vec![("REGISTRY_VERSIONS", r#"["3.0.0"]"#)],
            "up_to_date",
            None,
            "@promptdriven/runtime-client@2.9.0 (managed) is up to date",
        ),
        (
            Some("2.9.0"),
            vec![("REGISTRY_FAIL", "1")],
            "check_unavailable",
            None,
            "@promptdriven/runtime-client@2.9.0 (managed) — update check could not be completed",
        ),
        (
            Some("2.9.0"),
            vec![("REGISTRY_VERSIONS", "malformed JSON")],
            "check_unavailable",
            None,
            "update check could not be completed",
        ),
        (
            Some("2.9.0"),
            vec![("REGISTRY_VERSIONS", r#""2.10.0""#)],
            "update_available",
            Some("2.10.0"),
            "2.9.0 (managed) -> 2.10.0 available",
        ),
    ] {
        if let Some(version) = installed {
            write_client(&client, version);
        }
        let out = fixture.run(&["update", "--dry-run"], &env);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8(out.stdout).unwrap();
        assert!(stdout.contains(text), "{stdout}");
        let out = fixture.run(&["update", "--json", "--dry-run"], &env);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
        let runtime = &doc["runtime_client"];
        assert_eq!(runtime["status"], status);
        assert_eq!(runtime["active_version"], serde_json::json!(installed));
        assert_eq!(runtime["latest_compatible"], serde_json::json!(target));
        assert_eq!(
            runtime["active_source"],
            if installed.is_some() {
                "managed"
            } else {
                "none"
            }
        );
        assert_eq!(runtime["line"], stdout.lines().last().unwrap());
        assert_eq!(client.exists(), installed.is_some());
    }
}

#[test]
fn override_and_install_opt_out_stop_the_registry_probe() {
    let fixture = Fixture::new();
    write_client(
        &fixture
            .path()
            .join("node_modules/@promptdriven/runtime-client"),
        "2.5.0",
    );
    write_client(&fixture.path().join("override"), "2.4.0");
    let npm_log = fixture.path().join("npm-ran");
    executable(
        &fixture.path().join("npm"),
        "#!/bin/sh\n: > npm-ran\nexit 1\n",
    );
    for (env, status, version, source, text) in [
        (
            vec![("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")],
            "install_disabled",
            Some("2.5.0"),
            "bundled",
            "PDD_RUNTIME_CLIENT_NO_INSTALL=1",
        ),
        (
            vec![
                ("PDD_RUNTIME_CLIENT_PATH", "override"),
                ("PDD_RUNTIME_CLIENT_NO_INSTALL", "1"),
            ],
            "override",
            Some("2.4.0"),
            "override",
            "PDD_RUNTIME_CLIENT_PATH (override). The override stays in effect after `pdd update`.",
        ),
        (
            vec![("PDD_RUNTIME_CLIENT_PATH", r"C:\dev\missing-override")],
            "override",
            None,
            "override",
            r"PDD_RUNTIME_CLIENT_PATH (C:\dev\missing-override)",
        ),
    ] {
        let out = fixture.run(&["update", "--json"], &env);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
        let runtime = &doc["runtime_client"];
        assert_eq!(runtime["status"], status);
        assert_eq!(runtime["active_version"], serde_json::json!(version));
        assert_eq!(runtime["active_source"], source);
        assert_eq!(runtime["latest_compatible"], Value::Null);
        assert_eq!(runtime["apply_command"], Value::Null);
        assert!(
            runtime["line"].as_str().unwrap().contains(text),
            "{runtime}"
        );
        let out = fixture.run(&["update", "--dry-run"], &env);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8(out.stdout).unwrap().contains(text));
    }
    assert!(!npm_log.exists());
    assert!(!fixture.path().join(".pdd/runtime-client").exists());
}

#[test]
fn cli_release_failure_still_reports_the_runtime_client_result() {
    let fixture = Fixture::new();
    let out = fixture.run(&["update", "--dry-run", "--json"], &[("RELEASE_FAIL", "1")]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("could not check releases"));
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        doc["cli"],
        serde_json::json!({"exit_code": 1, "from_version": "0.2.6", "to_version": null})
    );
    assert_eq!(doc["runtime_client"]["status"], "update_available");
    assert_eq!(doc["runtime_client"]["latest_compatible"], "2.6.0");
}

//! Tests for the managed `@promptdriven/runtime-client` version resolver,
//! atomic auto-updater (server-hint + explicit `pdd update`, daily npm check),
//! thin Rust->Node bridge, and retained compiled code test helpers.

use pdd_runtime::bridge::{
    locate_runtime_runner, run_try_ext, TryOptionsExt, RUNTIME_RUNNER_PATH_ENV,
};
use pdd_runtime::compiled_test::exact_json::{parse_exact_json, stringify_exact_json};
use pdd_runtime::jit::{resolve_bridge, BridgeLocation, BRIDGE_PATH_ENV};
use pdd_runtime::manager::{
    compare_semver, find_managed_runtime_client, is_higher_semver, is_within_semver_ceiling,
    maybe_spawn_background_refresh, parse_semver, refresh_managed_runtime_client,
    resolve_refresh_spec, resolve_runtime_client, RefreshOutcome, ResolveOptions,
    RuntimeClientError, RuntimeClientSource, RUNTIME_CLIENT_HINT_VERSION_ENV,
    RUNTIME_CLIENT_HOME_ENV, RUNTIME_CLIENT_LATEST_SPEC, RUNTIME_CLIENT_NO_BG_REFRESH_ENV,
    RUNTIME_CLIENT_NO_INSTALL_ENV, RUNTIME_CLIENT_PATH_ENV,
};
use pdd_runtime::runners::{
    embedded_runners_digest, materialize_embedded_runners, RUNNER_BRIDGE, RUNNER_CACHE,
    RUNNER_MODULE_HOST, RUNNER_OPERATIONS, RUNNER_RUNTIME_RUNNER, RUNNER_SIM_AST_VM,
    RUNNER_TRY_DOORS,
};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use tempfile::tempdir;

#[path = "../../test-support/executable.rs"]
mod test_executable;

fn write_fake_runtime_client(dir: &Path, version: &str) {
    fs::create_dir_all(dir.join("src").join("runtime")).unwrap();
    fs::write(
        dir.join("package.json"),
        serde_json::json!({
            "name": "@promptdriven/runtime-client",
            "version": version,
            "type": "module",
            "exports": { ".": "./src/index.mjs" }
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        dir.join("src").join("index.mjs"),
        "export * from './runtime/index.mjs';\n",
    )
    .unwrap();
    fs::write(
        dir.join("src").join("runtime").join("index.mjs"),
        "export const version = 'fake';\n",
    )
    .unwrap();
}

#[cfg(unix)]
fn write_executable(path: &Path, body: &str) {
    test_executable::write_executable(path, body, 0o755);
}

#[test]
fn semver_parsing_and_comparison() {
    assert_eq!(parse_semver("2.2.0").unwrap().raw, "2.2.0");
    assert_eq!(parse_semver("v2.3.1").unwrap().raw, "2.3.1");
    assert!(parse_semver("not-a-version").is_none());
    assert!(parse_semver("2.2").is_none());

    assert_eq!(compare_semver("2.2.0", "2.2.0"), Ordering::Equal);
    assert_eq!(compare_semver("2.3.0", "2.2.9"), Ordering::Greater);
    assert_eq!(compare_semver("2.2.1", "2.2.0"), Ordering::Greater);
    assert_eq!(compare_semver("2.2.0-rc.1", "2.2.0"), Ordering::Less);
    assert_eq!(
        compare_semver("2.2.0-rc.2", "2.2.0-rc.1"),
        Ordering::Greater
    );

    assert!(is_higher_semver("2.3.0", "2.2.0"));
    assert!(!is_higher_semver("2.2.0", "2.2.0"));
    assert!(!is_higher_semver("2.1.9", "2.2.0"));
    assert!(!is_higher_semver("bogus", "2.2.0"));

    assert!(RUNTIME_CLIENT_LATEST_SPEC.contains("<3.0.0"));
    assert!(is_within_semver_ceiling("2.4.0"));
    assert!(is_within_semver_ceiling("2.99.0"));
    assert!(!is_within_semver_ceiling("3.0.0"));
    assert!(!is_within_semver_ceiling("3.1.0-alpha.1"));
}

#[test]
fn resolution_order_override_then_higher_semver_managed_vs_bundled() {
    let tmp = tempdir().unwrap();
    let cwd = tmp.path().join("cwd");
    let pkg = tmp.path().join("pkg");
    let managed_home = tmp.path().join("managed");
    let override_dir = tmp.path().join("override-client");
    fs::create_dir_all(&cwd).unwrap();

    let bundled_dir = pkg
        .join("node_modules")
        .join("@promptdriven")
        .join("runtime-client");
    write_fake_runtime_client(&bundled_dir, "2.2.0");

    let managed_dir = managed_home
        .join("current")
        .join("node_modules")
        .join("@promptdriven")
        .join("runtime-client");
    write_fake_runtime_client(&managed_dir, "2.1.5");

    let mut env = BTreeMap::new();
    env.insert(
        RUNTIME_CLIENT_HOME_ENV.to_string(),
        managed_home.to_string_lossy().into_owned(),
    );
    env.insert(RUNTIME_CLIENT_NO_INSTALL_ENV.to_string(), "1".to_string());

    // Bundled 2.2.0 > managed 2.1.5 -> bundled wins (never downgrades on pdd upgrade).
    let res = resolve_runtime_client(&ResolveOptions {
        env: &env,
        cwd: &cwd,
        package_root: Some(&pkg),
        current_exe: None,
        allow_first_run_install: false,
    })
    .unwrap();
    assert_eq!(res.version, "2.2.0");
    assert_eq!(res.source, RuntimeClientSource::Bundled);

    // Managed 2.3.0 > bundled 2.2.0 -> managed wins.
    write_fake_runtime_client(&managed_dir, "2.3.0");
    let res = resolve_runtime_client(&ResolveOptions {
        env: &env,
        cwd: &cwd,
        package_root: Some(&pkg),
        current_exe: None,
        allow_first_run_install: false,
    })
    .unwrap();
    assert_eq!(res.version, "2.3.0");
    assert_eq!(res.source, RuntimeClientSource::Managed);

    // Explicit PDD_RUNTIME_CLIENT_PATH always wins when valid.
    write_fake_runtime_client(&override_dir, "2.0.1");
    env.insert(
        RUNTIME_CLIENT_PATH_ENV.to_string(),
        override_dir.to_string_lossy().into_owned(),
    );
    let res = resolve_runtime_client(&ResolveOptions {
        env: &env,
        cwd: &cwd,
        package_root: Some(&pkg),
        current_exe: None,
        allow_first_run_install: false,
    })
    .unwrap();
    assert_eq!(res.version, "2.0.1");
    assert_eq!(res.source, RuntimeClientSource::Env);

    // Explicit PDD_RUNTIME_CLIENT_PATH fails closed when invalid (never silently falls back).
    env.insert(
        RUNTIME_CLIENT_PATH_ENV.to_string(),
        tmp.path()
            .join("does-not-exist")
            .to_string_lossy()
            .into_owned(),
    );
    let err = resolve_runtime_client(&ResolveOptions {
        env: &env,
        cwd: &cwd,
        package_root: Some(&pkg),
        current_exe: None,
        allow_first_run_install: false,
    })
    .unwrap_err();
    assert!(matches!(err, RuntimeClientError::OverrideInvalid(_)));
}

#[cfg(unix)]
#[test]
fn atomic_refresh_install_swap_and_offline_fail_open() {
    let tmp = tempdir().unwrap();
    let managed_home = tmp.path().join("managed");
    let fake_bin = tmp.path().join("bin");
    fs::create_dir_all(&fake_bin).unwrap();

    // Fake npm that installs @promptdriven/runtime-client@2.4.0 into --prefix.
    let npm_ok = fake_bin.join("npm-ok");
    write_executable(
        &npm_ok,
        r#"#!/bin/sh
prefix=""
while [ $# -gt 0 ]; do
  if [ "$1" = "--prefix" ]; then
    prefix="$2"
    shift 2
  else
    shift
  fi
done
dest="$prefix/node_modules/@promptdriven/runtime-client"
mkdir -p "$dest/src/runtime"
printf '{"name":"@promptdriven/runtime-client","version":"2.4.0","type":"module"}\n' > "$dest/package.json"
printf 'export * from "./runtime/index.mjs";\n' > "$dest/src/index.mjs"
printf 'export const ok = true;\n' > "$dest/src/runtime/index.mjs"
exit 0
"#,
    );

    let mut env = BTreeMap::new();
    env.insert(
        RUNTIME_CLIENT_HOME_ENV.to_string(),
        managed_home.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_NPM_BIN".to_string(),
        npm_ok.to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        format!("{}:/usr/bin:/bin", fake_bin.display()),
    );

    let out = refresh_managed_runtime_client(&env, None, None, None);
    match out {
        RefreshOutcome::Updated { version, dir } => {
            assert_eq!(version, "2.4.0");
            assert!(dir.join("package.json").is_file());
        }
        other => panic!("expected Updated, got {other:?}"),
    }
    assert!(!managed_home.join("refresh.lock").exists());

    // Offline / failing npm leaves existing 2.4.0 intact (fail-open).
    let npm_fail = fake_bin.join("npm-fail");
    write_executable(
        &npm_fail,
        "#!/bin/sh\necho 'network unreachable' >&2\nexit 1\n",
    );
    env.insert(
        "PDD_NPM_BIN".to_string(),
        npm_fail.to_string_lossy().into_owned(),
    );
    let out = refresh_managed_runtime_client(&env, None, None, None);
    match out {
        RefreshOutcome::Failed { reason, active } => {
            assert!(reason.contains("network unreachable"), "{reason}");
            assert_eq!(active.unwrap().version, "2.4.0");
        }
        other => panic!("expected Failed, got {other:?}"),
    }

    // Active lock held by current live PID causes clean SkippedLockBusy.
    fs::write(
        managed_home.join("refresh.lock"),
        serde_json::json!({ "pid": std::process::id(), "at_secs": 4_000_000_000u64 }).to_string(),
    )
    .unwrap();
    env.insert(
        "PDD_NPM_BIN".to_string(),
        npm_ok.to_string_lossy().into_owned(),
    );
    let busy = refresh_managed_runtime_client(&env, None, None, None);
    assert!(matches!(busy, RefreshOutcome::SkippedLockBusy { .. }));
    let _ = fs::remove_file(managed_home.join("refresh.lock"));
}

#[cfg(unix)]
#[test]
fn background_refresh_triggers_only_on_strictly_higher_server_hint() {
    let tmp = tempdir().unwrap();
    let marker = tmp.path().join("spawned.txt");
    let marker_tmp = tmp.path().join("spawned.txt.tmp");
    let fake_node = tmp.path().join("fake-node");
    let fake_runner = tmp.path().join("runner.mjs");
    fs::write(&fake_runner, "// stub\n").unwrap();
    write_executable(
        &fake_node,
        &format!(
            "#!/bin/sh\nprintf '%s:%s\\n' \"$2\" \"$PDD_RUNTIME_CLIENT_HINT_VERSION\" > '{}' && mv '{}' '{}'\n",
            marker_tmp.display(),
            marker_tmp.display(),
            marker.display()
        ),
    );

    let mut env = BTreeMap::new();
    // Equal or lower hint must NOT spawn.
    assert!(!maybe_spawn_background_refresh(
        "2.2.0",
        "2.2.0",
        &fake_node,
        &fake_runner,
        &env
    ));
    assert!(!maybe_spawn_background_refresh(
        "2.1.9",
        "2.2.0",
        &fake_node,
        &fake_runner,
        &env
    ));
    assert!(!marker.exists());

    // Disabled flag must NOT spawn.
    env.insert(
        RUNTIME_CLIENT_NO_BG_REFRESH_ENV.to_string(),
        "1".to_string(),
    );
    assert!(!maybe_spawn_background_refresh(
        "2.3.0",
        "2.2.0",
        &fake_node,
        &fake_runner,
        &env
    ));
    assert!(!marker.exists());
    env.remove(RUNTIME_CLIENT_NO_BG_REFRESH_ENV);

    // Hints at or above the <3.0.0 ceiling must NOT spawn background refresh.
    assert!(!maybe_spawn_background_refresh(
        "3.0.0",
        "2.4.0",
        &fake_node,
        &fake_runner,
        &env
    ));
    assert!(!marker.exists());

    // Strictly higher hint spawns detached refresh.
    assert!(maybe_spawn_background_refresh(
        "2.3.0",
        "2.2.0",
        &fake_node,
        &fake_runner,
        &env
    ));
    for _ in 0..250 {
        if marker.exists() {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    let text = fs::read_to_string(&marker).unwrap_or_default();
    assert_eq!(text.trim(), "refresh-managed:2.3.0");
}

#[test]
fn compiled_test_exact_bigint_json_preserved() {
    let raw = r#"{"big":9007199254740993,"float":1.5,"zero":0}"#;
    let parsed = parse_exact_json(raw).unwrap();
    assert_eq!(stringify_exact_json(&parsed), raw);
}

#[test]
fn first_run_install_recovers_when_neither_managed_nor_bundled_exists() {
    #[cfg(unix)]
    {
        let tmp = tempdir().unwrap();
        let cwd = tmp.path().join("cwd");
        let managed_home = tmp.path().join("managed");
        let fake_bin = tmp.path().join("bin");
        fs::create_dir_all(&cwd).unwrap();
        fs::create_dir_all(&fake_bin).unwrap();
        let npm_ok = fake_bin.join("npm");
        write_executable(
            &npm_ok,
            r#"#!/bin/sh
prefix=""
while [ $# -gt 0 ]; do
  if [ "$1" = "--prefix" ]; then
    prefix="$2"
    shift 2
  else
    shift
  fi
done
dest="$prefix/node_modules/@promptdriven/runtime-client"
mkdir -p "$dest/src/runtime"
printf '{"name":"@promptdriven/runtime-client","version":"2.5.0","type":"module"}\n' > "$dest/package.json"
printf 'export * from "./runtime/index.mjs";\n' > "$dest/src/index.mjs"
printf 'export const ok = true;\n' > "$dest/src/runtime/index.mjs"
exit 0
"#,
        );
        let mut env = BTreeMap::new();
        env.insert(
            RUNTIME_CLIENT_HOME_ENV.to_string(),
            managed_home.to_string_lossy().into_owned(),
        );
        env.insert(
            "PATH".to_string(),
            format!("{}:/usr/bin:/bin", fake_bin.display()),
        );
        let resolved = resolve_runtime_client(&ResolveOptions {
            env: &env,
            cwd: &cwd,
            package_root: Some(tmp.path().join("empty-pkg").as_path()),
            current_exe: None,
            allow_first_run_install: true,
        })
        .unwrap();
        assert_eq!(resolved.version, "2.5.0");
        assert_eq!(resolved.source, RuntimeClientSource::Managed);
    }
}

#[test]
fn embedded_runners_materialize_atomically_and_repair_corruption() {
    let tmp = tempdir().unwrap();
    let managed_home = tmp.path().join("managed");
    let mut env = BTreeMap::new();
    env.insert(
        RUNTIME_CLIENT_HOME_ENV.to_string(),
        managed_home.to_string_lossy().into_owned(),
    );

    let dir = materialize_embedded_runners(&env).unwrap();
    let digest = embedded_runners_digest();
    assert_eq!(digest.len(), 64);
    assert_eq!(dir, managed_home.join("runners").join(digest));
    assert!(dir.join(".complete").is_file());

    let repo_jit = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("runtime-jit");
    for name in [
        RUNNER_RUNTIME_RUNNER,
        RUNNER_TRY_DOORS,
        RUNNER_BRIDGE,
        RUNNER_CACHE,
        RUNNER_MODULE_HOST,
        RUNNER_OPERATIONS,
        RUNNER_SIM_AST_VM,
    ] {
        let materialized = fs::read_to_string(dir.join(name)).unwrap();
        let source = fs::read_to_string(repo_jit.join(name)).unwrap();
        assert_eq!(materialized, source, "mismatch for embedded {name}");
    }

    // Warm call reuses exact same directory.
    assert_eq!(materialize_embedded_runners(&env).unwrap(), dir);

    // Corrupting a materialized file triggers atomic repair.
    fs::write(dir.join(RUNNER_RUNTIME_RUNNER), "corrupted").unwrap();
    let repaired = materialize_embedded_runners(&env).unwrap();
    assert_eq!(repaired, dir);
    assert_eq!(
        fs::read_to_string(dir.join(RUNNER_RUNTIME_RUNNER)).unwrap(),
        fs::read_to_string(repo_jit.join(RUNNER_RUNTIME_RUNNER)).unwrap()
    );
}

#[test]
fn standalone_runner_and_bridge_fallback_keep_overrides_fail_closed() {
    let tmp = tempdir().unwrap();
    let cwd = tmp.path().join("repo");
    let standalone_bin_dir = tmp.path().join("standalone/bin");
    let standalone_exe = standalone_bin_dir.join("pdd");
    let managed_home = tmp.path().join("managed");
    fs::create_dir_all(cwd.join("runtime-jit")).unwrap();
    fs::create_dir_all(&standalone_bin_dir).unwrap();
    fs::write(&standalone_exe, "").unwrap();
    // Decoy files inside working repo must NEVER be selected.
    fs::write(cwd.join("runtime-jit/runtime-runner.mjs"), "// decoy\n").unwrap();
    fs::write(cwd.join("runtime-jit/bridge.mjs"), "// decoy\n").unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        RUNTIME_CLIENT_HOME_ENV.to_string(),
        managed_home.to_string_lossy().into_owned(),
    );

    let expected_dir = managed_home.join("runners").join(embedded_runners_digest());

    let runner = locate_runtime_runner(&env, &cwd, None, Some(&standalone_exe)).unwrap();
    assert_eq!(runner, expected_dir.join(RUNNER_RUNTIME_RUNNER));

    let bridge = resolve_bridge(&env, &cwd, None, Some(&standalone_exe));
    assert_eq!(
        bridge,
        BridgeLocation::Found(expected_dir.join(RUNNER_BRIDGE))
    );

    // Explicit PDD_RUNTIME_RUNNER_PATH override stays strictly fail-closed.
    let mut bad_runner_env = env.clone();
    bad_runner_env.insert(
        RUNTIME_RUNNER_PATH_ENV.to_string(),
        tmp.path()
            .join("nope/runtime-runner.mjs")
            .display()
            .to_string(),
    );
    let err =
        locate_runtime_runner(&bad_runner_env, &cwd, None, Some(&standalone_exe)).unwrap_err();
    assert_eq!(err, "PDD_RUNTIME_RUNNER_PATH does not name a file.");

    // Explicit PDD_JIT_BRIDGE_PATH override stays strictly fail-closed.
    let mut bad_bridge_env = env.clone();
    bad_bridge_env.insert(
        BRIDGE_PATH_ENV.to_string(),
        tmp.path().join("nope/bridge.mjs").display().to_string(),
    );
    assert_eq!(
        resolve_bridge(&bad_bridge_env, &cwd, None, Some(&standalone_exe)),
        BridgeLocation::OverrideMissing
    );
}
#[test]
fn runtime_bridge_receives_large_piped_json_without_64kib_truncation() {
    use pdd_runtime::bridge::{
        capture_source_summary, read_saved_story_evidence, SavedStoryEvidenceInput,
    };

    let tmp = tempdir().unwrap();
    let client_dir = tmp.path().join("fake-client");
    write_fake_runtime_client(&client_dir, "2.2.0");
    fs::write(
        client_dir.join("src").join("runtime").join("index.mjs"),
        r#"export function captureSource() {
  const files = Array.from({ length: 1500 }, (_, i) => ({
    path: `src/module-${String(i).padStart(4, '0')}/${'x'.repeat(80)}.mjs`,
  }));
  return { sha256: 'a'.repeat(64), files };
}
export async function savedStoryEvidence() {
  const stories = Array.from({ length: 1500 }, (_, i) => ({
    story: `user_stories/story-${String(i).padStart(4, '0')}-${'s'.repeat(80)}.md`,
    pass: true,
    current: true,
    result: 'passed',
    at: 1700000000 + i,
  }));
  return { stories, warnings: [] };
}
"#,
    )
    .unwrap();

    let runner_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("runtime-jit")
        .join("runtime-runner.mjs");
    let mut env = BTreeMap::new();
    env.insert(
        RUNTIME_CLIENT_PATH_ENV.to_string(),
        client_dir.to_string_lossy().into_owned(),
    );
    env.insert(
        RUNTIME_RUNNER_PATH_ENV.to_string(),
        runner_path.to_string_lossy().into_owned(),
    );

    let captured = capture_source_summary(tmp.path(), None, &env)
        .expect("capture_source_summary should parse >128 KiB JSON without 64 KiB truncation");
    assert_eq!(captured.files.len(), 1500);
    assert_eq!(captured.sha256.len(), 64);

    let evidence = read_saved_story_evidence(
        &SavedStoryEvidenceInput {
            root: tmp.path(),
            comparison_root: None,
            any_root: false,
            limit: None,
        },
        &env,
    );
    assert!(
        evidence.warnings.is_empty(),
        "unexpected warnings: {:?}",
        evidence.warnings
    );
    assert_eq!(evidence.stories.len(), 1500);
}

#[test]
fn refresh_spec_pins_semver_ceiling_and_validates_hint() {
    let mut env = BTreeMap::new();
    assert!(!RUNTIME_CLIENT_LATEST_SPEC.contains("@latest"));
    assert_eq!(resolve_refresh_spec(&env, None), RUNTIME_CLIENT_LATEST_SPEC);

    env.insert(
        RUNTIME_CLIENT_HINT_VERSION_ENV.to_string(),
        "2.6.2".to_string(),
    );
    assert_eq!(
        resolve_refresh_spec(&env, None),
        "@promptdriven/runtime-client@2.6.2"
    );

    for bad in [
        "3.0.0",
        "3.2.0-rc.1",
        "2.1.9",
        "1.0.0",
        "2.06.0",
        "2.6.0-01",
        "2.6.0+",
        "latest",
        "2.5.0; rm -rf /",
    ] {
        env.insert(RUNTIME_CLIENT_HINT_VERSION_ENV.to_string(), bad.to_string());
        assert_eq!(
            resolve_refresh_spec(&env, None),
            RUNTIME_CLIENT_LATEST_SPEC,
            "bad hint {bad} must fall back to pinned SemVer range"
        );
    }

    assert_eq!(
        resolve_refresh_spec(&env, Some("@promptdriven/runtime-client@2.4.0")),
        "@promptdriven/runtime-client@2.4.0"
    );
}

#[cfg(unix)]
#[test]
fn refresh_passes_pinned_spec_honors_valid_hint_and_rejects_major_3_downloads() {
    let tmp = tempdir().unwrap();
    let managed_home = tmp.path().join("managed");
    let fake_bin = tmp.path().join("bin");
    let spec_log = tmp.path().join("specs.txt");
    fs::create_dir_all(&fake_bin).unwrap();

    let fake_npm = fake_bin.join("fake-npm");
    write_executable(
        &fake_npm,
        &format!(
            r#"#!/bin/sh
prefix=""
last=""
while [ $# -gt 0 ]; do
  if [ "$1" = "--prefix" ]; then
    prefix="$2"
    shift 2
  else
    last="$1"
    shift
  fi
done
printf '%s\n' "$last" >> '{}'
dest="$prefix/node_modules/@promptdriven/runtime-client"
mkdir -p "$dest/src/runtime"
ver="${{FAKE_NPM_VERSION:-2.4.0}}"
printf '{{"name":"@promptdriven/runtime-client","version":"%s","type":"module"}}\n' "$ver" > "$dest/package.json"
printf 'export * from "./runtime/index.mjs";\n' > "$dest/src/index.mjs"
printf 'export const ok = true;\n' > "$dest/src/runtime/index.mjs"
exit 0
"#,
            spec_log.display()
        ),
    );

    let mut env = BTreeMap::new();
    env.insert(
        RUNTIME_CLIENT_HOME_ENV.to_string(),
        managed_home.to_string_lossy().into_owned(),
    );
    env.insert(
        "PDD_NPM_BIN".to_string(),
        fake_npm.to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        format!("{}:/usr/bin:/bin", fake_bin.display()),
    );
    env.insert("FAKE_NPM_VERSION".to_string(), "2.4.0".to_string());

    let out = refresh_managed_runtime_client(&env, None, None, None);
    assert!(matches!(out, RefreshOutcome::Updated { ref version, .. } if version == "2.4.0"));

    // Valid <3.0.0 hint is forwarded as exact pin.
    env.insert(
        RUNTIME_CLIENT_HINT_VERSION_ENV.to_string(),
        "2.6.0".to_string(),
    );
    env.insert("FAKE_NPM_VERSION".to_string(), "2.6.0".to_string());
    let out = refresh_managed_runtime_client(&env, None, None, None);
    assert!(matches!(out, RefreshOutcome::Updated { ref version, .. } if version == "2.6.0"));

    // 3.0.0 hint falls back to pinned <3.0.0 range AND a downloaded 3.0.0 package is refused without clobbering 2.6.0.
    env.insert(
        RUNTIME_CLIENT_HINT_VERSION_ENV.to_string(),
        "3.0.0".to_string(),
    );
    env.insert("FAKE_NPM_VERSION".to_string(), "3.0.0".to_string());
    let out = refresh_managed_runtime_client(&env, None, None, None);
    match out {
        RefreshOutcome::Failed { reason, active } => {
            assert!(reason.contains("<3.0.0"), "{reason}");
            assert_eq!(active.unwrap().version, "2.6.0");
        }
        other => panic!("expected Failed for 3.0.0 download, got {other:?}"),
    }

    let specs: Vec<String> = fs::read_to_string(&spec_log)
        .unwrap()
        .lines()
        .map(String::from)
        .collect();
    assert_eq!(
        specs,
        vec![
            RUNTIME_CLIENT_LATEST_SPEC.to_string(),
            "@promptdriven/runtime-client@2.6.0".to_string(),
            RUNTIME_CLIENT_LATEST_SPEC.to_string(),
        ]
    );

    // Even if a 3.0.0 directory is manually placed in current/, find_managed_runtime_client ignores it.
    let current_pkg = managed_home
        .join("current")
        .join("node_modules")
        .join("@promptdriven")
        .join("runtime-client");
    write_fake_runtime_client(&current_pkg, "3.0.0");
    assert!(find_managed_runtime_client(&env).is_none());
}

#[test]
fn run_try_ext_rejects_retired_app_map_operands_before_spawning_bridge() {
    let tmp = tempdir().unwrap();
    let env = BTreeMap::new();
    let ext = TryOptionsExt::default();
    assert_eq!(
        run_try_ext(tmp.path(), &["app-map.json".to_string()], &ext, &env),
        2
    );
    assert_eq!(
        run_try_ext(tmp.path(), &["app/app-map.json".to_string()], &ext, &env),
        2
    );
    assert_eq!(
        run_try_ext(tmp.path(), &["./APP-MAP.JSON".to_string()], &ext, &env),
        2
    );
}

#[cfg(unix)]
#[test]
fn check_uses_an_extra_descriptor_and_ignores_fixture_projects() {
    use pdd_runtime::bridge::{run_check, CheckOptions};
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let client = root.join("client");
    write_fake_runtime_client(&client, "2.2.0");
    let runner = root.join("probe.mjs");
    fs::write(&runner,r#"import fs from 'node:fs';
const fd=Number(process.env.PDD_RUNTIME_PAYLOAD_FD);
if (!(fd > 2) || process.env.PDD_RUNTIME_PAYLOAD_STDIN) process.exit(41);
const payload=JSON.parse(fs.readFileSync(fd,'utf8'));
const files=Object.keys(payload.compiled_scenarios);
if (!files.some(p=>p.endsWith('/tests/main.json')) || files.some(p=>p.includes('/fixtures/'))) process.exit(42);
"#).unwrap();
    for (prefix, name) in [("", "main"), ("test/fixtures/nested/", "demo")] {
        for (path,text) in [(format!("user_stories/{name}.md"),"# Story\n\n## Acceptance criteria\n\n1. **ok** Return red.\n".into()),(format!("prompts/{name}.prompt.md"),"# Echo\n\n### `echo`\n\nReturn red.\n".into()),(format!("tests/{name}.json"),serde_json::json!({"entry_path":format!("{prefix}prompts/{name}.prompt.md"),"steps":[{"id":"red","op":"echo","input":{},"checks":{"ok":[["result","/label","=","red"]]}}]}).to_string())]{
            let path=root.join(prefix).join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path,text).unwrap();
        }
    }
    for args in [["init", "-q"], ["add", "."]] {
        assert!(std::process::Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }
    let env = BTreeMap::from([
        (
            RUNTIME_CLIENT_PATH_ENV.to_string(),
            client.display().to_string(),
        ),
        (
            RUNTIME_RUNNER_PATH_ENV.to_string(),
            runner.display().to_string(),
        ),
    ]);
    assert_eq!(run_check(root, &[], &CheckOptions::default(), &env), 0);
}

#[cfg(unix)]
#[test]
fn daily_worker_rechecks_the_active_client_and_validates_the_download() {
    let dir = tempdir().unwrap();
    let base = dir.path();
    let npm = base.join("npm");
    let package = base.join("current/node_modules/@promptdriven/runtime-client");
    let env = BTreeMap::from([
        (RUNTIME_CLIENT_HOME_ENV.into(), base.display().to_string()),
        ("PDD_NPM_BIN".into(), npm.display().to_string()),
        ("PATH".into(), "/usr/bin:/bin".into()),
    ]);
    write_executable(
        &npm,
        r#"#!/bin/sh
set -eu
cd "$PDD_RUNTIME_CLIENT_HOME"
if [ "$1" = view ]; then
  if [ -f concurrent ]; then cp concurrent current/node_modules/@promptdriven/runtime-client/package.json; fi
  echo '["2.10.0"]'
  exit 0
fi
touch attempted
while [ "$1" != --prefix ]; do shift; done
cp -R current/node_modules "$2/"
cp download "$2/node_modules/@promptdriven/runtime-client/package.json"
"#,
    );
    let manifest = |version: &str| {
        serde_json::json!({
            "name": "@promptdriven/runtime-client", "version": version
        })
        .to_string()
    };
    write_fake_runtime_client(&package, "2.2.0");
    for bad in ["2.1.9", "2.2.0", "2.10.0-rc.1", "3.0.0", "invalid"] {
        fs::write(base.join("download"), manifest(bad)).unwrap();
        pdd_runtime::manager::run_npm_check(&env, None, None);
        fs::remove_file(base.join("attempted")).unwrap();
        assert_eq!(find_managed_runtime_client(&env).unwrap().version, "2.2.0");
    }
    fs::write(base.join("concurrent"), manifest("2.11.0")).unwrap();
    pdd_runtime::manager::run_npm_check(&env, None, None);
    assert!(!base.join("attempted").exists());
    assert_eq!(find_managed_runtime_client(&env).unwrap().version, "2.11.0");
}

#[cfg(unix)]
#[test]
fn bridge_attaches_arch_graph_for_hosted_check_and_try_and_skips_dry_runs() {
    use pdd_runtime::bridge::{run_check, run_try, CheckOptions, TryOptions};
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let client = root.join("client");
    write_fake_runtime_client(&client, "2.5.0");
    let log = tmp.path().join("payloads.jsonl");
    let runner = root.join("probe.mjs");
    fs::write(
        &runner,
        format!(
            r#"import fs from 'node:fs';
const sub = process.argv[2];
const fd = process.env.PDD_RUNTIME_PAYLOAD_FD ? Number(process.env.PDD_RUNTIME_PAYLOAD_FD) : null;
const raw = fd !== null ? fs.readFileSync(fd, 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD_FILE ? fs.readFileSync(process.env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD || '{{}}';
const payload = JSON.parse(raw);
fs.appendFileSync({log:?}, JSON.stringify({{ sub, arch_graph_path: payload.arch_graph_path ?? null, has_key: Object.hasOwn(payload, 'arch_graph_path') }}) + '\n');
"#
        ),
    )
    .unwrap();
    fs::create_dir_all(root.join("prompts")).unwrap();
    fs::write(root.join("prompts/app.prompt.md"), "# App\n\nRuns.\n").unwrap();
    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::write(
        root.join("contracts/world.md"),
        "# World\n\n| Key | Writer |\n|---|---|\n| `orders` | `prompts/app.prompt.md` |\n",
    )
    .unwrap();
    fs::create_dir_all(root.join("product")).unwrap();
    fs::write(
        root.join("product/plan.md"),
        "# Plan\n\n## Boundaries\n\n| From | To | What crosses | Contract |\n|---|---|---|---|\n| caller | app | req | [World](../contracts/world.md#orders) |\n",
    )
    .unwrap();
    assert!(std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let env = BTreeMap::from([
        (
            RUNTIME_CLIENT_PATH_ENV.to_string(),
            client.display().to_string(),
        ),
        (
            RUNTIME_RUNNER_PATH_ENV.to_string(),
            runner.display().to_string(),
        ),
    ]);

    // Dry-run and stop flags must NOT create .pdd/arch-graph.json or emit arch_graph_path.
    assert_eq!(
        run_check(
            root,
            &[],
            &CheckOptions {
                files: true,
                ..CheckOptions::default()
            },
            &env,
        ),
        0
    );
    assert_eq!(
        run_check(
            root,
            &[],
            &CheckOptions {
                read: Some(None),
                ..CheckOptions::default()
            },
            &env,
        ),
        0
    );
    assert_eq!(
        run_try(
            root,
            &[],
            &TryOptions {
                stop: true,
                ..TryOptions::default()
            },
            &env,
        ),
        0
    );
    assert!(!root.join(".pdd/arch-graph.json").exists());

    // Hosted check and try attach .pdd/arch-graph.json and keep it normalized & gitignored.
    assert_eq!(run_check(root, &[], &CheckOptions::default(), &env), 0);
    assert!(root.join(".pdd/arch-graph.json").is_file());
    let doc: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(root.join(".pdd/arch-graph.json")).unwrap())
            .unwrap();
    assert_eq!(doc["schema_version"], "pdd.arch-graph.v1");
    assert_eq!(doc["world_writers"].as_array().unwrap().len(), 1);
    assert_eq!(doc["boundaries"][0]["contract"], "contracts/world.md");
    assert!(doc["boundaries"][0].get("contracts").is_none());

    assert_eq!(
        run_try(
            root,
            &["prompts/app.prompt.md".to_string()],
            &TryOptions::default(),
            &env,
        ),
        0
    );

    let lines: Vec<serde_json::Value> = fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 5);
    assert_eq!(lines[0]["has_key"], false);
    assert_eq!(lines[1]["has_key"], false);
    assert_eq!(lines[2]["has_key"], false);
    assert_eq!(lines[3]["arch_graph_path"], ".pdd/arch-graph.json");
    assert_eq!(lines[4]["arch_graph_path"], ".pdd/arch-graph.json");
}

#[test]
fn indexed_fixture_refusal_stops_selected_checks_before_runner() {
    use pdd_runtime::bridge::{run_check, CheckOptions};
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    assert!(std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let client = root.join("client");
    write_fake_runtime_client(&client, "2.2.0");
    let runner = root.join("probe.mjs");
    fs::write(&runner, "process.exit(42);").unwrap();
    let env = BTreeMap::from([
        (
            RUNTIME_CLIENT_PATH_ENV.to_string(),
            client.display().to_string(),
        ),
        (
            RUNTIME_RUNNER_PATH_ENV.to_string(),
            runner.display().to_string(),
        ),
    ]);
    let story: serde_json::Value =
        serde_json::from_str(include_str!("../../../test/runtime/indexed-fixture.json")).unwrap();
    for dir in ["tests", "prompts", "user_stories"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::write(
        root.join("prompts/worker.prompt.md"),
        "# Worker\n\n### `run`\n\nRead the clock.\n",
    )
    .unwrap();
    for (name, index) in [("bad", 0), ("good", 3)] {
        let input = &story["steps"][index]["input"];
        fs::write(
            root.join(format!("tests/{name}.json")),
            input["doc"].to_string(),
        )
        .unwrap();
        fs::write(
            root.join(format!("user_stories/{name}.md")),
            input["storySource"].as_str().unwrap(),
        )
        .unwrap();
    }
    let preview = CheckOptions {
        files: true,
        ..Default::default()
    };
    assert_eq!(run_check(root, &["good".into()], &preview, &env), 42);
    assert_eq!(run_check(root, &["bad".into()], &preview, &env), 4);
    assert_eq!(
        run_check(
            root,
            &["bad".into()],
            &CheckOptions {
                steps: vec!["read".into()],
                ..Default::default()
            },
            &env
        ),
        4
    );
}

#[test]
fn client_narrowed_and_unpaired_lf_checks_do_not_refuse_in_bridge() {
    use pdd_runtime::bridge::{
        run_check, run_check_ext, CheckOptions, CheckOptionsExt, LiveLocalOptions,
    };
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    assert!(std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let client = root.join("client");
    write_fake_runtime_client(&client, "2.2.0");
    let runner = root.join("probe.mjs");
    fs::write(&runner, "process.exit(42);").unwrap();
    let env = BTreeMap::from([
        (
            RUNTIME_CLIENT_PATH_ENV.to_string(),
            client.display().to_string(),
        ),
        (
            RUNTIME_RUNNER_PATH_ENV.to_string(),
            runner.display().to_string(),
        ),
    ]);
    let story: serde_json::Value =
        serde_json::from_str(include_str!("../../../test/runtime/indexed-fixture.json")).unwrap();
    for dir in ["tests", "prompts", "user_stories"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::write(
        root.join("prompts/worker.prompt.md"),
        "# Worker\n\n### `run`\n\nRead the clock.\n",
    )
    .unwrap();
    for (name, index) in [("bad", 0), ("good", 3)] {
        let input = &story["steps"][index]["input"];
        fs::write(
            root.join(format!("tests/{name}.json")),
            input["doc"].to_string(),
        )
        .unwrap();
        fs::write(
            root.join(format!("user_stories/{name}.md")),
            input["storySource"].as_str().unwrap(),
        )
        .unwrap();
    }

    // P1-1: Client-narrowed runs (--affected or multi-Story --lf) combined with --files
    // or --live-local must delegate to the client rather than refusing unselected bindings.
    let affected_files = CheckOptions {
        files: true,
        affected: true,
        ..Default::default()
    };
    assert_eq!(run_check(root, &[], &affected_files, &env), 42);

    let multi_story_lf_files = CheckOptions {
        files: true,
        last_failed: true,
        ..Default::default()
    };
    assert_eq!(run_check(root, &[], &multi_story_lf_files, &env), 42);

    let live_local_affected = CheckOptionsExt {
        base: CheckOptions {
            affected: true,
            ..Default::default()
        },
        live_local: LiveLocalOptions {
            enabled: true,
            ..Default::default()
        },
        ..Default::default()
    };
    assert_eq!(run_check_ext(root, &[], &live_local_affected, &env), 42);

    let live_local_multi_lf = CheckOptionsExt {
        base: CheckOptions {
            last_failed: true,
            ..Default::default()
        },
        live_local: LiveLocalOptions {
            enabled: true,
            ..Default::default()
        },
        ..Default::default()
    };
    assert_eq!(run_check_ext(root, &[], &live_local_multi_lf, &env), 42);

    // Non-narrowed --live-local on the broken Story still refuses before delegation.
    let live_local_direct = CheckOptionsExt {
        base: CheckOptions::default(),
        live_local: LiveLocalOptions {
            enabled: true,
            ..Default::default()
        },
        ..Default::default()
    };
    assert_eq!(
        run_check_ext(root, &["bad".into()], &live_local_direct, &env),
        4
    );

    // Single-Story --lf (with Some(story_path)) still refuses before delegation.
    let single_story_lf = CheckOptions {
        last_failed: true,
        ..Default::default()
    };
    assert_eq!(run_check(root, &["bad".into()], &single_story_lf, &env), 4);

    // P1-4: Two unrelated orphan tests with story_path() == None must NOT be treated
    // as a single Story under --lf (None == None).
    let orphan_tmp = tempdir().unwrap();
    let orphan_root = orphan_tmp.path();
    assert!(std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(orphan_root)
        .status()
        .unwrap()
        .success());
    for dir in ["tests", "prompts"] {
        fs::create_dir_all(orphan_root.join(dir)).unwrap();
    }
    fs::write(
        orphan_root.join("prompts/worker.prompt.md"),
        "# Worker\n\n### `run`\n\nRead the clock.\n",
    )
    .unwrap();
    fs::write(
        orphan_root.join("tests/orphan_bad.json"),
        story["steps"][0]["input"]["doc"].to_string(),
    )
    .unwrap();
    fs::write(
        orphan_root.join("tests/orphan_good.json"),
        story["steps"][3]["input"]["doc"].to_string(),
    )
    .unwrap();
    assert_eq!(
        run_check(orphan_root, &[], &single_story_lf, &env),
        42,
        "two unpaired tests (story_path == None) must not count as one Story under --lf"
    );
}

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

#[test]
fn files_mode_scopes_story_plan_to_selected_tests_without_opening_unrelated_tests_or_prompts() {
    use pdd_runtime::bridge::{run_check, CheckOptions};

    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let client = root.join("client");
    write_fake_runtime_client(&client, "2.6.0");
    let capture = tmp.path().join("payload.json");
    let runner = tmp.path().join("probe.mjs");
    fs::write(
        &runner,
        format!(
            r#"import fs from 'node:fs';
const fd = process.env.PDD_RUNTIME_PAYLOAD_FD ? Number(process.env.PDD_RUNTIME_PAYLOAD_FD) : null;
const raw = fd !== null ? fs.readFileSync(fd, 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD_FILE ? fs.readFileSync(process.env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD || '{{}}';
fs.writeFileSync({capture:?}, raw);
"#
        ),
    )
    .unwrap();

    for (rel, content) in [
        (
            "contracts/domain.md",
            "# Domain\n\n## AlphaItem\n\n- `label: text`\n",
        ),
        (
            "contracts/other.md",
            "# Other\n\n## BetaItem\n\n- `label: text`\n",
        ),
        (
            "contracts/alpha-seed.json",
            r#"{"alpha_ready": true}"#,
        ),
        (
            "prompts/shared.prompt.md",
            "# Shared helper\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `tag` | `{}` | `{ label: text }` |\n\n### `tag`\n\nReturn `\"alpha\"`.\n",
        ),
        (
            "prompts/alpha.prompt.md",
            "# Alpha\n\nUses [Shared](shared.prompt.md) and [Domain](../contracts/domain.md#alphaitem).\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | `{}` | `{ label: text }` | `shared.tag` |\n\n### `run`\n\nReturn the shared tag.\n",
        ),
        (
            "prompts/beta.prompt.md",
            "# Beta\n\nUses [Other](../contracts/other.md#betaitem).\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ label: text }` |\n\n### `run`\n\nReturn `\"beta\"`.\n",
        ),
        (
            "prompts/gamma.prompt.md",
            "# Gamma\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ label: text }` |\n\n### `run`\n\nReturn `\"gamma\"`.\n",
        ),
        (
            "user_stories/alpha.md",
            "# Alpha\n\nAs a user, I want alpha.\n\n## Acceptance criteria\n\n1. **alpha-ok** Return alpha.\n",
        ),
        (
            "user_stories/beta.md",
            "# Beta\n\nAs a user, I want beta.\n\n## Acceptance criteria\n\n1. **beta-ok** Return beta.\n",
        ),
        (
            "user_stories/gamma.md",
            "# Gamma\n\nAs a user, I want gamma.\n\n## Acceptance criteria\n\n1. **gamma-ok** Return gamma.\n",
        ),
        (
            "tests/alpha.json",
            &serde_json::json!({
                "entry_path": "prompts/alpha.prompt.md",
                "initial_world": {"$seed": "contracts/alpha-seed.json"},
                "steps": [{
                    "id": "s1",
                    "op": "run",
                    "input": {},
                    "checks": {"alpha-ok": [["result", "/label", "=", "alpha"]]}
                }]
            })
            .to_string(),
        ),
        (
            "tests/beta.json",
            &serde_json::json!({
                "entry_path": "prompts/beta.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "run",
                    "input": {},
                    "checks": {"beta-ok": [["result", "/label", "=", "beta"]]}
                }]
            })
            .to_string(),
        ),
        (
            "tests/gamma.json",
            &serde_json::json!({
                "entry_path": "prompts/gamma.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "run",
                    "input": {},
                    "checks": {"gamma-ok": [["result", "/label", "=", "gamma"]]}
                }]
            })
            .to_string(),
        ),
        // Fixture subproject to verify bare `--files` still excludes nested fixtures.
        (
            "test/fixtures/nested/prompts/demo.prompt.md",
            "# Demo\n\n### `run`\n\nReturn ok.\n",
        ),
        (
            "test/fixtures/nested/user_stories/demo.md",
            "# Demo\n\n## Acceptance criteria\n\n1. **demo-ok** Return ok.\n",
        ),
        (
            "test/fixtures/nested/tests/demo.json",
            &serde_json::json!({
                "entry_path": "test/fixtures/nested/prompts/demo.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "run",
                    "input": {},
                    "checks": {"demo-ok": [["result", "/label", "=", "ok"]]}
                }]
            })
            .to_string(),
        ),
    ] {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, content).unwrap();
    }
    for args in [
        &["init", "-q"][..],
        &["add", "."][..],
        &[
            "-c",
            "user.email=t@example.invalid",
            "-c",
            "user.name=t",
            "commit",
            "-qm",
            "init",
        ][..],
    ] {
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
    let files_opts = CheckOptions {
        files: true,
        ..Default::default()
    };
    let read_payload = || -> serde_json::Value {
        serde_json::from_str(&fs::read_to_string(&capture).unwrap()).unwrap()
    };

    // 1. Selecting only `alpha` (by Story name or scenario path) must plan ONLY `alpha`
    // and never compile or count unselected `beta` or `gamma` tests/Stories/prompts.
    for target in ["alpha", "tests/alpha.json"] {
        assert_eq!(run_check(root, &[target.to_string()], &files_opts, &env), 0);
        let payload = read_payload();
        let compiled_keys: Vec<String> = payload["compiled_scenarios"]
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect();
        let line_count_keys: Vec<String> = payload["authored_line_counts"]
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect();
        let criterion_vals: Vec<String> = payload["criterion_names"]
            .as_object()
            .unwrap()
            .values()
            .filter_map(|v| v.as_str().map(String::from))
            .collect();

        assert_eq!(
            line_count_keys,
            vec!["tests/alpha.json".to_string()],
            "{target}: authored_line_counts must contain ONLY tests/alpha.json, got {line_count_keys:?}"
        );
        assert!(
            compiled_keys
                .iter()
                .any(|k| k.replace('\\', "/").ends_with("/tests/alpha.json")),
            "{target}: compiled_scenarios missing tests/alpha.json: {compiled_keys:?}"
        );
        assert!(
            !compiled_keys
                .iter()
                .any(|k| k.contains("beta") || k.contains("gamma")),
            "{target}: compiled_scenarios must NOT contain unselected beta/gamma: {compiled_keys:?}"
        );
        assert!(
            criterion_vals.iter().any(|v| v == "alpha-ok")
                && !criterion_vals
                    .iter()
                    .any(|v| v == "beta-ok" || v == "gamma-ok"),
            "{target}: criterion_names must contain ONLY alpha-ok, got {criterion_vals:?}"
        );
        // Selected scenario still retains its `$seed` dependency in the compiled document.
        let alpha_compiled = payload["compiled_scenarios"]
            .as_object()
            .unwrap()
            .iter()
            .find(|(k, _)| k.replace('\\', "/").ends_with("/tests/alpha.json"))
            .unwrap()
            .1
            .as_str()
            .unwrap();
        assert!(
            alpha_compiled.contains("contracts/alpha-seed.json"),
            "alpha compiled document must retain seed reference: {alpha_compiled}"
        );
    }

    // 2. Mechanical proof: make unselected `tests/beta.json` and `prompts/beta.prompt.md`
    // unreadable (0o000 on Unix) and also verify poisoned JSON / malformed frontmatter on all
    // platforms never affects selecting `alpha`.
    let beta_test = root.join("tests/beta.json");
    let beta_prompt = root.join("prompts/beta.prompt.md");
    let orig_beta_test = fs::read_to_string(&beta_test).unwrap();
    let orig_beta_prompt = fs::read_to_string(&beta_prompt).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&beta_test, fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(&beta_prompt, fs::Permissions::from_mode(0o000)).unwrap();
        let res = run_check(root, &["tests/alpha.json".to_string()], &files_opts, &env);
        let _ = fs::set_permissions(&beta_test, fs::Permissions::from_mode(0o644));
        let _ = fs::set_permissions(&beta_prompt, fs::Permissions::from_mode(0o644));
        assert_eq!(res, 0);
        let payload = read_payload();
        let line_count_keys: Vec<&str> = payload["authored_line_counts"]
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .collect();
        assert_eq!(line_count_keys, vec!["tests/alpha.json"]);
    }
    fs::write(&beta_test, "{not valid json").unwrap();
    fs::write(&beta_prompt, "---\ninvalid_key: oops\n---\n# Broken\n").unwrap();
    let poisoned_res = run_check(root, &["tests/alpha.json".to_string()], &files_opts, &env);
    fs::write(&beta_test, orig_beta_test).unwrap();
    fs::write(&beta_prompt, orig_beta_prompt).unwrap();
    assert_eq!(poisoned_res, 0);
    let payload = read_payload();
    let line_count_keys: Vec<&str> = payload["authored_line_counts"]
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    assert_eq!(line_count_keys, vec!["tests/alpha.json"]);

    // 3. Selecting multiple targets (`alpha` and `beta`) plans BOTH while skipping `gamma`.
    assert_eq!(
        run_check(
            root,
            &["alpha".to_string(), "beta".to_string()],
            &files_opts,
            &env
        ),
        0
    );
    let payload = read_payload();
    let mut line_count_keys: Vec<String> = payload["authored_line_counts"]
        .as_object()
        .unwrap()
        .keys()
        .cloned()
        .collect();
    line_count_keys.sort();
    assert_eq!(
        line_count_keys,
        vec![
            "tests/alpha.json".to_string(),
            "tests/beta.json".to_string()
        ]
    );
    assert!(!payload["compiled_scenarios"]
        .as_object()
        .unwrap()
        .keys()
        .any(|k| k.contains("gamma")));

    // 4. Bare `--files` (no targets) plans all non-fixture tests and still excludes fixtures.
    assert_eq!(run_check(root, &[], &files_opts, &env), 0);
    let payload = read_payload();
    let mut line_count_keys: Vec<String> = payload["authored_line_counts"]
        .as_object()
        .unwrap()
        .keys()
        .cloned()
        .collect();
    line_count_keys.sort();
    assert_eq!(
        line_count_keys,
        vec![
            "tests/alpha.json".to_string(),
            "tests/beta.json".to_string(),
            "tests/gamma.json".to_string(),
        ]
    );
    assert!(!payload["compiled_scenarios"]
        .as_object()
        .unwrap()
        .keys()
        .any(|k| k.replace('\\', "/").contains("/fixtures/")));

    // 5. Explicit fixture subproject selection plans ONLY the selected fixture test
    // without opening or compiling unrelated root tests.
    assert_eq!(
        run_check(
            root,
            &["test/fixtures/nested/tests/demo.json".to_string()],
            &files_opts,
            &env
        ),
        0
    );
    let payload = read_payload();
    let fixture_keys: Vec<&str> = payload["authored_line_counts"]
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    assert_eq!(fixture_keys, vec!["test/fixtures/nested/tests/demo.json"]);
}

#[test]
fn files_mode_preserves_same_story_siblings_nested_layouts_and_client_narrowed_guardrails() {
    use pdd_runtime::bridge::{run_check, CheckOptions};

    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let client = root.join("client");
    write_fake_runtime_client(&client, "2.6.0");
    let capture = tmp.path().join("payload.json");
    let runner = tmp.path().join("probe.mjs");
    fs::write(
        &runner,
        format!(
            r#"import fs from 'node:fs';
const fd = process.env.PDD_RUNTIME_PAYLOAD_FD ? Number(process.env.PDD_RUNTIME_PAYLOAD_FD) : null;
const raw = fd !== null ? fs.readFileSync(fd, 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD_FILE ? fs.readFileSync(process.env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8')
  : process.env.PDD_RUNTIME_PAYLOAD || '{{}}';
fs.writeFileSync({capture:?}, raw);
"#
        ),
    )
    .unwrap();

    let indexed: serde_json::Value =
        serde_json::from_str(include_str!("../../../test/runtime/indexed-fixture.json")).unwrap();
    let broken_binding_doc = indexed["steps"][0]["input"]["doc"].to_string();
    let broken_binding_story = indexed["steps"][0]["input"]["storySource"]
        .as_str()
        .unwrap()
        .to_string();

    for (rel, content) in [
        // Split Story with two sibling scenario files
        (
            "prompts/split.prompt.md",
            "# Split\n\n### `run`\n\nReturn part.\n",
        ),
        (
            "user_stories/split.md",
            "# Split\n\nAs a user, I want split coverage.\n\n## Acceptance criteria\n\n1. **part-a** Return a.\n2. **part-b** Return b.\n",
        ),
        (
            "tests/split.a.json",
            &serde_json::json!({
                "entry_path": "prompts/split.prompt.md",
                "steps": [{"id": "sa", "op": "run", "input": {}, "checks": {"part-a": [["result", "/part", "=", "a"]]}}]
            })
            .to_string(),
        ),
        (
            "tests/split.b.json",
            &serde_json::json!({
                "entry_path": "prompts/split.prompt.md",
                "steps": [{"id": "sb", "op": "run", "input": {}, "checks": {"part-b": [["result", "/part", "=", "b"]]}}]
            })
            .to_string(),
        ),
        // Journey Story under user_stories/journeys/
        (
            "prompts/checkout.prompt.md",
            "# Checkout\n\n### `run`\n\nComplete checkout.\n",
        ),
        (
            "user_stories/journeys/checkout.md",
            "# Checkout journey\n\nAs a shopper, I want to check out.\n\n## Acceptance criteria\n\n1. **checkout-ok** Checkout completes.\n",
        ),
        (
            "tests/checkout.json",
            &serde_json::json!({
                "entry_path": "prompts/checkout.prompt.md",
                "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"checkout-ok": [["result", "/ok", "=", true]]}}]
            })
            .to_string(),
        ),
        // Nested multi-service layout
        (
            "contracts/money.md",
            "# Money\n\n- `cents: int`\n",
        ),
        (
            "services/py-billing/prompts/bill.prompt.md",
            "# Billing\n\nUses [Money](../../../contracts/money.md).\n\n### `charge`\n\nCharge amount.\n",
        ),
        (
            "services/py-billing/user_stories/bill.md",
            "# Billing\n\n## Acceptance criteria\n\n1. **bill-ok** Charge succeeds.\n",
        ),
        (
            "services/py-billing/tests/bill.json",
            &serde_json::json!({
                "entry_path": "services/py-billing/prompts/bill.prompt.md",
                "steps": [{"id": "s1", "op": "charge", "input": {}, "checks": {"bill-ok": [["result", "/ok", "=", true]]}}]
            })
            .to_string(),
        ),
        (
            "services/ts-shipping/prompts/ship.prompt.md",
            "# Shipping\n\n### `dispatch`\n\nDispatch parcel.\n",
        ),
        (
            "services/ts-shipping/user_stories/ship.md",
            "# Shipping\n\n## Acceptance criteria\n\n1. **ship-ok** Parcel ships.\n",
        ),
        (
            "services/ts-shipping/tests/ship.json",
            &serde_json::json!({
                "entry_path": "services/ts-shipping/prompts/ship.prompt.md",
                "steps": [{"id": "s1", "op": "dispatch", "input": {}, "checks": {"ship-ok": [["result", "/ok", "=", true]]}}]
            })
            .to_string(),
        ),
        // Unrelated non-journey Story with missing call_index (invalid-simulation-binding)
        (
            "prompts/worker.prompt.md",
            "# Worker\n\n### `run`\n\nRead clock.\n",
        ),
        ("user_stories/bad_worker.md", broken_binding_story.as_str()),
        ("tests/bad_worker.json", broken_binding_doc.as_str()),
    ] {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, content).unwrap();
    }
    for args in [
        &["init", "-q"][..],
        &["add", "."][..],
        &[
            "-c",
            "user.email=t@example.invalid",
            "-c",
            "user.name=t",
            "commit",
            "-qm",
            "init",
        ][..],
    ] {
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
    let read_line_keys = || -> Vec<String> {
        let payload: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&capture).unwrap()).unwrap();
        let mut keys: Vec<String> = payload["authored_line_counts"]
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect();
        keys.sort();
        keys
    };

    // 1. Same-Story sibling dependency safety: selecting `tests/split.a.json` includes
    // its same-Story sibling `tests/split.b.json` for coverage while excluding every
    // unrelated Story (checkout, bill, ship, bad_worker).
    let files_opts = CheckOptions {
        files: true,
        ..Default::default()
    };
    assert_eq!(
        run_check(root, &["tests/split.a.json".to_string()], &files_opts, &env),
        0
    );
    assert_eq!(
        read_line_keys(),
        vec![
            "tests/split.a.json".to_string(),
            "tests/split.b.json".to_string(),
        ]
    );

    // 2. Nested directory & subdirectory cwd: selecting `services/py-billing` from repo root
    // OR `tests/bill.json` from `services/py-billing` plans ONLY `services/py-billing/tests/bill.json`.
    assert_eq!(
        run_check(
            root,
            &["services/py-billing".to_string()],
            &files_opts,
            &env
        ),
        0
    );
    assert_eq!(
        read_line_keys(),
        vec!["services/py-billing/tests/bill.json".to_string()]
    );
    assert_eq!(
        run_check(
            &root.join("services/py-billing"),
            &["tests/bill.json".to_string()],
            &files_opts,
            &env
        ),
        0
    );
    assert_eq!(
        read_line_keys(),
        vec!["services/py-billing/tests/bill.json".to_string()]
    );

    // 3. Guardrail: `--journeys --files` and `--journeys checkout --files` are client-narrowed.
    // They must NOT trigger false refused_binding from unrelated non-journey `tests/bad_worker.json`,
    // and they must keep full planning so the runtime client has compiled journey scenarios.
    for journeys in [Some(None), Some(Some("checkout".to_string()))] {
        let j_opts = CheckOptions {
            files: true,
            journeys,
            ..Default::default()
        };
        assert_eq!(
            run_check(root, &[], &j_opts, &env),
            0,
            "journeys --files must delegate with full planning instead of falsely refusing unrelated bad_worker"
        );
        let keys = read_line_keys();
        assert!(
            keys.contains(&"tests/checkout.json".to_string())
                && keys.contains(&"tests/split.a.json".to_string())
                && keys.contains(&"services/py-billing/tests/bill.json".to_string()),
            "journeys --files must retain full planning set: {keys:?}"
        );
    }

    // 4. Guardrail: `--affected --files` (client-narrowed) keeps full planning and does not refuse
    // unrelated `tests/bad_worker.json`.
    let aff_opts = CheckOptions {
        files: true,
        affected: true,
        ..Default::default()
    };
    assert_eq!(run_check(root, &[], &aff_opts, &env), 0);
    let keys = read_line_keys();
    assert!(
        keys.contains(&"tests/checkout.json".to_string())
            && keys.contains(&"tests/split.a.json".to_string()),
        "--affected --files must retain full planning set: {keys:?}"
    );

    // 5. Guardrail: conflicting `--files` mode mixes (`--read`, `--retry`, `--explain-bindings`,
    // `--lf` even on a single broken Story) delegate to the runtime client (exit 0 from probe,
    // which in production exits 2 `invalid_flags`) instead of falsely short-circuiting with
    // exit 4 `invalid-simulation-binding`.
    for (words, opts) in [
        (
            vec![],
            CheckOptions {
                files: true,
                explain_bindings: true,
                ..Default::default()
            },
        ),
        (
            vec![],
            CheckOptions {
                files: true,
                read: Some(None),
                ..Default::default()
            },
        ),
        (
            vec![],
            CheckOptions {
                files: true,
                retry: Some("20261220-100000-ab12".to_string()),
                ..Default::default()
            },
        ),
        (
            vec!["bad_worker".to_string()],
            CheckOptions {
                files: true,
                last_failed: true,
                ..Default::default()
            },
        ),
    ] {
        assert_eq!(
            run_check(root, &words, &opts, &env),
            0,
            "conflicting --files mode mix must delegate instead of refusing with exit 4: {opts:?}"
        );
    }
}

// Prompt: prompts/cli/runtime-seam.prompt.md

//! Embedded `runtime-jit/` runners materialized atomically for standalone `pdd` binaries
//! (e.g. `/usr/local/bin/pdd` or Homebrew) that have no sibling `runtime-jit/` directory.

use crate::client::auth::sha256_hex;
use crate::manager::managed_runtime_client_base;
use pdd_core::discovery::discover_project;
use pdd_core::scenario::{compile_scenario_text, needs_scenario_compile};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use uuid::Uuid;

pub const RUNNER_BRIDGE: &str = "bridge.mjs";
pub const RUNNER_CACHE: &str = "cache.mjs";
pub const RUNNER_MODULE_HOST: &str = "module-host.mjs";
pub const RUNNER_OPERATIONS: &str = "operations.mjs";
pub const RUNNER_RUNTIME_RUNNER: &str = "runtime-runner.mjs";
pub const RUNNER_SIM_AST_VM: &str = "sim-ast-vm.py";
pub const RUNNER_TRY_DOORS: &str = "try-doors.mjs";

const COMPLETE_MARKER: &str = ".complete";

struct EmbeddedRunner {
    name: &'static str,
    contents: &'static str,
    executable: bool,
}

const EMBEDDED_RUNNERS: &[EmbeddedRunner] = &[
    EmbeddedRunner {
        name: RUNNER_BRIDGE,
        contents: include_str!("../../../runtime-jit/bridge.mjs"),
        executable: true,
    },
    EmbeddedRunner {
        name: RUNNER_CACHE,
        contents: include_str!("../../../runtime-jit/cache.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_MODULE_HOST,
        contents: include_str!("../../../runtime-jit/module-host.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_OPERATIONS,
        contents: include_str!("../../../runtime-jit/operations.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_RUNTIME_RUNNER,
        contents: include_str!("../../../runtime-jit/runtime-runner.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_SIM_AST_VM,
        contents: include_str!("../../../runtime-jit/sim-ast-vm.py"),
        executable: true,
    },
    EmbeddedRunner {
        name: RUNNER_TRY_DOORS,
        contents: include_str!("../../../runtime-jit/try-doors.mjs"),
        executable: false,
    },
];

/// Deterministic SHA-256 hex digest of all embedded `runtime-jit/` runner files.
pub fn embedded_runners_digest() -> &'static str {
    static DIGEST: OnceLock<String> = OnceLock::new();
    DIGEST.get_or_init(|| {
        let mut buf = Vec::new();
        for runner in EMBEDDED_RUNNERS {
            buf.extend_from_slice(runner.name.as_bytes());
            buf.push(0);
            buf.extend_from_slice(runner.contents.len().to_string().as_bytes());
            buf.push(0);
            buf.extend_from_slice(runner.contents.as_bytes());
            buf.push(0);
        }
        sha256_hex(&buf)
    })
}

fn is_regular_non_symlink(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return None;
    }
    Some(meta.len())
}

fn is_dir_non_symlink(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| !m.file_type().is_symlink() && m.file_type().is_dir())
        .unwrap_or(false)
}

fn is_materialized_complete(dir: &Path, digest: &str) -> bool {
    if !is_dir_non_symlink(dir) {
        return false;
    }
    let marker = dir.join(COMPLETE_MARKER);
    if is_regular_non_symlink(&marker).is_none() {
        return false;
    }
    let Ok(marker_text) = fs::read_to_string(&marker) else {
        return false;
    };
    if marker_text.trim() != digest {
        return false;
    }
    EMBEDDED_RUNNERS
        .iter()
        .all(|r| is_regular_non_symlink(&dir.join(r.name)) == Some(r.contents.len() as u64))
}

#[cfg(unix)]
fn set_mode(path: &Path, mode: u32) {
    use std::os::unix::fs::PermissionsExt;
    let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
}

#[cfg(not(unix))]
fn set_mode(_path: &Path, _mode: u32) {}

fn materialize_into_parent(runners_parent: &Path, digest: &str) -> Result<PathBuf, String> {
    let target = runners_parent.join(digest);
    if is_materialized_complete(&target, digest) {
        return Ok(target);
    }

    fs::create_dir_all(runners_parent)
        .map_err(|e| format!("could not create runners directory: {e}"))?;
    set_mode(runners_parent, 0o700);

    let nonce: String = Uuid::new_v4()
        .simple()
        .to_string()
        .chars()
        .take(10)
        .collect();
    let staging = runners_parent.join(format!(".staging-{}-{nonce}", std::process::id()));
    fs::create_dir_all(&staging)
        .map_err(|e| format!("could not create runner staging directory: {e}"))?;
    set_mode(&staging, 0o700);

    for runner in EMBEDDED_RUNNERS {
        let dest = staging.join(runner.name);
        if let Err(err) = fs::write(&dest, runner.contents.as_bytes()) {
            let _ = fs::remove_dir_all(&staging);
            return Err(format!("could not write {}: {err}", runner.name));
        }
        set_mode(&dest, if runner.executable { 0o755 } else { 0o644 });
    }
    if let Err(err) = fs::write(staging.join(COMPLETE_MARKER), format!("{digest}\n")) {
        let _ = fs::remove_dir_all(&staging);
        return Err(format!("could not write runner completion marker: {err}"));
    }
    set_mode(&staging.join(COMPLETE_MARKER), 0o644);

    if fs::rename(&staging, &target).is_ok() {
        return Ok(target);
    }

    // Another concurrent pdd process may have materialized the exact same digest.
    if is_materialized_complete(&target, digest) {
        let _ = fs::remove_dir_all(&staging);
        return Ok(target);
    }

    // Replace a partial/corrupt directory left behind by an interrupted run.
    let stale = runners_parent.join(format!(".stale-{}-{nonce}", std::process::id()));
    if target.exists() && fs::rename(&target, &stale).is_ok() {
        let swapped = fs::rename(&staging, &target);
        let _ = fs::remove_dir_all(&stale);
        if swapped.is_ok() {
            return Ok(target);
        }
    }

    let _ = fs::remove_dir_all(&staging);
    if is_materialized_complete(&target, digest) {
        return Ok(target);
    }
    Err(format!(
        "could not atomically materialize runners into {}",
        target.display()
    ))
}

fn temp_runners_parent() -> PathBuf {
    #[cfg(unix)]
    let suffix = format!("pdd-runners-{}", unsafe { libc::geteuid() });
    #[cfg(not(unix))]
    let suffix = "pdd-runners".to_string();
    std::env::temp_dir().join(suffix)
}

/// Atomically materialize all embedded `runtime-jit/` files into
/// `<managed_base>/runners/<sha256>/`, falling back to a private user-owned temp directory
/// if HOME is unavailable or read-only.
pub fn materialize_embedded_runners(env: &BTreeMap<String, String>) -> Result<PathBuf, String> {
    let digest = embedded_runners_digest();
    if let Some(base) = managed_runtime_client_base(env) {
        if let Ok(dir) = materialize_into_parent(&base.join("runners"), digest) {
            return Ok(dir);
        }
    }
    materialize_into_parent(&temp_runners_parent(), digest)
}

/// Materialize the embedded runner set and return the full path to `name` (e.g. `"runtime-runner.mjs"`
/// or `"bridge.mjs"`).
pub fn materialize_embedded_runner(
    env: &BTreeMap<String, String>,
    name: &str,
) -> Result<PathBuf, String> {
    let dir = materialize_embedded_runners(env)?;
    let path = dir.join(name);
    if path.is_file() {
        Ok(path)
    } else {
        Err(format!(
            "embedded runner {} was not found after materialization",
            name
        ))
    }
}

/// Compile any Short-JSON scenarios under `root` into canonical v1 JSON strings keyed by
/// canonical absolute file path, for the read-only Node runner scenario overlay.
pub(crate) fn collect_compiled_scenarios_for_root(root: &Path) -> Map<String, Value> {
    let mut out = Map::new();
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let Ok(found) = discover_project(&real_root, false) else {
        return out;
    };
    for test in found.tests() {
        let ReadStatus::Ok(raw_bytes) =
            read_regular_bytes(&real_root, test.path(), DEFAULT_MAX_FILE_BYTES, false)
        else {
            continue;
        };
        let Ok(raw_text) = String::from_utf8(raw_bytes) else {
            continue;
        };
        let Ok(raw_doc) = serde_json::from_str::<Value>(&raw_text) else {
            continue;
        };
        // Only compile Short JSON (not already-canonical v1 scenarios) so authored
        // v1 scenarios preserve their exact criterion IDs (e.g. AC1/AC2).
        if raw_doc.get("schema_version").and_then(Value::as_str)
            == Some("prompt-runtime.program-scenario.v1")
            || !needs_scenario_compile(&raw_doc)
        {
            continue;
        }
        let story_source = test.story_path().and_then(|sp| {
            found.visible_set().contains(sp).then(|| {
                match read_regular_bytes(&real_root, sp, DEFAULT_MAX_FILE_BYTES, false) {
                    ReadStatus::Ok(b) => String::from_utf8(b).ok(),
                    _ => None,
                }
            })?
        });
        if let Ok(compiled) = compile_scenario_text(
            &raw_text,
            test.path(),
            test.story_path(),
            story_source.as_deref(),
        ) {
            if compiled.refusal().is_none() {
                let abs = real_root.join(test.path());
                out.insert(
                    abs.to_string_lossy().into_owned(),
                    Value::String(compiled.text().to_string()),
                );
            }
        }
    }
    out
}

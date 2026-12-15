// Prompt: prompts/cli/runtime-seam.prompt.md

//! Embedded `runtime-jit/` runners materialized atomically for standalone `pdd` binaries
//! (e.g. `/usr/local/bin/pdd` or Homebrew) that have no sibling `runtime-jit/` directory.

use crate::client::auth::sha256_hex;
use crate::manager::managed_runtime_client_base;
use pdd_core::discovery::discover_project;
use pdd_core::discovery::story_plan::{plan, PlanOptions};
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
    EmbeddedRunner {
        name: "hosted-context.mjs",
        contents: include_str!("../../../runtime-jit/hosted-context.mjs"),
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

/// Collect changed scenario documents for the managed client's in-memory source reader.
pub(crate) fn collect_compiled_scenarios_for_root(root: &Path) -> Map<String, Value> {
    scenario_overlay(root, false)
}

/// MCP must offer every named promise, including those still awaiting a check.
pub(crate) fn scenario_overlay(root: &Path, for_save: bool) -> Map<String, Value> {
    let root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let Ok(found) = discover_project(&root, false) else {
        return Map::new();
    };
    let selected: Vec<_> = found.tests().iter().collect();
    let plan = plan(
        &found,
        &selected,
        PlanOptions {
            include_documents: true,
            explicit_file: false,
        },
    );
    let mut documents: Map<String, Value> = plan
        .files
        .into_iter()
        .filter_map(|(path, file)| {
            let compiled = if for_save && !file.legacy() {
                file.compiled.clone()?
            } else {
                file.hosted_document()?
            };
            if Some(compiled.as_str()) == file.authored.as_deref() {
                return None;
            }
            Some((
                root.join(path).to_string_lossy().into_owned(),
                Value::String(compiled),
            ))
        })
        .collect();
    for (path, story) in plan.stories {
        if let Some(source) = story.hosted_text {
            documents.insert(
                root.join(path).to_string_lossy().into_owned(),
                Value::String(source),
            );
        }
    }
    documents
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::process::Command;
    use tempfile::tempdir;

    #[test]
    fn compiles_shorthands_and_binds_legacy_v1_with_no_source_write() {
        let tmp = tempdir().unwrap();
        let root = tmp.path();
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::create_dir_all(root.join("user_stories")).unwrap();
        fs::create_dir_all(root.join("tests")).unwrap();

        fs::write(
            root.join("prompts/app.prompt.md"),
            "# App\n\nReads a key from kv and returns ok.\n",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/shorthand.md"),
            "# Shorthand story\n\n## Acceptance criteria\n\n1. Reads the value and returns ok.\n",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/pure.md"),
            "# Pure story\n\n## Acceptance criteria\n\n1. Returns ok.\n",
        )
        .unwrap();

        let v1_with_shorthand = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/shorthand.md",
            "seeds": { "seed_key": "alpha" },
            "criteria": [
                { "id": "AC1", "text": "Reads the value and returns ok." }
            ],
            "initial_world": { "kv": { "alpha": "hello" } },
            "simulation": {
                "kv.get": "kv.get(/kv, key=/k)"
            },
            "steps": [
                {
                    "step_id": "s1",
                    "entry_path": "prompts/app.prompt.md",
                    "operation": "run",
                    "input": { "k": { "$seed": "seed_key" } },
                    "checks": {
                        "AC1": [["result", "/ok", "=", true]]
                    }
                }
            ]
        });
        fs::write(
            root.join("tests/shorthand.json"),
            serde_json::to_string_pretty(&v1_with_shorthand).unwrap(),
        )
        .unwrap();

        fs::write(
            root.join("user_stories/sim_only.md"),
            "# Sim-only story\n\n## Acceptance criteria\n\n1. Uses kv shorthand in v1.\n",
        )
        .unwrap();
        let v1_sim_shorthand_only = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/sim_only.md",
            "criteria": [
                { "id": "AC1", "text": "Uses kv shorthand in v1." }
            ],
            "initial_world": { "kv": { "alpha": "hello" } },
            "simulation": {
                "kv.get": "kv.get(/kv, key=/k)"
            },
            "steps": [
                {
                    "step_id": "s1",
                    "entry_path": "prompts/app.prompt.md",
                    "operation": "run",
                    "input": { "k": "alpha" },
                    "checks": [
                        {
                            "criterion_id": "AC1",
                            "target": "result",
                            "path": "/ok",
                            "op": "equals",
                            "value": true
                        }
                    ]
                }
            ]
        });
        fs::write(
            root.join("tests/sim_only.json"),
            serde_json::to_string_pretty(&v1_sim_shorthand_only).unwrap(),
        )
        .unwrap();

        let pure_v1 = json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/pure.md",
            "criteria": [
                { "id": "AC1", "text": "Returns ok." }
            ],
            "initial_world": {},
            "steps": [
                {
                    "step_id": "s1",
                    "entry_path": "prompts/app.prompt.md",
                    "operation": "run",
                    "input": {},
                    "checks": [
                        {
                            "criterion_id": "AC1",
                            "target": "result",
                            "path": "/ok",
                            "op": "equals",
                            "value": true
                        }
                    ]
                }
            ]
        });
        fs::write(
            root.join("tests/pure.json"),
            serde_json::to_string_pretty(&pure_v1).unwrap(),
        )
        .unwrap();

        let real_root = fs::canonicalize(root).unwrap();
        let compiled_map = collect_compiled_scenarios_for_root(root);

        let shorthand_key = real_root
            .join("tests/shorthand.json")
            .to_string_lossy()
            .into_owned();
        let sim_only_key = real_root
            .join("tests/sim_only.json")
            .to_string_lossy()
            .into_owned();
        let pure_key = real_root
            .join("tests/pure.json")
            .to_string_lossy()
            .into_owned();

        let compatibility: Value =
            serde_json::from_str(compiled_map[&pure_key].as_str().unwrap()).unwrap();
        let wire_id =
            pdd_core::scenario::criterion_content_id("Returns ok.", "user_stories/pure.md");
        assert_eq!(compatibility["criteria"][0]["id"], wire_id);
        assert_eq!(
            compatibility["steps"][0]["checks"][0]["criterion_id"],
            wire_id
        );
        assert_eq!(
            fs::read_to_string(root.join("tests/pure.json")).unwrap(),
            serde_json::to_string_pretty(&pure_v1).unwrap()
        );
        let compiled_str = compiled_map
            .get(&shorthand_key)
            .and_then(Value::as_str)
            .expect("v1 scenario containing shorthands must be compiled into overlay");
        let compiled_doc: Value = serde_json::from_str(compiled_str).unwrap();
        assert_eq!(
            compiled_doc["simulation"]["kv.get"]["action"],
            Value::String("key-value.get".to_string())
        );
        assert_eq!(
            compiled_doc["steps"][0]["input"]["k"],
            Value::String("alpha".to_string())
        );
        assert_eq!(
            compiled_doc["steps"][0]["checks"][0]["op"],
            Value::String("equals".to_string())
        );
        assert_eq!(
            compiled_doc["steps"][0]["checks"][0]["path"],
            Value::String("/ok".to_string())
        );

        let sim_only_str = compiled_map
            .get(&sim_only_key)
            .and_then(Value::as_str)
            .expect("v1 scenario with only simulation shorthand must be compiled into overlay");
        let sim_only_doc: Value = serde_json::from_str(sim_only_str).unwrap();
        assert_eq!(
            sim_only_doc["simulation"]["kv.get"]["action"],
            Value::String("key-value.get".to_string())
        );
    }
}

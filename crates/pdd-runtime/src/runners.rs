// Prompt: prompts/cli/runtime-seam.prompt.md

//! Embedded `runtime-jit/` runners materialized atomically for standalone `pdd` binaries
//! (e.g. `/usr/local/bin/pdd` or Homebrew) that have no sibling `runtime-jit/` directory.

use crate::client::auth::sha256_hex;
use crate::manager::managed_runtime_client_base;
use pdd_core::discovery::discover_project_with_runtime_policy;
use pdd_core::discovery::story_plan::{plan, PlanOptions};
use pdd_core::runtime_scope::load_runtime_upload_policy;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use uuid::Uuid;

use pdd_infra::managed_assets::{COMPLETE_MARKER, EMBEDDED_RUNNERS};
pub use pdd_infra::managed_assets::{
    RUNNER_BRIDGE, RUNNER_CACHE, RUNNER_DOOR_V2_JS, RUNNER_DOOR_V2_PY, RUNNER_MODULE_HOST,
    RUNNER_OPERATIONS, RUNNER_RUNTIME_RUNNER, RUNNER_SIM_AST_VM, RUNNER_TRY_DOORS,
};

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

fn temp_runners_parent(env: &BTreeMap<String, String>) -> PathBuf {
    let base = env
        .get("TMPDIR")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    #[cfg(unix)]
    let suffix = format!("pdd-runners-{}", unsafe { libc::geteuid() });
    #[cfg(not(unix))]
    let suffix = "pdd-runners".to_string();
    base.join(suffix)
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
    materialize_into_parent(&temp_runners_parent(env), digest)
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

#[derive(Default)]
pub(crate) struct ScenarioOverlay {
    pub(crate) compiled_scenarios: Map<String, Value>,
    pub(crate) authored_line_counts: Map<String, Value>,
}

/// Collect changed scenario documents for the managed client's in-memory source reader.
pub(crate) fn collect_compiled_scenarios_for_root(root: &Path) -> Map<String, Value> {
    collect_scenario_overlay_for_root(root, false).compiled_scenarios
}

/// MCP must offer every named promise, including those still awaiting a check.
pub(crate) fn collect_scenario_overlay_for_root(root: &Path, for_save: bool) -> ScenarioOverlay {
    let root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let Ok(runtime_policy) = load_runtime_upload_policy(&root) else {
        return ScenarioOverlay::default();
    };
    let Ok(found) = discover_project_with_runtime_policy(&root, false, &runtime_policy) else {
        return ScenarioOverlay::default();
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
    let mut documents = Map::new();
    let mut authored_line_counts = Map::new();
    for (path, file) in &plan.files {
        let lines = file
            .authored
            .as_deref()
            .map(pdd_core::discovery::count_text_lines)
            .unwrap_or_else(|| file.test.raw_line_count());
        authored_line_counts.insert(path.clone(), Value::from(lines));
        let compiled = if for_save && !file.legacy() {
            plan.save_document(path)
        } else {
            file.hosted_document()
        };
        if let Some(compiled) = compiled {
            if Some(compiled.as_str()) != file.authored.as_deref() {
                documents.insert(
                    root.join(path).to_string_lossy().into_owned(),
                    Value::String(compiled),
                );
            }
        }
    }
    for (path, story) in plan.stories {
        if let Some(source) = story.hosted_text {
            documents.insert(
                root.join(path).to_string_lossy().into_owned(),
                Value::String(source),
            );
        }
    }
    ScenarioOverlay {
        compiled_scenarios: documents,
        authored_line_counts,
    }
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

    #[test]
    fn scenario_overlay_records_root_relative_authored_line_counts_separately_from_compiled() {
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
            "# App\n\nReturns fields.\n",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/compact.md"),
            "# Compact\n\n## Acceptance criteria\n\n1. **ok** Returns fields.\n",
        )
        .unwrap();
        let mut lines = vec![
            r#"{ "entry_path": "prompts/app.prompt.md","#.to_string(),
            r#"  "steps": [{"#.to_string(),
            r#"    "id": "s1", "op": "run", "input": {},"#.to_string(),
            r#"    "checks": {"ok": ["#.to_string(),
        ];
        for i in 0..96 {
            let suffix = if i == 95 { "" } else { "," };
            lines.push(format!(
                r#"      ["result", "/a{}", "=", {}], ["result", "/b{}", "=", {}]{suffix}"#,
                i, i, i, i
            ));
        }
        lines.push("    ]}".to_string());
        lines.push("  }]".to_string());
        lines.push("}".to_string());
        let compact = format!("{}\n", lines.join("\n"));
        assert_eq!(pdd_core::discovery::count_text_lines(&compact), 103);
        fs::write(root.join("tests/compact.json"), &compact).unwrap();

        let overlay = collect_scenario_overlay_for_root(root, false);
        assert_eq!(
            overlay.authored_line_counts.get("tests/compact.json"),
            Some(&json!(103)),
            "expected root-relative authored line count 103: {:?}",
            overlay.authored_line_counts
        );
        assert!(
            !overlay
                .authored_line_counts
                .contains_key("user_stories/compact.md"),
            "story markdown should not appear in authored_line_counts"
        );
        let real_root = fs::canonicalize(root).unwrap();
        let key = real_root
            .join("tests/compact.json")
            .to_string_lossy()
            .into_owned();
        let compiled = overlay
            .compiled_scenarios
            .get(&key)
            .and_then(Value::as_str)
            .unwrap();
        assert!(
            pdd_core::discovery::count_text_lines(compiled) > 1300,
            "compiled overlay should exceed 1300 lines"
        );
    }

    #[test]
    fn save_overlay_synthesizes_companion_exemptions_preserving_full_criteria_and_existing() {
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
            "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | Object | Object |\n",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/split.md"),
            "# Split story\n\n## Acceptance criteria\n\n1. **alpha** Alpha holds.\n2. **beta** Beta holds.\n3. **gamma** Gamma holds.\n4. **uncovered** Uncovered waits for a check.\n",
        )
        .unwrap();

        let part_a = json!({
            "entry_path": "prompts/app.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": { "alpha": [["result", "/a", "=", 1]] }
            }]
        });
        let part_b = json!({
            "entry_path": "prompts/app.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "run",
                "input": {},
                "checks": {
                    "beta": [["result", "/b", "=", 2]],
                    "gamma": [["result", "/g", "=", 3]]
                }
            }]
        });
        fs::write(
            root.join("tests/split.json"),
            serde_json::to_string_pretty(&part_a).unwrap(),
        )
        .unwrap();
        fs::write(
            root.join("tests/split.extra.json"),
            serde_json::to_string_pretty(&part_b).unwrap(),
        )
        .unwrap();

        let real_root = fs::canonicalize(root).unwrap();
        let save_overlay = collect_scenario_overlay_for_root(root, true);
        let key_a = real_root
            .join("tests/split.json")
            .to_string_lossy()
            .into_owned();
        let key_b = real_root
            .join("tests/split.extra.json")
            .to_string_lossy()
            .into_owned();

        let doc_a: Value = serde_json::from_str(
            save_overlay
                .compiled_scenarios
                .get(&key_a)
                .and_then(Value::as_str)
                .expect("for_save overlay must include split.json"),
        )
        .unwrap();
        // Full Story criteria preserved for try_save_case
        let crit_a = doc_a["criteria"].as_array().unwrap();
        assert_eq!(crit_a.len(), 4, "full criteria must remain: {doc_a}");
        let id_by_substr = |needle: &str| -> String {
            crit_a
                .iter()
                .find(|row| row["text"].as_str().unwrap().contains(needle))
                .unwrap()["id"]
                .as_str()
                .unwrap()
                .to_string()
        };
        let alpha_id = id_by_substr("Alpha holds");
        let beta_id = id_by_substr("Beta holds");
        let gamma_id = id_by_substr("Gamma holds");
        let uncovered_id = id_by_substr("Uncovered waits");

        let ex_a = doc_a["check_exemptions"].as_array().unwrap();
        assert_eq!(ex_a.len(), 2, "expected beta + gamma: {ex_a:?}");
        for covered_by_sibling in [&beta_id, &gamma_id] {
            assert!(
                ex_a.iter().any(|e| {
                    e["criterion_id"] == *covered_by_sibling
                        && e["reason"] == "out-of-scope"
                        && e["detail"] == "covered by companion scenario"
                }),
                "missing synthesized companion exemption for {covered_by_sibling}: {ex_a:?}"
            );
        }
        assert!(
            !ex_a.iter().any(|e| e["criterion_id"] == alpha_id),
            "must not exempt own checked criterion: {ex_a:?}"
        );
        assert!(
            !ex_a.iter().any(|e| e["criterion_id"] == uncovered_id),
            "must not exempt criterion uncovered by any sibling: {ex_a:?}"
        );

        let doc_b: Value = serde_json::from_str(
            save_overlay
                .compiled_scenarios
                .get(&key_b)
                .and_then(Value::as_str)
                .expect("for_save overlay must include split.extra.json"),
        )
        .unwrap();
        assert_eq!(doc_b["criteria"].as_array().unwrap().len(), 4);
        let ex_b = doc_b["check_exemptions"].as_array().unwrap();
        assert!(
            ex_b.iter().any(|e| {
                e["criterion_id"] == alpha_id
                    && e["reason"] == "out-of-scope"
                    && e["detail"] == "covered by companion scenario"
            }),
            "split.extra.json should exempt alpha covered by split.json: {ex_b:?}"
        );
        assert!(
            !ex_b
                .iter()
                .any(|e| e["criterion_id"] == beta_id || e["criterion_id"] == gamma_id),
            "split.extra.json must not exempt its own criteria: {ex_b:?}"
        );
        assert!(
            !ex_b.iter().any(|e| e["criterion_id"] == uncovered_id),
            "split.extra.json must not exempt uncovered criterion: {ex_b:?}"
        );

        // Non-save overlay still scopes companion criteria via hosted_document()
        let hosted_overlay = collect_scenario_overlay_for_root(root, false);
        let hosted_b: Value = serde_json::from_str(
            hosted_overlay
                .compiled_scenarios
                .get(&key_b)
                .and_then(Value::as_str)
                .unwrap(),
        )
        .unwrap();
        assert_eq!(hosted_b["criteria"].as_array().unwrap().len(), 2);
    }
}

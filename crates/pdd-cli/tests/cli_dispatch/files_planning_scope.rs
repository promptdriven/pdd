use super::{commit_all, init_git_repo};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use tempfile::tempdir;

fn resolve_offline_runtime_client_path() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("PDD_RUNTIME_CLIENT_PATH").filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(p));
    }
    let repo_local = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../node_modules/@promptdriven/runtime-client");
    if repo_local.join("package.json").is_file() {
        return Some(repo_local);
    }
    for key in ["HOME", "USERPROFILE"] {
        if let Some(home) = std::env::var_os(key).filter(|v| !v.is_empty()) {
            let managed = Path::new(&home)
                .join(".pdd/runtime-client/current/node_modules/@promptdriven/runtime-client");
            if managed.join("package.json").is_file() {
                return Some(managed);
            }
        }
    }
    None
}

fn run_pdd_offline(cwd: &Path, args: &[&str], home: &Path, state: &Path) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("USERPROFILE", home)
        .env("PDD_STATE_DIR", state)
        .env("PDD_NO_OPEN", "1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
        .stdin(Stdio::null());
    if let Some(client_path) = resolve_offline_runtime_client_path() {
        cmd.env("PDD_RUNTIME_CLIENT_PATH", client_path);
    }
    cmd.output().unwrap()
}

fn write_files(root: &Path, files: &[(&str, &str)]) {
    for (rel, content) in files {
        let full = root.join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(full, content).unwrap();
    }
}

#[test]
fn cli_files_offline_two_test_repro_scopes_rows_and_closure_and_ignores_broken_unselected_test() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    init_git_repo(root);

    let alpha_scenario = json!({
        "entry_path": "prompts/alpha.prompt.md",
        "initial_world": {"$seed": "contracts/alpha-seed.json"},
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"alpha-ok": [["result", "/label", "=", "alpha"]]}
        }]
    })
    .to_string();
    let beta_scenario = json!({
        "entry_path": "prompts/beta.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"beta-ok": [["result", "/label", "=", "beta"]]}
        }]
    })
    .to_string();
    let split_a = json!({
        "entry_path": "prompts/split.prompt.md",
        "steps": [{
            "id": "sa",
            "op": "run",
            "input": {},
            "checks": {"part-a": [["result", "/part", "=", "a"]]}
        }]
    })
    .to_string();
    let split_b = json!({
        "entry_path": "prompts/split.prompt.md",
        "steps": [{
            "id": "sb",
            "op": "run",
            "input": {},
            "checks": {"part-b": [["result", "/part", "=", "b"]]}
        }]
    })
    .to_string();
    let checkout_scenario = json!({
        "entry_path": "prompts/checkout.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "run",
            "input": {},
            "checks": {"checkout-ok": [["result", "/ok", "=", true]]}
        }]
    })
    .to_string();
    let bill_scenario = json!({
        "entry_path": "services/py-billing/prompts/bill.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "charge",
            "input": {},
            "checks": {"bill-ok": [["result", "/ok", "=", true]]}
        }]
    })
    .to_string();
    let ship_scenario = json!({
        "entry_path": "services/ts-shipping/prompts/ship.prompt.md",
        "steps": [{
            "id": "s1",
            "op": "dispatch",
            "input": {},
            "checks": {"ship-ok": [["result", "/ok", "=", true]]}
        }]
    })
    .to_string();

    write_files(
        root,
        &[
            ("contracts/domain.md", "# Domain\n\n## AlphaItem\n\n- `label: text`\n"),
            ("contracts/other.md", "# Other\n\n## BetaItem\n\n- `label: text`\n"),
            ("contracts/money.md", "# Money\n\n- `cents: int`\n"),
            ("contracts/alpha-seed.json", r#"{"alpha_ready": true}"#),
            (
                "prompts/shared.prompt.md",
                "# Shared\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `tag` | `{}` | `{ label: text }` |\n\n### `tag`\n\nReturn `\"alpha\"`.\n",
            ),
            (
                "prompts/alpha.prompt.md",
                "# Alpha\n\n## Interface\n\n| Operation | Takes | Returns | Calls |\n|---|---|---|---|\n| `run` | `{}` | `{ label: text }` | `shared.tag` |\n\n## Dependencies\n\n- [Shared](shared.prompt.md)\n- [Domain](../contracts/domain.md#alphaitem)\n\n### `run`\n\nReturn the shared tag.\n",
            ),
            (
                "prompts/beta.prompt.md",
                "# Beta\n\nUses [Other](../contracts/other.md#betaitem).\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ label: text }` |\n\n### `run`\n\nReturn `\"beta\"`.\n",
            ),
            (
                "prompts/split.prompt.md",
                "# Split\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ part: text }` |\n\n### `run`\n\nReturn part.\n",
            ),
            (
                "prompts/checkout.prompt.md",
                "# Checkout\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `run` | `{}` | `{ ok: bool }` |\n\n### `run`\n\nComplete checkout.\n",
            ),
            (
                "services/py-billing/prompts/bill.prompt.md",
                "# Billing\n\nUses [Money](../../../contracts/money.md).\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `charge` | `{}` | `{ ok: bool }` |\n\n### `charge`\n\nCharge amount.\n",
            ),
            (
                "services/ts-shipping/prompts/ship.prompt.md",
                "# Shipping\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `dispatch` | `{}` | `{ ok: bool }` |\n\n### `dispatch`\n\nDispatch parcel.\n",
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
                "user_stories/split.md",
                "# Split\n\nAs a user, I want split.\n\n## Acceptance criteria\n\n1. **part-a** Return a.\n2. **part-b** Return b.\n",
            ),
            (
                "user_stories/journeys/checkout.md",
                "# Checkout journey\n\nAs a shopper, I want to check out.\n\n## Acceptance criteria\n\n1. **checkout-ok** Checkout completes.\n",
            ),
            (
                "services/py-billing/user_stories/bill.md",
                "# Billing\n\nAs a user, I want billing.\n\n## Acceptance criteria\n\n1. **bill-ok** Charge succeeds.\n",
            ),
            (
                "services/ts-shipping/user_stories/ship.md",
                "# Shipping\n\nAs a user, I want shipping.\n\n## Acceptance criteria\n\n1. **ship-ok** Parcel ships.\n",
            ),
            ("tests/alpha.json", &alpha_scenario),
            ("tests/beta.json", &beta_scenario),
            ("tests/split.a.json", &split_a),
            ("tests/split.b.json", &split_b),
            ("tests/checkout.json", &checkout_scenario),
            ("services/py-billing/tests/bill.json", &bill_scenario),
            ("services/ts-shipping/tests/ship.json", &ship_scenario),
        ],
    );
    commit_all(root);

    // 1. Selecting only `tests/alpha.json` via real `pdd test --files` returns ONLY alpha's row
    // and its full dependency closure (shared prompt, domain contract, seed file), with zero beta files.
    let single = run_pdd_offline(
        root,
        &["test", "--files", "tests/alpha.json", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        single.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&single.stdout),
        String::from_utf8_lossy(&single.stderr)
    );
    let report: Value = serde_json::from_slice(&single.stdout).unwrap();
    let rows: Vec<&str> = report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    let files: Vec<&str> = report["files"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(rows, vec!["tests/alpha.json"]);
    for expected in [
        "user_stories/alpha.md",
        "tests/alpha.json",
        "prompts/alpha.prompt.md",
        "prompts/shared.prompt.md",
        "contracts/domain.md",
    ] {
        assert!(
            files.contains(&expected),
            "alpha closure missing {expected}: {files:?}"
        );
    }
    assert!(
        !files
            .iter()
            .any(|p| p.contains("beta") || p.contains("other.md") || p.contains("ship")),
        "alpha closure must not contain unrelated files: {files:?}"
    );

    // 2. Selecting BOTH alpha and beta returns both rows and both closures.
    let both = run_pdd_offline(
        root,
        &["test", "--files", "alpha", "beta", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        both.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&both.stdout),
        String::from_utf8_lossy(&both.stderr)
    );
    let both_report: Value = serde_json::from_slice(&both.stdout).unwrap();
    let both_rows: Vec<&str> = both_report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    assert_eq!(both_rows, vec!["tests/alpha.json", "tests/beta.json"]);

    // 3. Same-Story sibling coverage stays intact when selecting one companion scenario via `--files`.
    let split = run_pdd_offline(
        root,
        &["test", "--files", "tests/split.a.json", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        split.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&split.stdout),
        String::from_utf8_lossy(&split.stderr)
    );
    let split_report: Value = serde_json::from_slice(&split.stdout).unwrap();
    let split_rows: Vec<&str> = split_report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    assert_eq!(split_rows, vec!["tests/split.a.json"]);

    // 4. Nested multi-language subdirectory execution returns only the targeted service's row & closure.
    let nested = run_pdd_offline(
        &root.join("services/py-billing"),
        &["test", "--files", "tests/bill.json", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        nested.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&nested.stdout),
        String::from_utf8_lossy(&nested.stderr)
    );
    let nested_report: Value = serde_json::from_slice(&nested.stdout).unwrap();
    let nested_rows: Vec<&str> = nested_report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    let nested_files: Vec<&str> = nested_report["files"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(nested_rows, vec!["services/py-billing/tests/bill.json"]);
    assert!(
        nested_files.contains(&"contracts/money.md"),
        "{nested_files:?}"
    );
    assert!(
        !nested_files
            .iter()
            .any(|p| p.contains("ts-shipping") || p.contains("beta")),
        "nested billing closure leaked unrelated files: {nested_files:?}"
    );

    // 5. Poison unselected `tests/beta.json` (invalid JSON) and make `prompts/beta.prompt.md`
    // unreadable (on Unix): selecting `alpha` still succeeds cleanly with exit 0!
    fs::write(root.join("tests/beta.json"), "{not valid json").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(
            root.join("prompts/beta.prompt.md"),
            fs::Permissions::from_mode(0o000),
        )
        .unwrap();
    }
    let poisoned = run_pdd_offline(
        root,
        &["test", "--files", "alpha", "--json"],
        home.path(),
        state.path(),
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(
            root.join("prompts/beta.prompt.md"),
            fs::Permissions::from_mode(0o644),
        );
    }
    assert_eq!(
        poisoned.status.code(),
        Some(0),
        "broken unselected beta must not affect --files alpha: stdout={}\nstderr={}",
        String::from_utf8_lossy(&poisoned.stdout),
        String::from_utf8_lossy(&poisoned.stderr)
    );
    let poisoned_report: Value = serde_json::from_slice(&poisoned.stdout).unwrap();
    let poisoned_rows: Vec<&str> = poisoned_report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    assert_eq!(poisoned_rows, vec!["tests/alpha.json"]);

    // Restore valid beta and verify `--journeys --files --json` and bare `pdd test --files --json`.
    fs::write(root.join("tests/beta.json"), &beta_scenario).unwrap();
    let journeys = run_pdd_offline(
        root,
        &["test", "--journeys", "--files", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        journeys.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&journeys.stdout),
        String::from_utf8_lossy(&journeys.stderr)
    );
    let journeys_report: Value = serde_json::from_slice(&journeys.stdout).unwrap();
    let journey_rows: Vec<&str> = journeys_report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    assert_eq!(journey_rows, vec!["tests/checkout.json"]);

    let all = run_pdd_offline(
        root,
        &["test", "--files", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        all.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&all.stdout),
        String::from_utf8_lossy(&all.stderr)
    );
    let all_report: Value = serde_json::from_slice(&all.stdout).unwrap();
    assert_eq!(all_report["rows"].as_array().unwrap().len(), 7);

    // 6. Add an unrelated Story with missing call_index (`invalid-simulation-binding`):
    // - Selecting it explicitly with `--files bad_worker --json` still refuses with exit 4.
    // - Selecting `alpha` OR running `--journeys --files --json` succeeds with exit 0!
    let indexed: Value = serde_json::from_str(include_str!(
        "../../../../test/runtime/indexed-fixture.json"
    ))
    .unwrap();
    let bad_doc = indexed["steps"][0]["input"]["doc"].to_string();
    let bad_story = indexed["steps"][0]["input"]["storySource"]
        .as_str()
        .unwrap()
        .to_string();
    write_files(
        root,
        &[
            (
                "prompts/worker.prompt.md",
                "# Worker\n\n## Operations\n\n- `run`: read clock.\n",
            ),
            ("user_stories/bad_worker.md", &bad_story),
            ("tests/bad_worker.json", &bad_doc),
        ],
    );
    commit_all(root);

    let bad_selected = run_pdd_offline(
        root,
        &["test", "--files", "bad_worker", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(bad_selected.status.code(), Some(4), "{bad_selected:?}");
    let bad_report: Value = serde_json::from_slice(&bad_selected.stdout).unwrap();
    assert_eq!(
        bad_report["problems"][0]["code"],
        "invalid-simulation-binding"
    );

    let alpha_still_ok = run_pdd_offline(
        root,
        &["test", "--files", "alpha", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        alpha_still_ok.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&alpha_still_ok.stdout),
        String::from_utf8_lossy(&alpha_still_ok.stderr)
    );

    let journeys_still_ok = run_pdd_offline(
        root,
        &["test", "--journeys", "--files", "--json"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        journeys_still_ok.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&journeys_still_ok.stdout),
        String::from_utf8_lossy(&journeys_still_ok.stderr)
    );
    let journeys_report_2: Value = serde_json::from_slice(&journeys_still_ok.stdout).unwrap();
    let journey_rows_2: Vec<&str> = journeys_report_2["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["test"].as_str())
        .collect();
    assert_eq!(journey_rows_2, vec!["tests/checkout.json"]);

    // Conflicting `--files` mode mixes still exit 2 (`This mix of options does not work together`)
    // even when an unrelated Story in the repository has `invalid-simulation-binding`.
    let conflicting = run_pdd_offline(
        root,
        &["test", "--files", "--explain-bindings"],
        home.path(),
        state.path(),
    );
    assert_eq!(
        conflicting.status.code(),
        Some(2),
        "conflicting --files --explain-bindings must exit 2, not 4: stdout={}\nstderr={}",
        String::from_utf8_lossy(&conflicting.stdout),
        String::from_utf8_lossy(&conflicting.stderr)
    );
}

// Prompt: prompts/cli/code-space-jit.prompt.md

use pdd_core::code_jit::{reverse_sync::*, *};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
use tempfile::tempdir;

fn binding() -> BTreeMap<String, Binding> {
    BTreeMap::from([(
        "cart".into(),
        Binding {
            kind: "cli".into(),
            start: vec!["./cart".into()],
            build: vec![],
            env: vec![],
        },
    )])
}
fn write_snapshot(root: &Path, source: &Value) -> Unit {
    let mut owner = None;
    let mut contracts = BTreeSet::new();
    let mut owned = BTreeSet::new();
    let mut inputs = BTreeSet::new();
    for (field, path) in [
        ("prompt", "owner.prompt.md"),
        ("contract", "contract.md"),
        ("code", "cart.rs"),
        ("callee_body", "tax.prompt.md"),
    ] {
        if let Some(text) = source[field].as_str() {
            fs::write(root.join(path), text).unwrap();
            match field {
                "prompt" => owner = Some(path.into()),
                "contract" => {
                    contracts.insert(path.into());
                }
                "code" => {
                    owned.insert(path.into());
                }
                _ => {}
            }
        }
    }
    for (path, v) in source["inputs"].as_object().into_iter().flatten() {
        fs::write(root.join(path), v.as_str().unwrap()).unwrap();
        inputs.insert(path.clone());
    }
    Unit::new(owner, contracts, owned, inputs)
}

fn assert_checks(step: &Value, result: &Value) -> usize {
    let mut count = 0;
    for check in step["checks"]
        .as_object()
        .unwrap()
        .values()
        .flat_map(|v| v.as_array().unwrap())
    {
        let actual = result.pointer(check[1].as_str().unwrap()).unwrap();
        match check[2].as_str().unwrap() {
            "=" => assert_eq!(actual, &check[3], "{} {check}", step["id"]),
            "!=" => assert_ne!(actual, &check[3]),
            _ => panic!("unknown comparison"),
        }
        count += 1
    }
    count
}

#[test]
fn freshness_story() {
    let story: Value = serde_json::from_str(include_str!(
        "../../../test/runtime/code-space-jit-freshness.json"
    ))
    .unwrap();
    for step in story["steps"].as_array().unwrap() {
        let dir = tempdir().unwrap();
        let state = tempdir().unwrap();
        let root = dir.path();
        let ws = Workspace::at(root, state.path(), binding()).unwrap();
        let i = &step["input"];
        let old = i
            .get("baseline")
            .map(|v| write_snapshot(root, v).capture(root).unwrap());
        let receipt = if i["receipt"] == true {
            let before = old.as_ref().unwrap();
            ws.record_pass("cart", before, Origin::LocalPddBuild)
                .unwrap();
            ws.workspace_trust("cart", before).unwrap().receipt
        } else {
            None
        };
        let now = write_snapshot(root, &i["current"]).capture(root);
        let decision = classify_code_unit_freshness(
            old.as_ref(),
            now.as_ref().map_err(Clone::clone),
            receipt.as_ref(),
            Policy {
                new_prompt: i["new_prompt"] == true,
                declared_unowned: i["declared_unowned"] == true,
                interpret_only: i["interpret_only"] == true,
                private_newer: i["private_newer"] == true,
            },
        );
        assert_checks(step, &json!(decision));
        assert!(!decision.adopt);
    }
}

#[test]
fn replay_every_reverse_sync_check() {
    let mut count = 0;
    for file in [
        include_str!("../../../test/runtime/code-space-jit-code-only-edit.json"),
        include_str!("../../../test/runtime/code-space-jit-code-only-edit.races.json"),
        include_str!("../../../test/runtime/code-space-jit-code-only-edit.scope.json"),
    ] {
        let story: Value = serde_json::from_str(file).unwrap();
        let mut results = json!({});
        for step in story["steps"].as_array().unwrap() {
            let mut input = step["input"].clone();
            if let Some(reference) = input["prior"]["$step"].as_str() {
                let (id, path) = reference.split_once('#').unwrap();
                input["prior"] = results[id].pointer(path).unwrap().clone()
            }
            let outcome = reconcile_edit(serde_json::from_value(input).unwrap(), || true);
            assert!(!outcome.proof && outcome.writes.is_empty() && outcome.adopted.is_empty());
            let result = json!(outcome);
            count += assert_checks(step, &result);
            results[step["id"].as_str().unwrap()] = result;
        }
    }
    assert_eq!(count, 129)
}

#[test]
fn coalesce_reserve_once_then_block_regression() {
    let mut h = json!({"unit":"cart","callers":["checkout"],"code":"a","prompt":"p","state":"ready","phase":"idle","regular":1000,"charges":0});
    for revision in ["b", "c", "d"] {
        let edit =
            serde_json::from_value(json!({"prior":h,"event":"save","code":revision})).unwrap();
        h = json!(reconcile_edit(edit, || panic!()).snapshot)
    }
    let run = |h: &Value, event: &str, code: &str, fund: bool| {
        reconcile_edit(serde_json::from_value(json!({
        "prior":h,"event":event,"worker_code":code,"cart":"regular","observed":900,"bound":true,"granted":true
    })).unwrap(),||fund)
    };
    assert_eq!(run(&h, "capture", "b", true).reason, "obsolete");
    let held = run(&h, "capture", "d", false);
    assert_eq!(held.reason, "budget");
    let active = run(&json!(held.snapshot), "capture", "d", true);
    assert_eq!(active.snapshot.charges, 1);
    assert!(run(&json!(active.snapshot), "capture", "d", true)
        .jobs
        .is_empty());
    let blocked = run(&json!(active.snapshot), "compare", "d", true);
    for event in ["dispatch", "resume", "capture", "compare"] {
        let result = run(&json!(blocked.snapshot), event, "d", true);
        assert!(!result.development_allowed("d"));
        assert_eq!(result.snapshot.failure.unwrap().expected, 1000);
        assert_eq!(result.route, Route::Blocked);
    }
}

#[test]
fn persisted_unit_preserves_set_order_and_missing_owner() {
    let unit: Unit = serde_json::from_value(json!({
        "owner": null, "owned": ["z", "a", "a"], "contracts": ["b", "a"],
        "inputs": ["y", "x", "y"], "toolchain": "", "verifier": ""
    }))
    .unwrap();
    assert!(!unit.has_owner());
    assert_eq!(unit.owner(), "");
    assert_eq!(unit.owned(), ["a", "z"]);
    assert_eq!(unit.contracts(), ["a", "b"]);
    assert_eq!(unit.inputs(), ["x", "y"]);
    assert_eq!(serde_json::to_value(unit).unwrap()["owner"], Value::Null);
}

#[test]
fn proof_covers_each_input_and_reports_deletion() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let unit = write_snapshot(
        root,
        &json!({"prompt":"a\nb","contract":"c","code":"d",
        "inputs":{"helper.rs":"x\ny","Cargo.lock":"lock","pdd.json":"{}","story.md":"AC","case.json":"[]"}}),
    );
    let old = unit.capture(root).unwrap();
    for (path, text) in [("owner.prompt.md", "a\rb"), ("helper.rs", "x\r\ny")] {
        fs::write(root.join(path), text).unwrap()
    }
    assert!(old.current(root));
    for file in unit.inputs() {
        let path = root.join(file);
        let saved = fs::read(&path).unwrap();
        fs::write(&path, "new").unwrap();
        let after = unit.capture(root).unwrap();
        assert_ne!(old.proof_hash, after.proof_hash);
        assert_eq!(old.prompt_hash, after.prompt_hash);
        let d = classify_code_unit_freshness(Some(&old), Ok(&after), None, Policy::default());
        assert_eq!(d.paths, std::slice::from_ref(file));
        assert!(!d.reverse);
        fs::remove_file(&path).unwrap();
        assert_eq!(unit.capture(root).unwrap_err().reason, "missing-input");
        fs::write(path, saved).unwrap()
    }
    let updated = unit.clone().with_versions("new".into(), String::new());
    assert_ne!(old.proof_hash, updated.capture(root).unwrap().proof_hash);
    let updated = unit.with_versions(String::new(), "other".into());
    assert_ne!(old.proof_hash, updated.capture(root).unwrap().proof_hash);
}

#[test]
#[cfg(unix)]
fn path_fallback_only_applies_when_no_value_is_copied() {
    let fallback = "/usr/local/bin:/usr/bin:/bin";
    for (allow, path, expected) in [
        (false, Some("/private/bin"), fallback),
        (true, None, fallback),
        (true, Some(""), ""),
        (true, Some("/private/bin"), "/private/bin"),
    ] {
        let mut allowed = vec!["PDD_SCRATCH_DB".into()];
        if allow {
            allowed.push("PATH".into());
        }
        let mut ambient = BTreeMap::from([
            ("HOME".into(), "/private".into()),
            ("PDD_SCRATCH_DB".into(), "/live.sqlite".into()),
        ]);
        if let Some(value) = path {
            ambient.insert("PATH".into(), value.into());
        }
        let env = try_environment(&allowed, &ambient, Path::new("/scratch"));
        assert_eq!(env["PATH"], expected);
        assert!(!env.contains_key("HOME"));
        assert_eq!(env["PDD_SCRATCH_DB"], "/scratch/test.sqlite");
    }
}

#[test]
fn workspace_grants_are_local_and_command_specific() {
    let state = tempdir().unwrap();
    for _ in 0..2 {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let unit = write_snapshot(
            root,
            &json!({"prompt":"a","code":"b","inputs":{"pdd.json":"{\"command\":\"./cart\"}"}}),
        );
        let old = unit.capture(root).unwrap();
        fs::create_dir_all(root.join(".pdd/records")).unwrap();
        fs::write(
            root.join(".pdd/records/cart.json"),
            r#"{"passed":true,"trusted":true}"#,
        )
        .unwrap();
        let open = || Workspace::at(root, state.path(), binding()).unwrap();
        let ws = open();
        let trust = ws.workspace_trust("cart", &old).unwrap();
        assert!(trust.ask && trust.receipt.is_none());
        assert_eq!(trust.route, Route::Interpreter);
        assert!(!open().workspace_trust("cart", &old).unwrap().ask);
        assert!(ws.record_pass("cart", &old, Origin::LocalStoryRun).is_err());
        ws.approve().unwrap();
        assert_eq!(
            open().workspace_trust("cart", &old).unwrap().route,
            Route::LocalStories
        );
        ws.record_pass("cart", &old, Origin::LocalStoryRun).unwrap();
        assert_eq!(
            open().workspace_trust("cart", &old).unwrap().route,
            Route::Local
        );
        assert!(state.path().join("pdd/code-jit/trust.json").exists());
        fs::write(root.join("pdd.json"), r#"{"command":"./changed"}"#).unwrap();
        assert!(ws.workspace_trust("cart", &old).is_err());
        assert!(open().workspace_trust("cart", &old).unwrap().ask);
        fs::write(root.join("pdd.json"), r#"{"command":"./cart"}"#).unwrap();
        ws.approve().unwrap();
        assert_eq!(
            ws.workspace_trust("cart", &old).unwrap().route,
            Route::LocalStories
        )
    }
}

#[test]
fn discovery_includes_owner_case_and_contract_but_excludes_callee_body() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    for folder in [
        "prompts",
        "contracts",
        "src",
        "user_stories",
        "test/runtime",
    ] {
        fs::create_dir_all(root.join(folder)).unwrap()
    }
    for (path, text) in [
        (
            "prompts/cart.prompt.md",
            "# Cart\n\n[Price](../contracts/price.md) and [tax](tax.prompt.md)",
        ),
        ("prompts/tax.prompt.md", "# Tax"),
        ("contracts/price.md", "# Price"),
        (
            "src/cart.rs",
            "// Prompt: prompts/cart.prompt.md\nfn cart(){}",
        ),
        ("src/helper.rs", "fn helper(){}"),
        ("pdd.json", "{}"),
        (
            "user_stories/cart.md",
            "# Cart\n\n## Acceptance criteria\n\n1. **price** Returns a price.\n",
        ),
        (
            "test/runtime/cart.json",
            r#"{"entry_path":"prompts/cart.prompt.md","steps":[{"id":"price","op":"price","input":{},"checks":{"price":[["result","/price","=",1000]]}}]}"#,
        ),
    ] {
        fs::write(root.join(path), text).unwrap()
    }
    assert!(std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let found = pdd_core::discovery::discover_project(root, false).unwrap();
    let unit = Unit::discover(
        &found,
        "prompts/cart.prompt.md",
        ["src/helper.rs".into()],
        "rust".into(),
    );
    assert_eq!(unit.owner(), "prompts/cart.prompt.md");
    assert!(
        unit.owned().iter().any(|path| path == "src/cart.rs"),
        "{unit:?}"
    );
    assert!(
        unit.contracts()
            .iter()
            .any(|path| path == "contracts/price.md"),
        "{unit:?}"
    );
    for name in [
        "src/helper.rs",
        "pdd.json",
        "user_stories/cart.md",
        "test/runtime/cart.json",
    ] {
        assert!(unit.inputs().iter().any(|path| path == name), "{unit:?}")
    }
    let old = unit.capture(root).unwrap();
    fs::write(root.join("prompts/tax.prompt.md"), "body edit").unwrap();
    assert!(old.current(root));
}

#[test]
fn only_verified_unchanged_pairs_can_be_ready() {
    let dir = tempdir().unwrap();
    let state = tempdir().unwrap();
    let root = dir.path();
    let unit = write_snapshot(
        root,
        &json!({"prompt":"p","contract":"k","code":"c","inputs":{"helper":"h"}}),
    );
    let old = unit.capture(root).unwrap();
    let ws = Workspace::at(root, state.path(), binding()).unwrap();
    ws.record_pass("cart", &old, Origin::LocalPddBuild).unwrap();
    let local = ws.workspace_trust("cart", &old).unwrap().receipt.unwrap();
    for mask in 0..256 {
        for (bit, path, original) in [
            (1, "owner.prompt.md", "p"),
            (2, "contract.md", "k"),
            (4, "cart.rs", "c"),
            (8, "helper", "h"),
        ] {
            fs::write(
                root.join(path),
                if mask & bit == 0 { original } else { "edited" },
            )
            .unwrap();
        }
        let now = unit.capture(root).unwrap();
        let policy = Policy {
            private_newer: mask & 16 != 0,
            interpret_only: mask & 32 != 0,
            new_prompt: mask & 64 != 0,
            ..Default::default()
        };
        let receipt = (mask & 128 == 0).then_some(&local);
        let d = classify_code_unit_freshness(Some(&old), Ok(&now), receipt, policy);
        assert_eq!(d.state == State::Ready, mask & (15 | 32 | 128) == 0);
        if mask & 4 != 0 && mask & (3 | 16) != 0 {
            assert_eq!(d.state, State::Conflict)
        }
        if policy.interpret_only {
            assert!(!d.rebuild && !d.reverse)
        }
    }
}

#[test]
fn failed_contract_preserves_prior_passed_baseline_across_subsequent_edits() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("owner.prompt.md"), "# Owner v1\n").unwrap();
    fs::write(root.join("impl.py"), "x = 1\n").unwrap();
    let unit = Unit::new(
        Some("owner.prompt.md".into()),
        BTreeSet::new(),
        BTreeSet::from(["impl.py".into()]),
        BTreeSet::new(),
    );
    let mut bindings = BTreeMap::new();
    bindings.insert(
        "owner.prompt.md".into(),
        Binding {
            kind: "cli".into(),
            build: vec![],
            start: vec!["python3".into(), "impl.py".into()],
            env: vec![],
        },
    );
    let state_dir = tempfile::tempdir().unwrap();
    let ws = Workspace::at(root, state_dir.path(), bindings).unwrap();
    ws.approve().unwrap();
    let snap_v1 = unit.capture(root).unwrap();
    ws.record_pass("owner.prompt.md", &snap_v1, Origin::LocalStoryRun)
        .unwrap();

    // Transient failure on the same bytes must NOT erase the prior passing baseline.
    ws.record_failure("owner.prompt.md", &snap_v1).unwrap();
    let failed_trust = ws.workspace_trust("owner.prompt.md", &snap_v1).unwrap();
    assert_eq!(failed_trust.route, Route::Blocked);
    assert!(failed_trust.receipt.as_ref().unwrap().failed(&snap_v1));

    // Editing only the prompt after a failure must classify as Stale (not cold unknown-baseline).
    fs::write(root.join("owner.prompt.md"), "# Owner v2\n").unwrap();
    let snap_prompt_edit = unit.capture(root).unwrap();
    let t_prompt = ws
        .workspace_trust("owner.prompt.md", &snap_prompt_edit)
        .unwrap();
    let r_prompt = t_prompt.receipt.as_ref().expect("baseline preserved");
    assert!(!r_prompt.failed(&snap_prompt_edit));
    let d_prompt = classify_code_unit_freshness(
        Some(r_prompt.baseline()),
        Ok(&snap_prompt_edit),
        Some(r_prompt),
        Policy::default(),
    );
    assert_eq!(d_prompt.state, State::Stale);

    // Editing both prompt and code after a failure must classify as Conflict.
    fs::write(root.join("impl.py"), "x = 2\n").unwrap();
    let snap_both = unit.capture(root).unwrap();
    let t_both = ws.workspace_trust("owner.prompt.md", &snap_both).unwrap();
    let r_both = t_both.receipt.as_ref().expect("baseline preserved");
    let d_both = classify_code_unit_freshness(
        Some(r_both.baseline()),
        Ok(&snap_both),
        Some(r_both),
        Policy::default(),
    );
    assert_eq!(d_both.state, State::Conflict);
}

#[test]
fn deleted_receipt_sets_lost_baseline_until_explicit_invalidation() {
    let dir = tempfile::tempdir().unwrap();
    let state_dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("owner.prompt.md"), "# Owner v1\n").unwrap();
    fs::write(root.join("impl.py"), "x = 1\n").unwrap();
    let unit = Unit::new(
        Some("owner.prompt.md".into()),
        BTreeSet::new(),
        BTreeSet::from(["impl.py".into()]),
        BTreeSet::new(),
    );
    let mut bindings = BTreeMap::new();
    bindings.insert(
        "owner.prompt.md".into(),
        Binding {
            kind: "cli".into(),
            build: vec![],
            start: vec!["python3".into(), "impl.py".into()],
            env: vec![],
        },
    );
    let ws = Workspace::at(root, state_dir.path(), bindings).unwrap();
    ws.approve().unwrap();
    let snap = unit.capture(root).unwrap();
    ws.record_pass("owner.prompt.md", &snap, Origin::LocalStoryRun)
        .unwrap();

    // Deleting the receipt file out-of-band must flag lost_baseline and Route::Blocked.
    let receipts_dir = state_dir.path().join("pdd/code-jit/receipts");
    for entry in fs::read_dir(&receipts_dir).unwrap() {
        fs::remove_file(entry.unwrap().path()).unwrap();
    }
    let lost = ws.workspace_trust("owner.prompt.md", &snap).unwrap();
    assert!(lost.lost_baseline);
    assert_eq!(lost.route, Route::Blocked);
    assert!(lost.receipt.is_none());

    // Explicit host invalidate clears the lost-baseline marker cleanly.
    ws.invalidate(&["owner.prompt.md".into()]).unwrap();
    let reset = ws.workspace_trust("owner.prompt.md", &snap).unwrap();
    assert!(!reset.lost_baseline);
    assert_eq!(reset.route, Route::LocalStories);
}

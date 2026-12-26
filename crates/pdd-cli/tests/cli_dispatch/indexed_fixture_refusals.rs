use super::{commit_all, init_git_repo, write_demo_repo};
use serde_json::Value;
use std::fs;
use std::process::Command;
use tempfile::tempdir;

#[test]
fn affected_checks_refuse_only_selected_missing_fixture_indices() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    init_git_repo(root);
    write_demo_repo(root);
    let cases: Value = serde_json::from_str(include_str!(
        "../../../../test/runtime/indexed-fixture.json"
    ))
    .unwrap();
    let input = &cases["steps"][1]["input"];
    fs::write(
        root.join("prompts/worker.prompt.md"),
        "# Worker\n\n## Operations\n\n- `run`: read clock.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/worker.md"),
        input["storySource"].as_str().unwrap(),
    )
    .unwrap();
    let file = root.join("tests/worker.json");
    fs::write(&file, input["doc"].to_string()).unwrap();
    commit_all(root);
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_pdd"))
            .current_dir(root)
            .args(["test", "--affected", "--base", "HEAD"])
            .args(args)
            .env("PDD_RUNTIME_CLIENT_PATH", root.join("absent"))
            .output()
            .unwrap()
    };
    fs::write(
        root.join("prompts/calc.prompt.md"),
        "# Calculator\n\nAdd integers.\n",
    )
    .unwrap();
    let preview = run(&["--files"]);
    assert!(preview.status.success());
    assert!(String::from_utf8_lossy(&preview.stdout).contains("tests/calc.json"));
    fs::write(
        root.join("prompts/worker.prompt.md"),
        "# Worker\n\nRead clock.\n",
    )
    .unwrap();
    assert_eq!(run(&["--files"]).status.code(), Some(4));
    commit_all(root);
    fs::write(&file, input["doc"].to_string() + "\n").unwrap();
    for flags in [
        vec!["--files"],
        vec![],
        vec!["--files", "--json"],
        vec!["--json"],
    ] {
        let out = run(&flags);
        assert_eq!(out.status.code(), Some(4), "{out:?}");
        let message = if flags.contains(&"--json") {
            let report: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(report["problems"][0]["code"], "invalid-simulation-binding");
            report["problems"][0]["message"]
                .as_str()
                .unwrap()
                .to_owned()
        } else {
            String::from_utf8(out.stderr).unwrap()
        };
        assert!(message.contains("simulation.clock.now_ms.cases[1].call_index"));
        assert!(message.contains("world_pointer"));
    }
}

#[test]
fn explicit_jit_and_last_failed_checks_keep_fixture_diagnostics() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    init_git_repo(root);
    write_demo_repo(root);
    let cases: Value = serde_json::from_str(include_str!(
        "../../../../test/runtime/indexed-fixture.json"
    ))
    .unwrap();
    let input = &cases["steps"][0]["input"];
    fs::write(root.join("tests/worker.json"), input["doc"].to_string()).unwrap();
    fs::write(
        root.join("user_stories/worker.md"),
        input["storySource"].as_str().unwrap(),
    )
    .unwrap();
    fs::write(
        root.join("prompts/worker.prompt.md"),
        "# Worker\n\n## Operations\n\n- `run`: read clock.\n",
    )
    .unwrap();
    for flags in [vec!["--jit", "--offline"], vec!["--jit"], vec!["--lf"]] {
        let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .current_dir(root)
            .args(["test", "worker", "--json"])
            .args(flags)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(4), "{output:?}");
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["problems"][0]["code"], "invalid-simulation-binding");
        assert!(report["problems"][0]["message"]
            .as_str()
            .unwrap()
            .contains("cases[0].call_index"));
    }
}

#[test]
fn affected_checks_detect_plural_entry_paths_missing_fixture_indices() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    init_git_repo(root);
    write_demo_repo(root);
    let cases: Value = serde_json::from_str(include_str!(
        "../../../../test/runtime/indexed-fixture.json"
    ))
    .unwrap();
    let mut doc = cases["steps"][0]["input"]["doc"].clone();
    let obj = doc.as_object_mut().unwrap();
    obj.remove("entry_path");
    obj.insert(
        "entry_paths".to_string(),
        serde_json::json!(["prompts/worker.prompt.md"]),
    );
    fs::write(
        root.join("prompts/worker.prompt.md"),
        "# Worker\n\n## Operations\n\n- `run`: read clock.\n",
    )
    .unwrap();
    fs::write(
        root.join("user_stories/multi.md"),
        cases["steps"][0]["input"]["storySource"].as_str().unwrap(),
    )
    .unwrap();
    fs::write(root.join("tests/multi.json"), doc.to_string()).unwrap();
    commit_all(root);

    // Modifying prompts/worker.prompt.md must select tests/multi.json via plural entry_paths
    // and refuse its missing call_index before delegation.
    fs::write(
        root.join("prompts/worker.prompt.md"),
        "# Worker\n\n## Operations\n\n- `run`: read clock twice.\n",
    )
    .unwrap();
    for flags in [vec!["--files"], vec!["--json"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .current_dir(root)
            .args(["test", "--affected", "--base", "HEAD"])
            .args(&flags)
            .env("PDD_RUNTIME_CLIENT_PATH", root.join("absent"))
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(4), "{out:?}");
        if flags.contains(&"--json") {
            let report: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(report["problems"][0]["code"], "invalid-simulation-binding");
            assert!(report["problems"][0]["message"]
                .as_str()
                .unwrap()
                .contains("simulation.clock.now_ms.cases[0].call_index"));
        } else {
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains("simulation.clock.now_ms.cases[0].call_index"),
                "stderr={stderr}"
            );
        }
    }

    // Valid plural entry_paths scenario is selected cleanly by --affected --files.
    let mut valid_doc = cases["steps"][3]["input"]["doc"].clone();
    let vobj = valid_doc.as_object_mut().unwrap();
    vobj.remove("entry_path");
    vobj.insert(
        "entry_paths".to_string(),
        serde_json::json!(["prompts/worker.prompt.md"]),
    );
    fs::write(root.join("tests/multi.json"), valid_doc.to_string()).unwrap();
    let preview = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(root)
        .args(["test", "--affected", "--base", "HEAD", "--files"])
        .env("PDD_RUNTIME_CLIENT_PATH", root.join("absent"))
        .output()
        .unwrap();
    assert!(preview.status.success(), "{preview:?}");
    assert!(
        String::from_utf8_lossy(&preview.stdout).contains("tests/multi.json"),
        "stdout={}",
        String::from_utf8_lossy(&preview.stdout)
    );
}

#[test]
fn jit_preflight_uses_workspace_root_and_fails_closed_on_policy_or_workspace_errors() {
    let cases: Value = serde_json::from_str(include_str!(
        "../../../../test/runtime/indexed-fixture.json"
    ))
    .unwrap();
    let input = &cases["steps"][0]["input"];

    // Case A: Non-Git workspace uses workspace_root(cwd) and still catches missing call_index
    // before touching Node or the JIT bridge.
    let non_git = tempdir().unwrap();
    let ng_root = non_git.path();
    for dir in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(ng_root.join(dir)).unwrap();
    }
    fs::write(
        ng_root.join("prompts/worker.prompt.md"),
        "# Worker\n\n## Operations\n\n- `run`: read clock.\n",
    )
    .unwrap();
    fs::write(
        ng_root.join("user_stories/worker.md"),
        input["storySource"].as_str().unwrap(),
    )
    .unwrap();
    fs::write(ng_root.join("tests/worker.json"), input["doc"].to_string()).unwrap();
    let ng_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(ng_root)
        .args(["test", "worker", "--jit", "--offline", "--json"])
        .env("PDD_JIT_BRIDGE_PATH", ng_root.join("missing-bridge.mjs"))
        .output()
        .unwrap();
    assert_eq!(ng_out.status.code(), Some(4), "{ng_out:?}");
    let ng_report: Value = serde_json::from_slice(&ng_out.stdout).unwrap();
    assert_eq!(
        ng_report["problems"][0]["code"],
        "invalid-simulation-binding"
    );
    assert!(ng_report["problems"][0]["message"]
        .as_str()
        .unwrap()
        .contains("cases[0].call_index"));

    // Case B: Malformed pdd.json runtime policy fails closed with exit 4 instead of bypassing
    // preflight to bridge lookup (which would exit 2).
    let bad_policy = tempdir().unwrap();
    let bp_root = bad_policy.path();
    init_git_repo(bp_root);
    fs::write(bp_root.join("pdd.json"), r#"{"runtime": "bad"}"#).unwrap();
    let bp_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(bp_root)
        .args(["test", "--jit", "--offline", "--json"])
        .env("PDD_JIT_BRIDGE_PATH", bp_root.join("missing-bridge.mjs"))
        .output()
        .unwrap();
    assert_eq!(bp_out.status.code(), Some(4), "{bp_out:?}");
    let bp_report: Value = serde_json::from_slice(&bp_out.stdout).unwrap();
    assert_eq!(bp_report["ok"], false);
    assert_eq!(bp_report["problems"][0]["path"], "pdd.json");

    // Case C: Malformed pdd-workspace.json fails closed with exit 4 instead of bypassing
    // preflight to bridge lookup (which would exit 2).
    let bad_ws = tempdir().unwrap();
    let bw_root = bad_ws.path();
    init_git_repo(bw_root);
    fs::write(bw_root.join("pdd-workspace.json"), "{not valid json").unwrap();
    let bw_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(bw_root)
        .args(["test", "--jit", "--offline", "--json"])
        .env("PDD_JIT_BRIDGE_PATH", bw_root.join("missing-bridge.mjs"))
        .output()
        .unwrap();
    assert_eq!(bw_out.status.code(), Some(4), "{bw_out:?}");
    let bw_report: Value = serde_json::from_slice(&bw_out.stdout).unwrap();
    assert_eq!(bw_report["ok"], false);
    assert_eq!(bw_report["problems"][0]["path"], "pdd-workspace.json");
}

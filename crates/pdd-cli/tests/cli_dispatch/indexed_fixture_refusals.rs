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

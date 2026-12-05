//! `pdd product graph` through the real binary.

use std::path::Path;
use std::process::Command;

fn pdd(cwd: &Path, args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .output()
        .unwrap()
}

#[test]
fn product_graph_prints_json_in_a_repo_without_product_files() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    std::fs::create_dir_all(root.join("prompts")).unwrap();
    std::fs::write(
        root.join("prompts/app.prompt.md"),
        "# App\n\nDo one thing.\n",
    )
    .unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["add", "-A"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());

    let first = pdd(root, &["product", "graph"]);
    assert_eq!(
        first.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let second = pdd(root, &["product", "graph"]);
    assert_eq!(first.stdout, second.stdout);
    let graph: serde_json::Value = serde_json::from_slice(&first.stdout).unwrap();
    assert_eq!(graph["schema"], "pdd.arch-graph.v1");
    assert_eq!(graph["nodes"][0]["id"], "prompts/app.prompt.md");
    assert_eq!(graph["parts"], serde_json::json!([]));
}

#[test]
fn product_graph_outside_git_exits_2() {
    let tmp = tempfile::tempdir().unwrap();
    let out = pdd(tmp.path(), &["product", "graph"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("pdd product graph needs a Git repository.")
    );
}

#[test]
fn product_draw_draws_then_check_reports_out_of_date_pictures() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    std::fs::create_dir_all(root.join("contracts")).unwrap();
    let contract = "# Things\n\n## Entity map\n\nTo be drawn.\n\n## Records\n\n### Thing\nWriter: app.\n\n| Field | Type | Req | Rules |\n|---|---|---|---|\n| id | text | yes |  |\n";
    std::fs::write(root.join("contracts/things.md"), contract).unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());

    let check = pdd(root, &["product", "draw", "--check"]);
    assert_eq!(check.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&check.stdout).contains("Out of date: contracts/things.md"));
    assert_eq!(
        std::fs::read_to_string(root.join("contracts/things.md")).unwrap(),
        contract
    );

    let drew = pdd(root, &["product", "draw"]);
    assert_eq!(
        drew.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&drew.stderr)
    );
    assert!(String::from_utf8_lossy(&drew.stdout).contains("Drew contracts/things.md"));
    let drawn = std::fs::read_to_string(root.join("contracts/things.md")).unwrap();
    assert!(drawn.contains("```mermaid\nerDiagram\n  Thing {\n    text id\n  }\n```\n"));

    let again = pdd(root, &["product", "draw", "--check"]);
    assert_eq!(again.status.code(), Some(0));
    assert_eq!(
        std::fs::read_to_string(root.join("contracts/things.md")).unwrap(),
        drawn
    );
}

#[test]
fn product_draw_outside_git_exits_2() {
    let tmp = tempfile::tempdir().unwrap();
    let out = pdd(tmp.path(), &["product", "draw"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("pdd product draw needs a Git repository.")
    );
}

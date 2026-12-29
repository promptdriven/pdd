use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn run(root: &Path, program: &str, args: &[&str], code: i32) -> Output {
    let output = Command::new(program)
        .current_dir(root)
        .args(args)
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(code),
        "{program} {args:?}\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn git(root: &Path, args: &[&str]) {
    run(root, "git", args, 0);
}

fn pdd(root: &Path, args: &[&str], code: i32) -> Output {
    run(root, env!("CARGO_BIN_EXE_pdd"), args, code)
}

fn json(root: &Path, args: &[&str], code: i32) -> Value {
    serde_json::from_slice(&pdd(root, args, code).stdout).unwrap()
}

fn write(root: &Path, path: &str, contents: &str) {
    let file = root.join(path);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, contents).unwrap();
}

fn project(root: &Path, name: &str) {
    write(
        root,
        &format!("prompts/{name}.prompt.md"),
        &format!("# {name}\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `label` | `{{}}` | `{{ name: text }}` |\n\n</details>\n\n## Project label\n\n### `label`\n\nReturn `{name}` as the name.\n"),
    );
    write(
        root,
        &format!("user_stories/{name}.md"),
        &format!("# Read the {name} label\n\nAs a developer, I want to read the project label, so that I can identify it.\n\n## Acceptance criteria\n\n1. **show-label** The label says \"{name}\".\n"),
    );
    write(
        root,
        &format!("test/{name}.json"),
        &serde_json::json!({
            "entry_path": format!("prompts/{name}.prompt.md"),
            "steps": [{"id": "read-label", "op": "label", "input": {},
                "checks": {"show-label": [["result", "/name", "=", name]]}}],
        })
        .to_string(),
    );
}

fn init(root: &Path) {
    git(root, &["init", "-q"]);
    write(root, ".gitignore", "");
}

fn commit(root: &Path) {
    git(root, &["add", "."]);
    git(
        root,
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "Fixture",
        ],
    );
}

fn sparse(root: &Path, patterns: &[&str]) {
    let mut args = vec!["sparse-checkout", "set", "--no-cone", "--no-sparse-index"];
    args.extend(patterns);
    git(root, &args);
}

fn lint_counts(root: &Path, count: usize) -> Value {
    let lint = json(root, &["lint", "--json"], 0);
    for field in ["prompts", "stories", "tests"] {
        assert_eq!(lint["counts"][field], count, "{lint:#}");
    }
    assert!(lint["summary_line"].as_str().unwrap().contains("0 errors"));
    lint
}

#[test]
fn full_checkout_and_new_untracked_project() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    init(root);
    project(root, "catalog");
    pdd(root, &["draw"], 0);
    commit(root);
    lint_counts(root, 1);

    sparse(root, &["/.gitignore"]);
    assert!(!root.join("prompts/catalog.prompt.md").exists());
    project(root, "game");
    let lint = lint_counts(root, 1);
    assert!(
        lint["notes"].to_string().contains("4 tracked paths"),
        "{lint:#}"
    );
    assert!(lint["notes"].to_string().contains("full checkout"));

    let fixed = pdd(root, &["lint", "--fix"], 0);
    let stdout = String::from_utf8(fixed.stdout).unwrap();
    assert!(
        stdout.contains(".pdd/cards/game.prompt.svg [prompt-card-sync]"),
        "{stdout}"
    );
    assert!(stdout.contains("0 errors"), "{stdout}");
    assert!(root.join(".pdd/cards/game.prompt.svg").is_file());
    assert!(!root.join(".pdd/cards/catalog.prompt.svg").exists());
    let second = json(root, &["lint", "--fix", "--json"], 0);
    assert_eq!(second["fixes_applied"], serde_json::json!([]));
    pdd(root, &["draw", "--check"], 0);

    git(root, &["sparse-checkout", "disable"]);
    let restored = lint_counts(root, 2);
    assert!(!restored["notes"].to_string().contains("Sparse checkout"));
    pdd(root, &["draw", "--check"], 0);
}

#[test]
fn mixed_scope_filters_inventory_and_preserves_real_failures() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    init(root);
    project(root, "catalog");
    project(root, "game");
    pdd(root, &["draw"], 0);
    commit(root);
    sparse(
        root,
        &[
            "/.gitignore",
            "/prompts/catalog.prompt.md",
            "/user_stories/catalog.md",
            "/test/catalog.json",
            "/.pdd/cards/*.prompt.svg",
        ],
    );
    lint_counts(root, 1);
    let draw = json(root, &["draw", "--check", "--json"], 0);
    assert_eq!(draw["fresh"], 1);
    assert_eq!(draw["sparse_excluded_paths"], 3);
    let status = json(root, &["status", "--files", "--json"], 0);
    assert_eq!(
        status["prompts"],
        serde_json::json!(["prompts/catalog.prompt.md"])
    );
    assert_eq!(
        status["stories"],
        serde_json::json!(["user_stories/catalog.md"])
    );
    assert_eq!(status["tests"], serde_json::json!(["test/catalog.json"]));
    assert_eq!(status["sparse_excluded_paths"], 3);
    for args in [&["status", "--files"][..], &["draw", "--check"][..]] {
        let output = pdd(root, args, 0);
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(text.contains("Sparse checkout"), "{text}");
    }

    for command in ["lint", "draw"] {
        let error = json(root, &[command, "prompts/game.prompt.md", "--json"], 2);
        assert!(error.to_string().contains("sparse checkout"), "{error:#}");
    }
    let prompt = root.join("prompts/catalog.prompt.md");
    let original = fs::read_to_string(&prompt).unwrap();
    fs::write(
        &prompt,
        format!("{original}\n## Dependencies\n\n- [Missing](../contracts/missing.md)\n"),
    )
    .unwrap();
    let broken = json(root, &["lint", "--json"], 1);
    assert!(
        broken["problems"]
            .to_string()
            .contains("contracts/missing.md"),
        "{broken:#}"
    );

    fs::remove_file(&prompt).unwrap();
    let deleted = json(root, &["lint", "--fix", "--json"], 1);
    assert!(
        deleted["problems"].to_string().contains("source-missing"),
        "{deleted:#}"
    );
    assert!(deleted["problems"]
        .to_string()
        .contains("prompts/catalog.prompt.md"));
    assert!(!deleted["problems"]
        .to_string()
        .contains("prompts/game.prompt.md"));
    pdd(root, &["draw", "--check"], 1);

    fs::write(prompt, original).unwrap();
    git(root, &["sparse-checkout", "disable"]);
    lint_counts(root, 2);
    pdd(root, &["draw", "--check"], 0);
}

#[test]
fn excluded_required_paths_are_reported_with_checkout_guidance() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    init(root);
    project(root, "catalog");
    write(root, "contracts/rules.md", "# Rules\n");
    let path = "prompts/catalog.prompt.md";
    let prompt = fs::read_to_string(root.join(path)).unwrap();
    write(
        root,
        path,
        &format!("{prompt}\n## Dependencies\n\n- [Rules](../contracts/rules.md)\n"),
    );
    let story = "user_stories/catalog.md";
    let story_text = fs::read_to_string(root.join(story)).unwrap();
    write(root, story, &format!("{story_text}\nUses: `{path}`\n"));
    pdd(root, &["draw"], 0);
    commit(root);
    lint_counts(root, 1);

    sparse(
        root,
        &["/.gitignore", "/prompts/", "/test/", "/user_stories/"],
    );
    assert!(!root.join("contracts/rules.md").exists());
    let lint = json(root, &["lint", "--json"], 1);
    assert_dependency(&lint["problems"], path, "contracts/rules.md");
    let draw = json(root, &["draw", "--check", "--json"], 1);
    assert_dependency(&draw["cards"], path, ".pdd/cards/catalog.prompt.svg");

    sparse(
        root,
        &["/.gitignore", "/contracts/", "/test/", "/user_stories/"],
    );
    assert!(!root.join(path).exists());
    let lint = json(root, &["lint", "--json"], 1);
    assert_dependency(&lint["problems"], "test/catalog.json", path);
    let status = json(root, &["status", "--files", "--json"], 0);
    assert_dependency(&status["discovery_warnings"], "test/catalog.json", path);
    assert_dependency(&status["discovery_warnings"], story, path);

    sparse(
        root,
        &["/.gitignore", "/contracts/", "/prompts/", "/user_stories/"],
    );
    assert!(!root.join("test/catalog.json").exists());
    let lint = json(root, &["lint", "--json"], 1);
    assert_dependency(
        &lint["problems"],
        "user_stories/catalog.md",
        "test/catalog.json",
    );

    sparse(root, &["/.gitignore", "/contracts/", "/prompts/", "/test/"]);
    assert!(!root.join(story).exists());
    let lint = json(root, &["lint", "--json"], 1);
    assert_dependency(
        &lint["problems"],
        "test/catalog.json",
        "user_stories/catalog.md",
    );

    git(root, &["sparse-checkout", "disable"]);
    lint_counts(root, 1);
}

#[test]
fn unrelated_json_does_not_add_sparse_dependencies() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    init(root);
    project(root, "catalog");
    project(root, "game");
    write(root, "src/game.rs", "// Prompt: prompts/game.prompt.md\n");
    write(
        root,
        "test/metadata.json",
        r#"{"entry_path":"prompts/game.prompt.md"}"#,
    );
    commit(root);
    sparse(
        root,
        &[
            "/.gitignore",
            "/prompts/catalog.prompt.md",
            "/user_stories/catalog.md",
            "/test/catalog.json",
            "/test/metadata.json",
            "/src/game.rs",
        ],
    );
    lint_counts(root, 1);
    let status = json(root, &["status", "--files", "--json"], 0);
    assert_eq!(status["discovery_warnings"], serde_json::json!([]));
    write(
        root,
        "src/game.rs",
        "// Prompt: prompts/never-existed.prompt.md\n",
    );
    let lint = json(root, &["lint", "--json"], 1);
    assert!(
        lint["problems"]
            .to_string()
            .contains("broken-prompt-header"),
        "{lint:#}"
    );
}

fn assert_dependency(value: &Value, source: &str, dependency: &str) {
    let text = value.to_string();
    for expected in [source, dependency, "sparse checkout", "full checkout"] {
        assert!(text.contains(expected), "missing {expected:?} in {value:#}");
    }
}

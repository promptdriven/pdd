//! End-to-end CLI tests for `pdd draw` and `pdd init` `.gitattributes` setup.

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

fn pdd(cwd: &Path, home: &Path, args: &[&str]) -> Out {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("CI")
        .env_remove("GITHUB_ACTIONS")
        .output()
        .unwrap();
    Out {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

#[test]
fn draw_cli_renders_checks_freshness_orphans_skips_helpers_and_supports_json_and_themes() {
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = tmp.path();

    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::write(
        root.join("contracts/world.md"),
        "| Key | Writer |\n|---|---|\n| `items` | `core` |\n",
    )
    .unwrap();
    fs::create_dir_all(root.join("prompts/core")).unwrap();
    fs::write(
        root.join("prompts/core/store.prompt.md"),
        r#"# Store

Keeps items in memory.

![Inputs, outputs and dependencies of core/store](store.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Operations

| Operation | Takes | Returns | Calls |
|---|---|---|---|
| `get` | `id` | [Item](../../contracts/items.md#item) | — |
| `put` | [Item](../../contracts/items.md#item) | `ok` | — |

## Shared state

- `items` — `r/w` — [Item](../../contracts/items.md#item)

## Dependencies

- [Item](../../contracts/items.md#item)

</details>
"#,
    )
    .unwrap();
    fs::write(
        root.join("prompts/core/helper.prompt.md"),
        "# Helper\n\nTiny prose-only helper with no I/O table.\n",
    )
    .unwrap();

    // Check reports the missing card without writing.
    let missing = pdd(root, home.path(), &["draw", "--check"]);
    assert_eq!(missing.code, 1, "{}{}", missing.stdout, missing.stderr);
    assert!(missing.stdout.contains("MISSING"), "{}", missing.stdout);
    assert!(!root.join(".pdd/cards/core/store.prompt.svg").exists());

    // Render with default target -> writes store.prompt.svg, skips helper.prompt.md.
    let drawn = pdd(root, home.path(), &["draw"]);
    assert_eq!(drawn.code, 0, "{}{}", drawn.stdout, drawn.stderr);
    assert!(drawn.stdout.contains("WRITTEN"), "{}", drawn.stdout);
    assert!(drawn.stdout.contains("all cards OK"), "{}", drawn.stdout);
    assert!(root.join(".pdd/cards/core/store.prompt.svg").is_file());
    assert!(!root.join(".pdd/cards/core/helper.prompt.svg").exists());

    let updated = fs::read_to_string(root.join("prompts/core/store.prompt.md")).unwrap();
    assert!(updated.contains(
        "![Inputs, outputs and dependencies of core/store](../../.pdd/cards/core/store.prompt.svg)"
    ));

    let svg = fs::read_to_string(root.join(".pdd/cards/core/store.prompt.svg")).unwrap();
    let doc = roxmltree::Document::parse(&svg).expect("valid XML SVG");
    assert_eq!(doc.root_element().tag_name().name(), "svg");

    // --check --json passes on fresh card.
    let fresh = pdd(root, home.path(), &["draw", "--check", "--json"]);
    assert_eq!(fresh.code, 0, "{}{}", fresh.stdout, fresh.stderr);
    let payload: Value = serde_json::from_str(&fresh.stdout).unwrap();
    assert_eq!(payload["schema_version"], "pdd.draw.v1");
    assert_eq!(payload["ok"], true);
    assert_eq!(payload["fresh"], 1);
    assert_eq!(payload["stale"], 0);
    assert_eq!(payload["missing"], 0);
    assert_eq!(payload["orphan"], 0);
    assert_eq!(payload["skipped"].as_array().unwrap().len(), 1);

    // Mutate SVG -> --check fails with STALE.
    fs::write(root.join(".pdd/cards/core/store.prompt.svg"), "<svg/>").unwrap();
    let stale = pdd(root, home.path(), &["draw", "--check"]);
    assert_eq!(stale.code, 1, "{}{}", stale.stdout, stale.stderr);
    assert!(stale.stdout.contains("STALE"), "{}", stale.stdout);

    // --theme dark --out-dir custom preserves relative path under out_dir.
    let out_dir = root.join("rendered-dark");
    let dark = pdd(
        root,
        home.path(),
        &[
            "draw",
            "prompts/core/store.prompt.md",
            "--theme",
            "dark",
            "--out-dir",
            out_dir.to_str().unwrap(),
        ],
    );
    assert_eq!(dark.code, 0, "{}{}", dark.stdout, dark.stderr);
    let dark_svg = fs::read_to_string(out_dir.join("prompts/core/store.prompt.svg")).unwrap();
    assert!(!dark_svg.contains("@media (prefers-color-scheme:dark)"));
    assert!(dark_svg.contains("#0D1117"));

    // Remove `<details>` table -> --check fails with ORPHAN.
    fs::write(
        root.join("prompts/core/store.prompt.md"),
        "# Store\n\nProse only now.\n",
    )
    .unwrap();
    let orphan = pdd(root, home.path(), &["draw", "--check", "--json"]);
    assert_eq!(orphan.code, 1, "{}{}", orphan.stdout, orphan.stderr);
    let orphan_json: Value = serde_json::from_str(&orphan.stdout).unwrap();
    assert_eq!(orphan_json["ok"], false);
    assert_eq!(orphan_json["orphan"], 1);

    // Nonexistent path exits 2.
    let bad = pdd(root, home.path(), &["draw", "does-not-exist.prompt.md"]);
    assert_eq!(bad.code, 2, "{}{}", bad.stdout, bad.stderr);

    // Help fits <= 80 columns and exits 0.
    let help = pdd(root, home.path(), &["draw", "--help"]);
    assert_eq!(help.code, 0);
    for line in help.stdout.lines() {
        assert!(line.chars().count() <= 80, "line > 80 cols: {line:?}");
    }
}

#[test]
fn draw_cli_verifies_vendored_pocket_prompts_in_ci() {
    let pocket_prompts =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../pdd-draw/tests/fixtures/pocket/prompts");
    assert!(
        pocket_prompts.is_dir(),
        "vendored Pocket fixtures must always exist in CI: {}",
        pocket_prompts.display()
    );
    let home = tempdir().unwrap();
    let out = pdd(
        &pocket_prompts,
        home.path(),
        &[
            "draw",
            "--check",
            "--json",
            pocket_prompts.to_str().unwrap(),
            "--out-dir",
            pocket_prompts.to_str().unwrap(),
        ],
    );
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let payload: Value = serde_json::from_str(&out.stdout).unwrap();
    assert_eq!(payload["ok"], true);
    assert_eq!(payload["fresh"], 8);
    assert_eq!(payload["stale"], 0);
    assert_eq!(payload["missing"], 0);
    assert_eq!(payload["orphan"], 0);
    assert_eq!(payload["failed"], 0);
}

#[test]
fn init_adds_prompt_svg_gitattributes_rule_idempotently() {
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = tmp.path();

    // Existing .gitattributes with CRLF is preserved and rule appended once.
    fs::write(root.join(".gitattributes"), "* text=auto\r\n").unwrap();
    let first = pdd(root, home.path(), &["init"]);
    assert_eq!(first.code, 0, "{}{}", first.stdout, first.stderr);
    assert!(
        first
            .stdout
            .contains("Updated .gitattributes with generated prompt-card rules."),
        "{}",
        first.stdout
    );
    let ga = fs::read_to_string(root.join(".gitattributes")).unwrap();
    assert_eq!(
        ga,
        "* text=auto\r\n*.prompt.svg linguist-generated=true eol=lf\r\n.pdd/cards/** linguist-generated=true eol=lf\r\n"
    );

    // Second run is a no-op and does not duplicate the line.
    let second = pdd(root, home.path(), &["init"]);
    assert_eq!(second.code, 0, "{}{}", second.stdout, second.stderr);
    assert!(
        second.stdout.to_lowercase().contains("no change"),
        "{}",
        second.stdout
    );
    let ga2 = fs::read_to_string(root.join(".gitattributes")).unwrap();
    assert_eq!(ga2, ga);

    // Existing legacy rule without eol=lf is also recognized without duplicating.
    fs::write(
        root.join(".gitattributes"),
        "* text=auto\n*.prompt.svg linguist-generated=true\n",
    )
    .unwrap();
    let third = pdd(root, home.path(), &["init"]);
    assert_eq!(third.code, 0, "{}{}", third.stdout, third.stderr);
    let ga3 = fs::read_to_string(root.join(".gitattributes")).unwrap();
    assert_eq!(ga3, "* text=auto\n*.prompt.svg linguist-generated=true\n.pdd/cards/** linguist-generated=true eol=lf\n");
}

#[test]
fn draw_migrates_tracked_cards_and_warns_for_ignored_destinations() {
    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = tmp.path();
    let git = |args: &[&str]| {
        let output = Command::new("git")
            .args(args)
            .current_dir(root)
            .output()
            .unwrap();
        assert!(output.status.success(), "{args:?}: {:?}", output.stderr);
        String::from_utf8(output.stdout).unwrap()
    };
    git(&["init", "-q"]);
    let source = "# Status\n\n![Inputs, outputs and dependencies of cli/status](status.prompt.svg)\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `status` | `path` | `ready` |\n\n</details>\n";
    let prompt = "prompts/cli/status.prompt.md";
    let sibling = "prompts/cli/status.prompt.svg";
    let card = ".pdd/cards/cli/status.prompt.svg";
    let example = "examples/demo/start.prompt.md";
    fs::create_dir_all(root.join("prompts/cli")).unwrap();
    fs::create_dir_all(root.join("examples/demo")).unwrap();
    fs::write(root.join(prompt), source).unwrap();
    fs::write(
        root.join(example),
        source
            .lines()
            .filter(|line| !line.starts_with("!["))
            .collect::<Vec<_>>()
            .join("\n"),
    )
    .unwrap();
    fs::write(root.join(sibling), [0xff, 0xfe]).unwrap();
    git(&["add", prompt, sibling]);

    let drawn = pdd(root, home.path(), &["draw"]);
    assert_eq!(drawn.code, 0, "{}{}", drawn.stdout, drawn.stderr);
    assert!(!root
        .join(".pdd/cards/examples/demo/start.prompt.svg")
        .exists());
    let explicit = pdd(root, home.path(), &["draw", example]);
    assert_eq!(explicit.code, 0, "{}{}", explicit.stdout, explicit.stderr);
    assert!(root
        .join(".pdd/cards/examples/demo/start.prompt.svg")
        .is_file());
    assert!(root.join(card).is_file());
    assert!(!root.join(sibling).exists());
    assert_eq!(git(&["ls-files", "--", sibling, card]).trim(), card);
    assert_eq!(
        git(&["show", &format!(":{card}")]),
        fs::read_to_string(root.join(card)).unwrap()
    );
    assert!(fs::read_to_string(root.join(prompt))
        .unwrap()
        .contains("](../../.pdd/cards/cli/status.prompt.svg)"));
    assert!(fs::read_to_string(root.join(example))
        .unwrap()
        .contains("](../../.pdd/cards/examples/demo/start.prompt.svg)"));
    let fresh = pdd(root, home.path(), &["draw", "--check"]);
    assert_eq!(fresh.code, 0, "{}{}", fresh.stdout, fresh.stderr);

    // Both directory and per-card rules warn, including for tracked cards.
    let directory_ignore = ".pdd/cards/\n";
    fs::write(root.join(".gitignore"), directory_ignore).unwrap();
    fs::remove_file(root.join(card)).unwrap();
    let ignored_directory = pdd(root, home.path(), &["draw"]);
    assert_eq!(
        ignored_directory.code, 0,
        "{}{}",
        ignored_directory.stdout, ignored_directory.stderr
    );
    assert!(root.join(card).is_file());
    assert!(ignored_directory.stderr.lines().any(|line| line == "Warning: Git ignores .pdd/cards/; update your Git ignore rules so prompt cards can be committed."));
    assert_eq!(
        fs::read_to_string(root.join(".gitignore")).unwrap(),
        directory_ignore
    );
    let ignore = "/.pdd/cards/cli/status.prompt.svg\n";
    fs::write(root.join(".gitignore"), ignore).unwrap();
    fs::remove_file(root.join(card)).unwrap();
    let ignored = pdd(root, home.path(), &["draw", "--json"]);
    assert_eq!(ignored.code, 0, "{}{}", ignored.stdout, ignored.stderr);
    assert!(ignored.stderr.contains("Git ignores .pdd/cards/;"));
    assert!(root.join(card).is_file());
    assert_eq!(fs::read_to_string(root.join(".gitignore")).unwrap(), ignore);

    fs::remove_file(root.join(card)).unwrap();
    let missing = pdd(root, home.path(), &["draw", "--check"]);
    assert_eq!(missing.code, 1, "{}{}", missing.stdout, missing.stderr);
    assert!(missing.stdout.contains("MISSING"));
    assert!(!root.join(card).exists());
}

#[cfg(unix)]
#[test]
fn draw_maps_explicit_paths_from_a_symlinked_worktree() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = tmp.path().join("repo");
    let alias = tmp.path().join("alias");
    fs::create_dir_all(root.join("prompts")).unwrap();
    symlink(&root, &alias).unwrap();
    let git = |args: &[&str]| {
        let output = Command::new("git")
            .args(args)
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(output.status.success(), "{args:?}: {:?}", output.stderr);
        String::from_utf8(output.stdout).unwrap()
    };
    git(&["init", "-q"]);

    let prompt = "prompts/status.prompt.md";
    let sibling = "prompts/status.prompt.svg";
    let card = ".pdd/cards/status.prompt.svg";
    fs::write(
        root.join(prompt),
        "# Status\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `status` | `path` | `ready` |\n\n</details>\n",
    )
    .unwrap();
    fs::write(root.join(sibling), "<svg/>\n").unwrap();
    git(&["add", "--", prompt, sibling]);

    let explicit = alias.join(prompt);
    let drawn = pdd(&alias, home.path(), &["draw", explicit.to_str().unwrap()]);
    assert_eq!(drawn.code, 0, "{}{}", drawn.stdout, drawn.stderr);
    assert!(root.join(card).is_file());
    assert!(!root.join(sibling).exists());
    assert_eq!(git(&["ls-files", "--", sibling, card]).trim(), card);

    let checked = pdd(&alias, home.path(), &["draw", "--check", prompt]);
    assert_eq!(checked.code, 0, "{}{}", checked.stdout, checked.stderr);
    fs::remove_file(root.join(prompt)).unwrap();
    let scope = alias.join("prompts");
    let orphan = pdd(
        &alias,
        home.path(),
        &["draw", "--check", scope.to_str().unwrap()],
    );
    assert_eq!(orphan.code, 1, "{}{}", orphan.stdout, orphan.stderr);
    assert!(orphan.stdout.contains("ORPHAN"), "{}", orphan.stdout);
}

const STATUS_PROMPT: &str = "# Status\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `status` | `path` | `ready` |\n\n</details>\n";
const PROJECT_IGNORE: &str =
    "*\n!/cards/\n!/cards/**\n!/records/\n!/records/**\n!/live-test.md\n!.gitignore\n";

fn git_ok(cwd: &Path, args: &[&str]) {
    let output = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn put(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

#[test]
fn external_draw_migrates_a_card_inside_its_git_worktree() {
    let repo = tempdir().unwrap();
    let outside = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git_ok(root, &["init", "-q"]);
    let linked = STATUS_PROMPT.replace(
        "<details>",
        "![Inputs, outputs and dependencies of art/a](../art/a.prompt.svg)\n\n![Inputs, outputs & dependencies of Edited](a.prompt.svg) Keep this prose.\n\n<details>",
    );
    put(root, "prompts/a.prompt.md", &linked);
    put(root, "prompts/a.prompt.svg", "<svg/>\n");
    git_ok(root, &["add", "--", "prompts/a.prompt.svg"]);

    let prompt = root.join("prompts/a.prompt.md");
    let result = pdd(
        outside.path(),
        home.path(),
        &["draw", prompt.to_str().unwrap()],
    );
    assert_eq!(result.code, 0, "{}{}", result.stdout, result.stderr);
    assert!(root.join(".pdd/cards/a.prompt.svg").is_file());
    assert!(!root.join("prompts/a.prompt.svg").exists());
    assert!(fs::read_dir(outside.path()).unwrap().next().is_none());
    let updated = fs::read_to_string(&prompt).unwrap();
    assert!(updated.contains("](../.pdd/cards/a.prompt.svg) Keep this prose."));
    assert!(updated.contains("![Inputs, outputs and dependencies of art/a](../art/a.prompt.svg)"));
    assert_eq!(updated.matches("![").count(), 2);
    git_ok(
        root,
        &[
            "ls-files",
            "--error-unmatch",
            "--",
            ".pdd/cards/a.prompt.svg",
        ],
    );
}

#[test]
fn draw_and_init_upgrade_only_known_project_ignore_formats() {
    let home = tempdir().unwrap();
    let repo = tempdir().unwrap();
    let root = repo.path();
    git_ok(root, &["init", "-q"]);
    put(root, "prompts/a.prompt.md", STATUS_PROMPT);

    for command in ["draw", "init"] {
        for newline in ["\n", "\r\n"] {
            for legacy in ["*\n", "*\n!/cards/\n!/cards/**\n"] {
                put(root, ".pdd/.gitignore", &legacy.replace('\n', newline));
                let result = pdd(root, home.path(), &[command]);
                assert_eq!(
                    result.code, 0,
                    "{command}: {}{}",
                    result.stdout, result.stderr
                );
                let expected = PROJECT_IGNORE.replace('\n', newline);
                assert_eq!(
                    fs::read_to_string(root.join(".pdd/.gitignore")).unwrap(),
                    expected
                );
                let again = pdd(root, home.path(), &[command]);
                assert_eq!(again.code, 0, "{}{}", again.stdout, again.stderr);
                assert!(
                    !again.stderr.contains("has custom rules"),
                    "{}",
                    again.stderr
                );
                assert_eq!(
                    fs::read_to_string(root.join(".pdd/.gitignore")).unwrap(),
                    expected
                );
            }
        }
        git_ok(
            root,
            &["add", "--", ".pdd/.gitignore", ".pdd/cards/a.prompt.svg"],
        );
        let custom = "*\n# project rules\n!/cards/\n!/cards/**\n";
        put(root, ".pdd/.gitignore", custom);
        let result = pdd(root, home.path(), &[command]);
        assert_eq!(result.code, 0, "{}{}", result.stdout, result.stderr);
        assert!(
            result.stderr.contains(".pdd/.gitignore has custom rules"),
            "{}",
            result.stderr
        );
        assert_eq!(
            fs::read_to_string(root.join(".pdd/.gitignore")).unwrap(),
            custom
        );
    }
}

#[test]
fn draw_default_discovery_and_legacy_orphans() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git_ok(root, &["init", "-q"]);
    put(root, ".gitignore", "ignored/\nprompts/local*.prompt.*\n");
    let excluded = [
        "examples/demo.prompt.md",
        "test/fixtures/demo.prompt.md",
        "vendor/demo.prompt.md",
        "dist/demo.prompt.md",
        "build/demo.prompt.md",
        "target/demo.prompt.md",
        "ignored/demo.prompt.md",
        "prompts/local.prompt.md",
    ];
    for path in excluded {
        put(root, path, STATUS_PROMPT);
    }
    put(root, "prompts/a.prompt.md", STATUS_PROMPT);
    put(root, "prompts/local.prompt.svg", "<svg/>\n");
    let result = pdd(root, home.path(), &["draw", "--json"]);
    assert_eq!(result.code, 0, "{}{}", result.stdout, result.stderr);
    let report: Value = serde_json::from_str(&result.stdout).unwrap();
    assert_eq!(report["written"], 1);
    for path in excluded {
        assert_eq!(fs::read_to_string(root.join(path)).unwrap(), STATUS_PROMPT);
    }
    put(root, "prompts/orphan/old.prompt.svg", "<svg/>\n");
    put(root, "prompts/empty.prompt.md", "# No card\n");
    put(root, "prompts/empty.prompt.svg", "<svg/>\n");
    let checked = pdd(root, home.path(), &["draw", "--check"]);
    assert_eq!(checked.code, 1, "{}{}", checked.stdout, checked.stderr);
    assert_eq!(
        checked.stdout.matches("ORPHAN").count(),
        2,
        "{}",
        checked.stdout
    );
    assert!(
        checked.stdout.contains("run pdd draw"),
        "{}",
        checked.stdout
    );
    assert!(root.join("prompts/orphan/old.prompt.svg").is_file());
}

#[test]
fn explicit_draw_rejects_collision_before_touching_an_existing_card() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git_ok(root, &["init", "-q"]);
    put(root, "prompts/a/x.prompt.md", STATUS_PROMPT);
    put(root, "prompts/prompts/a/x.prompt.md", STATUS_PROMPT);
    let nested = pdd(
        root,
        home.path(),
        &["draw", "prompts/prompts/a/x.prompt.md"],
    );
    assert_eq!(nested.code, 0, "{}{}", nested.stdout, nested.stderr);
    assert!(root.join(".pdd/cards/prompts/a/x.prompt.svg").is_file());
    let first = pdd(root, home.path(), &["draw", "prompts/a/x.prompt.md"]);
    assert_eq!(first.code, 0, "{}{}", first.stdout, first.stderr);
    let card = root.join(".pdd/cards/a/x.prompt.svg");
    let svg = fs::read(&card).unwrap();
    let other = STATUS_PROMPT.replace("Status", "Other");
    put(root, "a/x.prompt.md", &other);
    for args in [
        vec!["draw", "a/x.prompt.md"],
        vec!["draw", "prompts/a/x.prompt.md", "a/x.prompt.md"],
    ] {
        let result = pdd(root, home.path(), &args);
        assert_eq!(result.code, 2, "{}{}", result.stdout, result.stderr);
        assert!(
            result.stderr.contains("output path collision"),
            "{}",
            result.stderr
        );
        assert_eq!(fs::read(&card).unwrap(), svg);
        assert_eq!(
            fs::read_to_string(root.join("a/x.prompt.md")).unwrap(),
            other
        );
    }
}

#[test]
fn missing_generated_card_is_a_lint_warning_and_untracked_card_is_visible() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git_ok(root, &["init", "-q"]);
    put(root, "prompts/a.prompt.md", STATUS_PROMPT);
    let drawn = pdd(root, home.path(), &["draw"]);
    assert_eq!(drawn.code, 0, "{}{}", drawn.stdout, drawn.stderr);
    let present = pdd(root, home.path(), &["lint", "--json"]);
    assert_eq!(present.code, 0, "{}{}", present.stdout, present.stderr);
    assert!(
        !present.stdout.contains("prompt-card-missing"),
        "{}",
        present.stdout
    );

    fs::remove_file(root.join(".pdd/cards/a.prompt.svg")).unwrap();
    let missing = pdd(root, home.path(), &["lint", "--no-fix", "--json"]);
    assert_eq!(missing.code, 0, "{}{}", missing.stdout, missing.stderr);
    assert!(
        !root.join(".pdd/cards/a.prompt.svg").exists(),
        "read-only --no-fix must not write missing card"
    );
    let missing_json: Value = serde_json::from_str(&missing.stdout).unwrap();
    let card_finding = missing_json["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["code"].as_str() == Some("prompt-card-missing"))
        .unwrap_or_else(|| panic!("expected prompt-card-missing in {}", missing.stdout));
    assert_eq!(card_finding["severity"].as_str(), Some("info"));
    assert_eq!(missing_json["warnings"], serde_json::json!([]));
    assert!(
        missing.stdout.contains("run pdd draw"),
        "{}",
        missing.stdout
    );
    let plain = pdd(
        root,
        home.path(),
        &["lint", "--no-fix", "--fail-on-warning"],
    );
    assert_eq!(plain.code, 0, "{}{}", plain.stdout, plain.stderr);
    assert!(
        plain
            .stdout
            .contains("Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this."),
        "{}",
        plain.stdout
    );
    assert!(
        !plain.stdout.contains("[prompt-card-missing]"),
        "local --no-fix lint must collapse per-file card drift into 1 Info line: {}",
        plain.stdout
    );
    // Plain local `pdd lint` auto-restores the missing card cleanly by default.
    let auto_fixed = pdd(root, home.path(), &["lint", "--json"]);
    assert_eq!(
        auto_fixed.code, 0,
        "{}{}",
        auto_fixed.stdout, auto_fixed.stderr
    );
    assert!(
        root.join(".pdd/cards/a.prompt.svg").is_file(),
        "default local lint must restore missing card"
    );
    let auto_json: Value = serde_json::from_str(&auto_fixed.stdout).unwrap();
    assert!(
        auto_json["fixes_applied"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "prompt-card-sync"),
        "{auto_json:#}"
    );
    fs::remove_file(root.join(".pdd/cards/a.prompt.svg")).unwrap();
    let broken = fs::read_to_string(root.join("prompts/a.prompt.md")).unwrap()
        + "\n[Other](missing.prompt.md)\n";
    put(root, "prompts/a.prompt.md", &broken);
    let other = pdd(root, home.path(), &["lint", "--json"]);
    assert_eq!(other.code, 1, "{}{}", other.stdout, other.stderr);
    assert!(
        other.stdout.contains("broken-relative-link"),
        "{}",
        other.stdout
    );
}

#[test]
fn draw_resolves_multiple_external_project_folders() {
    let workspace = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = workspace.path();
    let first = root.join("one");
    let second = root.join("two");
    put(&first, "prompts/a.prompt.md", STATUS_PROMPT);
    put(&second, "pdd.json", "{}");
    put(&second, "modules/a.prompt.md", STATUS_PROMPT);
    put(&second, ".gitignore", "local.prompt.md\n");
    put(&second, "modules/local.prompt.md", STATUS_PROMPT);

    let inputs = [first.join("prompts"), second.join("modules")];
    let result = pdd(
        root,
        home.path(),
        &[
            "draw",
            inputs[0].to_str().unwrap(),
            inputs[1].to_str().unwrap(),
        ],
    );
    assert_eq!(result.code, 0, "{}{}", result.stdout, result.stderr);
    assert!(first.join(".pdd/cards/a.prompt.svg").is_file());
    assert!(second.join(".pdd/cards/modules/a.prompt.svg").is_file());
    assert!(!second.join(".pdd/cards/modules/local.prompt.svg").exists());
    assert!(!root.join(".pdd").exists());
}

#[test]
fn draw_uses_stored_path_spelling_on_case_insensitive_filesystems() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    put(root, "prompts/Api/a.prompt.md", STATUS_PROMPT);
    let alias = root.join("PROMPTS/api/a.prompt.md");
    if !alias.is_file() {
        put(root, "prompts/api/a.prompt.md", STATUS_PROMPT);
        let result = pdd(root, home.path(), &["draw"]);
        assert_eq!(result.code, 0, "{}{}", result.stdout, result.stderr);
        assert!(root.join(".pdd/cards/Api/a.prompt.svg").is_file());
        assert!(root.join(".pdd/cards/api/a.prompt.svg").is_file());
        return;
    }
    let canonical = root.join("prompts/Api/a.prompt.md");
    let args = [
        "draw",
        "--json",
        alias.to_str().unwrap(),
        canonical.to_str().unwrap(),
    ];
    let result = pdd(root, home.path(), &args);
    assert_eq!(result.code, 0, "{}{}", result.stdout, result.stderr);
    let report: Value = serde_json::from_str(&result.stdout).unwrap();
    assert_eq!(report["written"], 1);
    assert_eq!(report["cards"].as_array().unwrap().len(), 1);
    assert!(report["cards"][0]["prompt_path"]
        .as_str()
        .unwrap()
        .contains("Api"));
    assert!(fs::read_to_string(canonical)
        .unwrap()
        .contains("/.pdd/cards/Api/a.prompt.svg"));
    put(root, "api/a.prompt.md", STATUS_PROMPT);
    let collision = pdd(root, home.path(), &["draw", "api/a.prompt.md"]);
    assert_eq!(
        collision.code, 2,
        "{}{}",
        collision.stdout, collision.stderr
    );
    assert!(collision.stderr.contains("output path collision"));
}

#[test]
fn failed_or_check_only_draw_leaves_legacy_ignore_unchanged() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git_ok(root, &["init", "-q"]);
    put(root, ".pdd/.gitignore", "*\n");
    put(root, "prompts/a.prompt.md", STATUS_PROMPT);

    let check = pdd(root, home.path(), &["draw", "--check"]);
    assert_eq!(check.code, 1, "{}{}", check.stdout, check.stderr);
    assert!(check.stdout.contains("MISSING"));
    assert_eq!(fs::read(root.join(".pdd/.gitignore")).unwrap(), b"*\n");

    put(
        root,
        "prompts/a.prompt.md",
        &STATUS_PROMPT.replace("</details>", ""),
    );
    let failure = pdd(root, home.path(), &["draw"]);
    assert_eq!(failure.code, 1, "{}{}", failure.stdout, failure.stderr);
    assert!(failure.stdout.contains("FAILED"));
    assert_eq!(fs::read(root.join(".pdd/.gitignore")).unwrap(), b"*\n");
    assert!(!root.join(".pdd/cards/a.prompt.svg").exists());
}

#[test]
fn draw_check_is_compact_by_default_and_shows_telemetry_table_with_verbose() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    put(root, "prompts/a.prompt.md", STATUS_PROMPT);

    let drawn = pdd(root, home.path(), &["draw"]);
    assert_eq!(drawn.code, 0, "{}{}", drawn.stdout, drawn.stderr);

    let compact = pdd(root, home.path(), &["draw", "--check"]);
    assert_eq!(compact.code, 0, "{}{}", compact.stdout, compact.stderr);
    assert!(
        compact
            .stdout
            .contains("Draw check OK: 1 card valid and fresh."),
        "{}",
        compact.stdout
    );
    assert!(
        !compact.stdout.contains("below P / C / S / ports"),
        "default --check must hide 10-column telemetry table:\n{}",
        compact.stdout
    );

    let verbose = pdd(root, home.path(), &["draw", "--check", "--verbose"]);
    assert_eq!(verbose.code, 0, "{}{}", verbose.stdout, verbose.stderr);
    assert!(
        verbose.stdout.contains("below P / C / S / ports"),
        "verbose --check must show 10-column telemetry table:\n{}",
        verbose.stdout
    );
    assert!(
        verbose.stdout.contains("all cards OK"),
        "{}",
        verbose.stdout
    );
}

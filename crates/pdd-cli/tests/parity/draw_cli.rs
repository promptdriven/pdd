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

    // Per-card ignore rules should also warn, including already tracked cards.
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

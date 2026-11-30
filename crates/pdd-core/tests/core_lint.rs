use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;
use tempfile::TempDir;

use pdd_core::core::story_lint::lint_story;
use pdd_core::core::svg_lint::{
    lint_screen_design, lint_svg_document, ScreenAppMapInput, ScreenEntryInput,
};

fn pdd_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_pdd-core"))
}

fn run_git(cwd: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git failed");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn init_git_repo() -> TempDir {
    let dir = TempDir::new().unwrap();
    run_git(dir.path(), &["init", "-b", "main"]);
    run_git(dir.path(), &["config", "user.name", "Test"]);
    run_git(dir.path(), &["config", "user.email", "test@example.com"]);
    dir
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    if let Some(p) = full.parent() {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(full, content).unwrap();
}

fn run_pdd(cwd: &Path, args: &[&str]) -> std::process::Output {
    Command::new(pdd_bin())
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("pdd-core failed")
}

#[test]
fn lint_real_repo_clean_structural_errors_warnings_diff_and_unmatched() {
    let repo = init_git_repo();
    let root = repo.path();
    let root_canon = fs::canonicalize(root)
        .unwrap()
        .to_string_lossy()
        .to_string();

    // AC1: Clean repo
    write_file(
        root,
        "prompts/pay.prompt.md",
        "# Pay\n\nOwn `src/pay.rs`.\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay.prompt.md\n\npub const PAY: i32 = 1;\n",
    );
    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-m", "clean base"]);

    let out_clean = run_pdd(root, &["lint", "--json"]);
    assert_eq!(out_clean.status.code(), Some(0));
    let vc: Value = serde_json::from_slice(&out_clean.stdout).unwrap();
    assert_eq!(vc["schema_version"], "pdd.local-lint.v1");
    assert_eq!(vc["ok"], true);
    assert_eq!(vc["exit_code"], 0);
    assert_eq!(vc["local_only"], true);
    assert_eq!(vc["counts"]["prompts"], 1);
    assert_eq!(vc["problems"], serde_json::json!([]));
    assert_eq!(vc["warnings"], serde_json::json!([]));
    assert_eq!(
        vc["summary_line"],
        "Lint OK: 1 prompt(s), 0 story/scenario(s), 0 app-map(s), 0 drawing(s) validated offline (0 errors, 0 warnings)"
    );
    let _ = &root_canon;

    // AC5: unmatched target exits 2
    let out_unmatched = run_pdd(root, &["lint", "no-such-story.md", "--json"]);
    assert_eq!(out_unmatched.status.code(), Some(2));
    let vu: Value = serde_json::from_slice(&out_unmatched.stdout).unwrap();
    assert_eq!(vu["unmatched"], serde_json::json!(["no-such-story.md"]));

    // AC3: advisory cycle warning alone exits 0
    write_file(
        root,
        "prompts/a.prompt.md",
        "# A\n\n## Dependencies\n\n- [B](b.prompt.md)\n",
    );
    write_file(
        root,
        "prompts/b.prompt.md",
        "# B\n\n## Dependencies\n\n- [A](a.prompt.md)\n",
    );
    let out_warn = run_pdd(root, &["lint", "--json"]);
    assert_eq!(out_warn.status.code(), Some(0));
    let vw: Value = serde_json::from_slice(&out_warn.stdout).unwrap();
    assert_eq!(vw["ok"], true);
    assert_eq!(vw["problems"], serde_json::json!([]));
    assert!(vw["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|w| w.as_str().unwrap().contains("prompt-dependency-cycle")));

    // AC2: broken header, broken dependency link, inverted native-only dependency, invalid frontmatter
    write_file(
        root,
        "prompts/shell.prompt.md",
        "---\nkind: native-only\nreason: OS socket\n---\n# Shell\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "prompts/bad_fm.prompt.md",
        "---\nkind: unknown-kind\n---\n# Bad\n",
    );
    write_file(
        root,
        "prompts/pay.prompt.md",
        "# Pay\n\n## Dependencies\n\n- [Missing](missing.prompt.md)\n- [Shell](shell.prompt.md)\n",
    );
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/gone.prompt.md\n\npub const PAY: i32 = 1;\n",
    );
    let out_broken = run_pdd(root, &["lint", "--local", "--json"]);
    assert_eq!(out_broken.status.code(), Some(1));
    let stdout_b = String::from_utf8_lossy(&out_broken.stdout);
    let vb: Value = serde_json::from_str(&stdout_b).unwrap();
    assert_eq!(vb["ok"], false);
    assert!(stdout_b.contains("broken-prompt-header"));
    assert!(stdout_b.contains("broken-dependency-link"));
    assert!(stdout_b.contains("inverted-native-only-dependency"));
    assert!(stdout_b.contains("prompt-frontmatter-invalid"));

    // AC4: --diff catches diff-focus-only and diff-conflict-marker
    // Reset broken prompts so diff spotlight errors stand out cleanly
    run_git(
        root,
        &["checkout", "--", "prompts/pay.prompt.md", "src/pay.rs"],
    );
    let _ = fs::remove_file(root.join("prompts/bad_fm.prompt.md"));
    write_file(
        root,
        "tests/pay_test.js",
        "import test from 'node:test';\ntest.only('pay', () => {});\n",
    );
    write_file(
        root,
        "src/conflict.rs",
        "<<<<<<< HEAD\npub fn a() {}\n=======\npub fn b() {}\n>>>>>>> main\n",
    );
    let out_diff = run_pdd(root, &["lint", "--diff", "main", "--json"]);
    assert_eq!(out_diff.status.code(), Some(1));
    let diff_str = String::from_utf8_lossy(&out_diff.stdout);
    assert!(diff_str.contains("diff-focus-only"));
    assert!(diff_str.contains("diff-conflict-marker"));
}

#[test]
fn story_lint_all_rules_and_runner_command_stripping() {
    let vis = ["prompts/ok.prompt.md".to_string()].into_iter().collect();

    // Clean grounded Story with runner command should have 0 problems
    let clean = "# Checkout\n\nAs a shopper, I want receipts.\n\n## Acceptance criteria\n\n1. Running `cargo test` exits with code 0 and prints \"ok\".\n";
    let r_clean = lint_story("user_stories/checkout.md", clean, true, Some(&vis));
    assert!(r_clean.ok, "unexpected problems: {:?}", r_clean.problems);

    // Generic role, vague criterion, broken prompt ref, > 6 criteria
    let bad = "\
# Checkout\n\
\n\
As a user, I want checkout.\n\
See [Missing](../prompts/missing.prompt.md).\n\
\n\
## Acceptance criteria\n\
\n\
1. Running `pdd-core lint` works correctly.\n\
2. Prints \"2\".\n\
3. Prints \"3\".\n\
4. Prints \"4\".\n\
5. Prints \"5\".\n\
6. Prints \"6\".\n\
7. Prints \"7\".\n";
    let r_bad = lint_story("user_stories/checkout.md", bad, true, Some(&vis));
    let codes: Vec<&str> = r_bad.problems.iter().map(|p| p.code.as_str()).collect();
    assert!(codes.contains(&"story-generic-role"));
    assert!(codes.contains(&"story-broken-prompt-ref"));
    assert!(codes.contains(&"story-vague-criterion"));
    assert!(codes.contains(&"story-bloated-criteria"));
}

#[test]
fn svg_lint_all_five_story_criteria_xml_security_and_screen_design() {
    // AC1: clean wireframe
    let clean = lint_svg_document(
        "prompts/board.prompt.md",
        "# Board\n\n## Appearance\n\n`header` bar shows Status.\nUse `<button id=\"refresh\">Refresh</button>`.\n",
        "prompts/views/board__main.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 200\"><rect width=\"400\" height=\"200\" fill=\"#fff\"/><g id=\"header\"><rect x=\"10\" y=\"10\" width=\"380\" height=\"40\"/><text x=\"20\" y=\"35\">Status</text></g><g id=\"refresh\"><rect x=\"10\" y=\"70\" width=\"120\" height=\"40\"/><text x=\"20\" y=\"95\">Refresh</text></g></svg>",
        false,
    );
    assert!(clean.ok && clean.warnings.is_empty());

    // AC2: malformed XML & missing viewBox & unsafe <script> / onclick
    let bad_xml = lint_svg_document(
        "prompts/board.prompt.md",
        "# Board\n",
        "prompts/views/bad.ui.svg",
        "<svg><rect></svg>",
        false,
    );
    assert!(!bad_xml.ok && bad_xml.warnings[0].contains("drawing:"));

    let no_vb = lint_svg_document(
        "prompts/board.prompt.md",
        "# Board\n",
        "prompts/views/novb.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\"><rect width=\"10\" height=\"10\"/></svg>",
        false,
    );
    assert!(!no_vb.ok && no_vb.warnings[0].contains("viewBox:"));

    let xss = lint_svg_document(
        "prompts/board.prompt.md",
        "# Board\n",
        "prompts/views/xss.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\"><script>alert(1)</script><rect onclick=\"x()\" width=\"10\" height=\"10\"/></svg>",
        false,
    );
    assert!(!xss.ok && xss.warnings.len() >= 2);

    // AC3: overlap & out-of-bounds
    let geom = lint_svg_document(
        "prompts/board.prompt.md",
        "# Board\n\n## Appearance\n\n`card-a`, `card-b`, `footer`.\n",
        "prompts/views/overlap.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 200 100\"><rect id=\"card-a\" x=\"10\" y=\"10\" width=\"80\" height=\"40\"/><rect id=\"card-b\" x=\"50\" y=\"20\" width=\"80\" height=\"40\"/><rect id=\"footer\" x=\"150\" y=\"80\" width=\"80\" height=\"40\"/></svg>",
        false,
    );
    assert_eq!(geom.warnings.len(), 2);
    assert!(geom.warnings[0].contains("bounds #footer"));
    assert!(geom.warnings[1].contains("overlap #card-a / #card-b"));

    // AC4: non-control attrs & negation ignored; missing button warned
    let ctrl = lint_svg_document(
        "prompts/board.prompt.md",
        "# Board\n\n<div id=\"app-shell\" class=\"app\" role=\"status\"><button id=\"refresh\">Refresh</button><button id=\"sign-out\">Sign out</button></div>\nNo button shows \"Loading...\".\n",
        "prompts/views/controls.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 200\"><g id=\"refresh\"><rect x=\"10\" y=\"10\" width=\"100\" height=\"40\"/><text x=\"20\" y=\"35\">Refresh</text></g></svg>",
        false,
    );
    assert_eq!(ctrl.warnings.len(), 2);
    assert!(ctrl.warnings[0].contains("Sign out"));
    assert!(ctrl.warnings[1].contains("sign-out"));

    // AC5: reverse label & region check
    let rev = lint_svg_document(
        "prompts/board.prompt.md",
        "# Board\n\nTrack score data.\n",
        "prompts/views/reverse.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 200\"><g id=\"score-box\"><rect x=\"10\" y=\"10\" width=\"100\" height=\"40\"/><text x=\"20\" y=\"35\">READY</text></g></svg>",
        false,
    );
    assert_eq!(rev.warnings.len(), 2);
    assert!(rev.warnings[0].contains("label \"READY\""));
    assert!(rev.warnings[1].contains("region #score-box"));

    // HTML screen design stylesheet check
    let app_maps = vec![ScreenAppMapInput {
        path: "app-map.json".to_string(),
        screens: vec![ScreenEntryInput {
            prompt_path: "prompts/board.prompt.md".to_string(),
            source: "operation".to_string(),
            format: "html".to_string(),
            stylesheets: vec!["public/app.css".to_string()],
        }],
    }];
    let mut stylesheets = BTreeMap::new();
    stylesheets.insert(
        "public/app.css".to_string(),
        Some(".card-panel { color: red; }\n".to_string()),
    );
    let mut prompts = BTreeMap::new();
    prompts.insert(
        "prompts/board.prompt.md".to_string(),
        "# Board\n\n![board](views/board.ui.svg)\n".to_string(),
    );
    let sd_warns = lint_screen_design(&app_maps, &stylesheets, &prompts);
    assert_eq!(sd_warns.len(), 1);
}

#[test]
fn diff_spotlight_ignores_focus_markers_inside_string_literals_and_catches_real_calls() {
    use pdd_core::core::lint::diff_spotlight::analyze_diff_spotlight;

    let mut added = BTreeMap::new();
    added.insert(
        "tests/fixture_test.rs".to_string(),
        vec![
            (1, "let sample = \"test.only('x', () => {})\";".to_string()),
            (2, "// test.only('commented', () => {})".to_string()),
        ],
    );
    let clean = analyze_diff_spotlight(
        Some("main".to_string()),
        vec!["tests/fixture_test.rs".to_string()],
        vec![],
        vec![],
        &BTreeMap::new(),
        &added,
        &BTreeMap::new(),
        &[],
    );
    assert!(
        clean.ok && clean.errors.is_empty(),
        "got: {:?}",
        clean.errors
    );

    let mut real_added = BTreeMap::new();
    real_added.insert(
        "tests/real_test.js".to_string(),
        vec![(2, "test.only('pay', () => {});".to_string())],
    );
    let caught = analyze_diff_spotlight(
        Some("main".to_string()),
        vec!["tests/real_test.js".to_string()],
        vec![],
        vec![],
        &BTreeMap::new(),
        &real_added,
        &BTreeMap::new(),
        &[],
    );
    assert!(!caught.ok);
    assert!(caught.errors[0].contains("diff-focus-only"));

    // Pure assertion deletion with 0 added lines MUST still trigger [assertionDrops]
    let mut pure_removed = BTreeMap::new();
    pure_removed.insert(
        "tests/drop_test.rs".to_string(),
        vec![
            (10, "assert_eq!(a, 1);".to_string()),
            (11, "assert_eq!(b, 2);".to_string()),
        ],
    );
    let dropped = analyze_diff_spotlight(
        Some("main".to_string()),
        vec!["tests/drop_test.rs".to_string()],
        vec![],
        vec![],
        &BTreeMap::new(),
        &BTreeMap::new(),
        &pure_removed,
        &[],
    );
    assert!(
        dropped
            .test_integrity_issues
            .iter()
            .any(|m| m.contains("[assertionDrops]")),
        "expected [assertionDrops], got: {:?}",
        dropped.test_integrity_issues
    );

    // Non-ASCII unmatched lint target must never panic in stem_of
    let repo = init_git_repo();
    write_file(repo.path(), "prompts/a.prompt.md", "# A\n");
    let out_utf8 = run_pdd(repo.path(), &["lint", "abcdé123456789", "--json"]);
    assert_eq!(out_utf8.status.code(), Some(2));
}

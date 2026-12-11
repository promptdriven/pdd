//! Rust ports of JS discovery and scenario-compile tests that guard user-visible behavior:
//! test/tests-found-by-name.test.mjs, test/test-paths-3631.test.mjs (core rows),
//! test/scenario-compile.test.mjs, test/scenario-compile-patch-null.test.mjs,
//! test/crlf-story-criteria.test.mjs, test/fakes-examples.test.mjs (compile part),
//! test/polyglot-orphan-test-json.test.mjs and test/redteam-hardening.test.mjs (discovery parts).

use pdd_core::discovery::{
    discover_project, has_acceptance, match_tests, preflight_test_problems, select_tests,
    DiscoveredProject, NO_TESTS,
};
use pdd_core::ownership::is_test_owned_path;
use pdd_core::scenario::checks::PatchNullWarning;
use pdd_core::scenario::criteria::bind_scenario_criteria_text;
use pdd_core::scenario::{
    compile_scenario, compile_scenario_text, criterion_content_id, extract_story_criteria,
    numbered_story_criteria, V1_SCENARIO_SCHEMA,
};
use pdd_core::verify_paths::{
    is_production_surface_file, match_verify_paths_with_context, parse_verify_config,
    MatchVerifyPathsContext,
};
use serde_json::{json, Value};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

fn fixture(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

fn git(root: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.com")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn put(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// Harbor Story text with a new title.
fn story(title: &str) -> String {
    fs::read_to_string(fixture("test/fixtures/harbor/user_stories/place-order.md"))
        .unwrap()
        .replace("# Place a coffee order", &format!("# {title}"))
}

/// Harbor test with a new story_path.
fn scenario(story_path: &str) -> String {
    let mut doc: Value = serde_json::from_str(
        &fs::read_to_string(fixture("test/fixtures/harbor/tests/place-order.json")).unwrap(),
    )
    .unwrap();
    doc["story_path"] = json!(story_path);
    serde_json::to_string_pretty(&doc).unwrap()
}

/// A Git repo with the Harbor prompt and the given files (committed).
fn repo_with(files: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let prompt = fs::read_to_string(fixture(
        "test/fixtures/harbor/prompts/place_order.prompt.md",
    ))
    .unwrap();
    put(root, "prompts/place_order.prompt.md", &prompt);
    for (rel, text) in files {
        put(root, rel, text);
    }
    git(root, &["init", "-q"]);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "init"]);
    dir
}

fn found(root: &Path) -> DiscoveredProject {
    discover_project(root, true).expect("discover")
}

fn test_rows(found: &DiscoveredProject) -> Vec<(String, Option<String>, Option<String>)> {
    found
        .tests()
        .iter()
        .map(|t| {
            (
                t.path().to_string(),
                t.story_path().map(String::from),
                t.error().map(String::from),
            )
        })
        .collect()
}

fn selected(found: &DiscoveredProject, words: &[&str]) -> Vec<String> {
    let words: Vec<String> = words.iter().map(|w| w.to_string()).collect();
    select_tests(found, &words)
        .selected()
        .iter()
        .map(|t| t.path().to_string())
        .collect()
}

fn chmod(path: &Path, mode: u32) {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
}

/// chmod 000 does not block root; skip unreadable-file assertions then.
fn can_read_after_chmod_000(path: &Path) -> bool {
    fs::read(path).is_ok()
}

// ---------------------------------------------------------------------------
// test/tests-found-by-name.test.mjs
// ---------------------------------------------------------------------------

#[test]
fn tests_are_found_by_name_and_folder_with_variants_never_by_content() {
    let dir = repo_with(&[
        ("user_stories/alpha.md", story("Alpha")),
        ("tests/alpha.json", scenario("user_stories/alpha.md")),
        (
            "tests/alpha.empty-shop.json",
            scenario("user_stories/alpha.md"),
        ),
        ("user_stories/sub/beta.md", story("Beta")),
        (
            "tests/runtime/beta.json",
            scenario("user_stories/sub/beta.md"),
        ),
        ("user_stories/gamma.md", story("Gamma")),
        (
            "runtime/tests/gamma.json",
            scenario("user_stories/gamma.md"),
        ),
        ("user_stories/delta.md", story("Delta")),
        ("scenarios/delta.json", scenario("user_stories/delta.md")),
        ("tests/blob.json", "{\"not\": \"a test\"}\n".to_string()),
        ("tests/orphan.json", scenario("user_stories/missing.md")),
    ]);
    let root = dir.path();
    chmod(&root.join("tests/blob.json"), 0o000);
    let found = found(root);
    chmod(&root.join("tests/blob.json"), 0o644);
    let rows: Vec<(String, String, String)> = found
        .tests()
        .iter()
        .map(|t| {
            (
                t.path().to_string(),
                t.story_path().unwrap_or("").to_string(),
                t.story().to_string(),
            )
        })
        .collect();
    let want = [
        ("runtime/tests/gamma.json", "user_stories/gamma.md", "gamma"),
        (
            "tests/alpha.empty-shop.json",
            "user_stories/alpha.md",
            "alpha",
        ),
        ("tests/alpha.json", "user_stories/alpha.md", "alpha"),
        (
            "tests/runtime/beta.json",
            "user_stories/sub/beta.md",
            "beta",
        ),
    ];
    let want: Vec<(String, String, String)> = want
        .iter()
        .map(|(a, b, c)| (a.to_string(), b.to_string(), c.to_string()))
        .collect();
    assert_eq!(rows, want);
    assert!(found
        .tests()
        .iter()
        .all(|t| t.doc().and_then(|d| d["schema_version"].as_str()) == Some(V1_SCENARIO_SCHEMA)));
    assert_eq!(
        found.warnings(),
        [
            "Warning: user_stories/delta.md has no test: expected tests/delta.json (or delta.json in any test or tests folder).",
            "Warning: tests/orphan.json matches no Story (user_stories/**/orphan.md).",
        ]
    );
    assert_eq!(
        selected(&found, &["alpha"]),
        ["tests/alpha.empty-shop.json", "tests/alpha.json"]
    );
    assert_eq!(
        selected(&found, &["alpha.empty-shop"]),
        ["tests/alpha.empty-shop.json"]
    );
}

#[test]
fn a_story_without_a_test_names_the_expected_path_and_selection_reports_it() {
    let dir = repo_with(&[
        ("user_stories/phone/p17.md", story("P17")),
        ("user_stories/place-order.md", story("Place a coffee order")),
        (
            "tests/place-order.json",
            scenario("user_stories/place-order.md"),
        ),
    ]);
    let line = "user_stories/phone/p17.md has no test: expected tests/p17.json (or p17.json in any test or tests folder).";
    let found = found(dir.path());
    assert_eq!(found.warnings(), [format!("Warning: {line}")]);
    for word in ["p17", "user_stories/phone/p17.md"] {
        let sel = select_tests(&found, &[word.to_string()]);
        assert!(sel.selected().is_empty(), "{word}");
        assert_eq!(sel.untested(), [line.to_string()], "{word}");
        assert!(sel.unknown().is_empty(), "{word}");
    }
    let unknown = select_tests(&found, &["nope".to_string()]);
    assert_eq!(unknown.unknown(), ["nope".to_string()]);

    let nested = repo_with(&[("app/user_stories/p18.md", story("P18"))]);
    assert_eq!(
        discover_project(nested.path(), true).unwrap().warnings(),
        ["Warning: app/user_stories/p18.md has no test: expected app/tests/p18.json (or p18.json in any test or tests folder)."]
    );
}

#[test]
fn orphan_scenarios_get_one_line_and_plain_json_fixtures_are_ignored() {
    // Two orphans: one summary line. Plain JSON fixtures in test folders are not orphans.
    let two = repo_with(&[
        ("user_stories/place-order.md", story("Place a coffee order")),
        (
            "tests/place-order.json",
            scenario("user_stories/place-order.md"),
        ),
        ("tests/notes.json", scenario("user_stories/place-order.md")),
        (
            "test/extra/orphan-scenario.json",
            scenario("user_stories/missing.md"),
        ),
        ("test/extra/data.json", "[]\n".to_string()),
        ("docs/other.json", "{}\n".to_string()),
    ]);
    let found_two = found(two.path());
    assert_eq!(
        found_two.warnings(),
        ["Warning: 2 JSON files in test folders match no Story (the tests of user_stories/**/S.md are S.json and S.<variant>.json). pdd test --files lists them."]
    );
    let lines: Vec<&str> = found_two.orphans().iter().map(|o| o.line()).collect();
    assert_eq!(
        lines,
        [
            "test/extra/orphan-scenario.json matches no Story (user_stories/**/orphan-scenario.md).",
            "tests/notes.json matches no Story (user_stories/**/notes.md).",
        ]
    );
    let one = repo_with(&[
        ("user_stories/place-order.md", story("Place a coffee order")),
        (
            "tests/place-order.json",
            scenario("user_stories/place-order.md"),
        ),
        ("tests/notes.json", scenario("user_stories/missing.md")),
        ("tests/fixture.json", "{}".to_string()),
    ]);
    assert_eq!(
        found(one.path()).warnings(),
        ["Warning: tests/notes.json matches no Story (user_stories/**/notes.md)."]
    );

    // polyglot-orphan-test-json: cases manifests, app maps, vectors, unreadable fixtures and an
    // escaping symlink are never orphans; genuine orphan scenarios still are; a broken matched
    // test still pairs by name.
    let short = |sp: &str| {
        serde_json::to_string_pretty(&json!({
            "story_path": sp, "entry_path": "prompts/alpha.prompt.md",
            "steps": [{"id": "s1", "op": "cli", "input": {"argv": []}, "checks": {"1": ["result", "/stdout", "=", "ok\n"]}}]
        }))
        .unwrap()
    };
    let valid_story = "# Alpha\n\n## Acceptance criteria\n\n1. Prints ok.\n".to_string();
    let poly = repo_with(&[
        ("user_stories/alpha.md", valid_story.clone()),
        ("tests/alpha.json", scenario("user_stories/alpha.md")),
        (
            "tests/runtime/667_orchestrator.cases.json",
            json!({"artifact_kind": "trace", "story": "../../user_stories/667.md", "cases": [{"id": "c1"}]}).to_string(),
        ),
        (
            "tests/runtime/durable-contention-862.json",
            json!({"artifact_kind": "trace", "story_path": "user_stories/durable.md", "cases": [{"id": "c1"}]}).to_string(),
        ),
        (
            "tests/runtime/neutral-937.app-map.json",
            json!({"schema_version": "prompt-runtime.app-map.v1", "name": "n", "initial_screen": "home"}).to_string(),
        ),
        ("tests/valid/vector.json", json!({"input": 1, "expected": 2}).to_string()),
        ("tests/unreadable.json", "{\"fixture\": true}\n".to_string()),
        ("tests/orphan-v1.json", scenario("user_stories/deleted-v1.md")),
        ("tests/orphan-short.json", short("user_stories/deleted-short.md")),
        ("user_stories/broken.md", valid_story),
        ("tests/broken.json", "{not valid json\n".to_string()),
    ]);
    let root = poly.path();
    let outside = tempfile::tempdir().unwrap();
    fs::write(
        outside.path().join("secret.json"),
        scenario("user_stories/secret.md"),
    )
    .unwrap();
    std::os::unix::fs::symlink(
        outside.path().join("secret.json"),
        root.join("tests/escaping-link.json"),
    )
    .unwrap();
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "link"]);
    chmod(&root.join("tests/unreadable.json"), 0o000);
    let poly_found = found(root);
    chmod(&root.join("tests/unreadable.json"), 0o644);
    let orphans: Vec<&str> = poly_found.orphans().iter().map(|o| o.path()).collect();
    assert_eq!(orphans, ["tests/orphan-short.json", "tests/orphan-v1.json"]);
    let paths: Vec<&str> = poly_found.tests().iter().map(|t| t.path()).collect();
    assert_eq!(paths, ["tests/alpha.json", "tests/broken.json"]);
    let broken = poly_found
        .tests()
        .iter()
        .find(|t| t.path() == "tests/broken.json")
        .unwrap();
    assert!(
        broken
            .error()
            .is_some_and(|e| e.contains("tests/broken.json") && e.contains("invalid JSON")),
        "{:?}",
        broken.error()
    );

    // Zero Stories: a genuine orphan scenario is still caught.
    let zero = repo_with(&[
        (
            "tests/deleted-last-story.json",
            scenario("user_stories/deleted-last-story.md"),
        ),
        (
            "tests/valid/toml-vector.json",
            json!({"key": {"type": "string", "value": "x"}}).to_string(),
        ),
    ]);
    let zero_found = found(zero.path());
    assert!(zero_found.stories().is_empty());
    let orphans: Vec<&str> = zero_found.orphans().iter().map(|o| o.path()).collect();
    assert_eq!(orphans, ["tests/deleted-last-story.json"]);

    // Path-level classifier: non-scenario names never become tests or orphans.
    let non_scenario = [
        "tests/runtime/667_orchestrator.cases.json",
        "tests/cases.json",
        "tests/api-cases.json",
        "tests/runtime/neutral-937.app-map.json",
        "tests/app-map.json",
        "tests/pdd.json",
        "tests/tsconfig.test.json",
        "tests/fixtures/seed.json",
        "test/golden/expected.json",
    ];
    let mut files = vec![
        "user_stories/alpha.md".to_string(),
        "tests/alpha.json".to_string(),
    ];
    files.extend(non_scenario.iter().map(|p| p.to_string()));
    let matched = match_tests(&["user_stories/alpha.md".to_string()], &files);
    let paths: Vec<&str> = matched.tests().iter().map(|t| t.path()).collect();
    assert_eq!(paths, ["tests/alpha.json"]);
    assert!(matched.orphans().is_empty());
}

#[test]
fn duplicate_and_ambiguous_test_names_are_errors_that_name_every_file() {
    // One Story, two files with one name.
    let dup = repo_with(&[
        ("user_stories/phone/p17.md", story("P17")),
        ("tests/p17.json", scenario("user_stories/phone/p17.md")),
        (
            "test/runtime/p17.json",
            scenario("user_stories/phone/p17.md"),
        ),
    ]);
    let sentence = "user_stories/phone/p17.md has 2 files named p17.json: test/runtime/p17.json and tests/p17.json. Keep one.";
    let found_dup = found(dup.path());
    assert_eq!(found_dup.warnings(), [format!("Warning: {sentence}")]);
    for word in ["p17", "tests/p17.json"] {
        let sel = select_tests(&found_dup, &[word.to_string()]);
        let rows: Vec<(&str, Option<&str>)> = sel
            .selected()
            .iter()
            .map(|t| (t.path(), t.problem()))
            .collect();
        assert_eq!(rows, [("test/runtime/p17.json", Some(sentence))], "{word}");
        let (refusals, _) = preflight_test_problems(&found_dup, &sel.selected()[0]);
        assert!(
            refusals.iter().any(|r| r.message() == sentence),
            "{word}: {refusals:?}"
        );
    }

    // One test name, two Stories with one name.
    let twin = repo_with(&[
        ("user_stories/a/x.md", story("X a")),
        ("user_stories/b/x.md", story("X b")),
        ("tests/x.json", scenario("user_stories/a/x.md")),
    ]);
    assert_eq!(
        found(twin.path()).warnings(),
        ["Warning: tests/x.json matches 2 Stories: user_stories/a/x.md and user_stories/b/x.md. Rename one."]
    );

    // A file name that fits two Story names (a and a.b).
    let dotted = repo_with(&[
        ("user_stories/a.md", story("A")),
        ("user_stories/a.b.md", story("A B")),
        ("user_stories/x.y.md", story("X Y")),
        ("tests/a.b.json", scenario("user_stories/a.b.md")),
        ("tests/a.b.c.json", scenario("user_stories/a.b.md")),
        ("tests/a.c.json", scenario("user_stories/a.md")),
        ("tests/x.y.json", scenario("user_stories/x.y.md")),
        ("tests/x.y.z.json", scenario("user_stories/x.y.md")),
    ]);
    let found_dotted = found(dotted.path());
    let rows: Vec<(&str, Option<&str>, Option<&str>)> = found_dotted
        .tests()
        .iter()
        .map(|t| (t.path(), t.story_path(), t.problem()))
        .collect();
    let two = |p: &str| {
        format!("{p} matches 2 Stories: user_stories/a.b.md and user_stories/a.md. Rename one.")
    };
    let (abc, ab) = (two("tests/a.b.c.json"), two("tests/a.b.json"));
    assert_eq!(
        rows,
        [
            ("tests/a.b.c.json", None, Some(abc.as_str())),
            ("tests/a.b.json", None, Some(ab.as_str())),
            ("tests/a.c.json", Some("user_stories/a.md"), None),
            ("tests/x.y.json", Some("user_stories/x.y.md"), None),
            ("tests/x.y.z.json", Some("user_stories/x.y.md"), None),
        ]
    );
    assert_eq!(
        found_dotted.warnings(),
        [format!("Warning: {abc}"), format!("Warning: {ab}")]
    );
    assert_eq!(
        selected(&found_dotted, &["a.b"]),
        ["tests/a.b.c.json", "tests/a.b.json"]
    );
}

#[test]
fn story_path_mismatch_and_invalid_json_are_refused_with_the_file() {
    let dir = repo_with(&[
        ("user_stories/p17.md", story("P17")),
        ("user_stories/other.md", story("Other")),
        ("tests/p17.json", scenario("user_stories/other.md")),
        (
            "tests/other.json",
            "{\"schema_version\": \"prompt-runtime.program-scenario.v1\",".to_string(),
        ),
    ]);
    let found = found(dir.path());
    let refusals = |path: &str| {
        let test = found.tests().iter().find(|t| t.path() == path).unwrap();
        preflight_test_problems(&found, test).0
    };
    let p17 = refusals("tests/p17.json");
    assert_eq!(p17.len(), 1, "{p17:?}");
    assert_eq!(
        (p17[0].code(), p17[0].section()),
        ("pdd-story-mismatch", "story_path")
    );
    assert_eq!(
        p17[0].message(),
        "tests/p17.json is the test of user_stories/p17.md by its name, but its story_path names user_stories/other.md. Make them agree."
    );
    let other = refusals("tests/other.json");
    assert_eq!(other.len(), 1, "{other:?}");
    assert_eq!(other[0].code(), "invalid-document");
    assert!(
        other[0].message().starts_with("tests/other.json"),
        "{}",
        other[0].message()
    );
}

#[test]
fn unreadable_and_oversized_tests_are_refused_by_name_and_other_stories_still_load() {
    let dir = repo_with(&[
        ("user_stories/place-order.md", story("Place a coffee order")),
        (
            "tests/place-order.json",
            scenario("user_stories/place-order.md"),
        ),
        ("user_stories/locked.md", story("Locked")),
        ("tests/locked.json", scenario("user_stories/locked.md")),
        ("user_stories/huge.md", story("Huge")),
        ("tests/huge.json", "{}".to_string()),
    ]);
    let root = dir.path();
    fs::File::options()
        .write(true)
        .open(root.join("tests/huge.json"))
        .unwrap()
        .set_len(11 * 1024 * 1024)
        .unwrap();
    chmod(&root.join("tests/locked.json"), 0o000);
    let enforced = !can_read_after_chmod_000(&root.join("tests/locked.json"));
    let found = found(root);
    let rows = test_rows(&found);
    chmod(&root.join("tests/locked.json"), 0o644);
    let paths: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    assert_eq!(
        paths,
        [
            "tests/huge.json",
            "tests/locked.json",
            "tests/place-order.json"
        ]
    );
    let huge = rows[0].2.as_deref().expect("huge test is refused");
    assert!(huge.starts_with("tests/huge.json"), "{huge}");
    if enforced {
        let locked = rows[1].2.as_deref().expect("unreadable test is refused");
        assert!(locked.starts_with("tests/locked.json"), "{locked}");
    }
    assert_eq!(rows[2].2, None, "other Stories still load");
}

#[test]
fn no_tests_message_points_to_help_prompting_not_runbook() {
    assert!(NO_TESTS.contains("pdd help prompting"));
    assert!(!NO_TESTS.contains("RUNBOOK.md"));
}

// ---------------------------------------------------------------------------
// test/test-paths-3631.test.mjs (pdd-core rows)
// ---------------------------------------------------------------------------

#[test]
fn tests_py_and_trusted_base_testpaths_are_not_production_surfaces() {
    for (path, test_owned) in [
        ("tests_py/pdd_harness.py", true),
        ("tests_py/conftest.py", true),
        ("equity_ledger/trust/service.py", false),
    ] {
        assert_eq!(is_test_owned_path(path), test_owned, "{path}");
        assert_eq!(is_production_surface_file(path), !test_owned, "{path}");
    }

    let base_pyproject = "[project]\nname = \"demo\"\nversion = \"0.1.0\"\ndependencies = [\"fastapi>=0.115\"]\n\n[project.scripts]\nequity = \"equity_ledger.cli.terminal:cli_entrypoint\"\n\n[tool.pytest.ini_options]\ntestpaths = [\"tests_py\", \"py_suite\"]\n";
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    put(root, "pyproject.toml", base_pyproject);
    put(
        root,
        "tests_py/pdd_harness.py",
        "def _helper():\n    return 1\n",
    );
    put(root, "py_suite/helper.py", "X = 1\n");
    put(
        root,
        "equity_ledger/trust/service.py",
        "def _secret():\n    return 42\n",
    );
    git(root, &["init", "-q"]);
    git(root, &["add", "."]);
    git(root, &["commit", "-qm", "init"]);
    let base_sha = git(root, &["rev-parse", "HEAD"]);
    let cfg = parse_verify_config(Some(&json!({"test": "true", "paths": []})), "pdd.json");
    let ctx = MatchVerifyPathsContext {
        root: Some(root),
        base_sha: Some(&base_sha),
        base_root: None,
        testpaths: None,
    };
    let surfaces = |files: &[&str]| {
        let files: Vec<String> = files.iter().map(|f| f.to_string()).collect();
        match_verify_paths_with_context(&cfg, &files, &ctx)
            .changed_surfaces()
            .to_vec()
    };

    // tests_py helper, base-configured testpath and a dev-only [tool.ruff] edit: no surfaces.
    put(
        root,
        "tests_py/pdd_harness.py",
        "def _helper():\n    return 2\n",
    );
    put(root, "py_suite/helper.py", "X = 2\n");
    put(
        root,
        "pyproject.toml",
        &format!("{base_pyproject}\n[tool.ruff]\nline-length = 100\n"),
    );
    assert!(surfaces(&[
        "tests_py/pdd_harness.py",
        "py_suite/helper.py",
        "pyproject.toml"
    ])
    .is_empty());

    // An untrusted working-tree testpaths edit never hides production files.
    put(
        root,
        "pyproject.toml",
        &base_pyproject.replace("\"py_suite\"", "\"equity_ledger\""),
    );
    assert_eq!(
        surfaces(&["equity_ledger/trust/service.py", "pyproject.toml"]),
        ["equity_ledger/trust/service.py", "pyproject.toml"]
    );

    // A [project.scripts] edit stays a production surface.
    put(
        root,
        "pyproject.toml",
        &base_pyproject.replace("cli_entrypoint", "other_entrypoint"),
    );
    assert_eq!(surfaces(&["pyproject.toml"]), ["pyproject.toml"]);
}

// ---------------------------------------------------------------------------
// test/scenario-compile.test.mjs
// ---------------------------------------------------------------------------

const SAMPLE_STORY: &str = "# Finish a task

As a person who keeps a to-do list in the terminal, I want to mark a task as done, so that I see what is left.

## Acceptance criteria

1. `todo done 4` prints \"Done #4: Call mom\", exits with code 0 and saves task #4 as done.
2. Task #1 stays not done.
3. `todo done 9` prints \"todo: no task #9\" to stderr, exits with code 1 and saves nothing.
";

#[test]
fn explicit_v1_scenarios_with_big_integers_pass_through_unchanged() {
    let raw = r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/exact.md",
  "criteria": [{"id": "AC1", "text": "Keeps exact integer 9007199254740993."}],
  "initial_world": {"seed_id": 9007199254740993},
  "steps": [
    {
      "step_id": "s1",
      "entry_path": "prompts/exact.prompt.md",
      "operation": "echo",
      "input": {"n": 9007199254740993},
      "checks": [{"criterion_id": "AC1", "target": "result", "path": "/n", "op": "equals", "value": 9007199254740993}]
    }
  ]
}"#;
    let res = compile_scenario_text(
        raw,
        "tests/exact.json",
        Some("user_stories/exact.md"),
        Some("## Acceptance criteria\n\n1. Keeps exact integer 9007199254740993.\n"),
    )
    .unwrap();
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    assert!(!res.changed());
    assert_eq!(res.text(), raw);
    assert_eq!(
        res.doc()["initial_world"]["seed_id"].as_u64(),
        Some(9_007_199_254_740_993)
    );
    assert_eq!(res.doc()["criteria"][0]["id"], "AC1");
}

#[test]
fn short_scenarios_bind_content_ids_and_tolerate_curly_quote_story_edits() {
    let short = json!({
        "entry_path": "prompts/todo.prompt.md",
        "steps": [
            {"id": "done-4", "op": "main", "input": {"argv": ["done", "4"]}, "checks": {
                "1": [["result", "/stdout", "=", "Done #4: Call mom\n"]],
                "2: Task #1 stays": [["world", "/kv/todos/0/done", "=", false]]
            }},
            {"id": "done-9", "op": "main", "input": {"argv": ["done", "9"]}, "checks": [
                ["3", "result", "/stderr", "=", "todo: no task #9\n"],
                ["AC3", "calls", "store.save", "=", 0]
            ]}
        ]
    });
    let sp = Some("user_stories/finish-task.md");
    let compiled = compile_scenario(&short, "tests/finish-task.json", sp, Some(SAMPLE_STORY));
    assert!(compiled.refusal().is_none(), "{:?}", compiled.refusal());
    assert!(compiled.changed());
    let doc = compiled.doc();
    assert_eq!(doc["schema_version"], V1_SCENARIO_SCHEMA);
    assert_eq!(doc["story_path"], "user_stories/finish-task.md");
    assert_eq!(doc["initial_world"], json!({}));
    assert_eq!(doc["criteria"].as_array().unwrap().len(), 3);
    let ac1 = criterion_content_id(
        "`todo done 4` prints \"Done #4: Call mom\", exits with code 0 and saves task #4 as done.",
        "user_stories/finish-task.md",
    );
    assert_eq!(doc["criteria"][0]["id"], json!(ac1));
    assert_eq!(doc["steps"][0]["checks"][0]["criterion_id"], json!(ac1));
    assert_eq!(
        doc["steps"][1]["checks"][1]["path"],
        "/resources/todo-store-save"
    );

    let curly = "# Finish a task\n\nAs a person who keeps Sam\u{2019}s to-do list, I want to mark a task as done, so that I see what\u{2019}s left.\n\n## Acceptance criteria\n\n1. `todo done 4` prints \u{201c}Done #4: Call mom\u{201d}, exits with code 0, and marks task #4 done.\n2. Task #1 stays untouched (not done).\n3. `todo done 9` writes \u{201c}todo: no task #9\u{201d} to stderr, exits 1, and saves nothing.\n";
    let after = compile_scenario(&short, "tests/finish-task.json", sp, Some(curly));
    assert!(after.refusal().is_none(), "{:?}", after.refusal());
    assert!(after.doc()["criteria"][0]["text"]
        .as_str()
        .unwrap()
        .contains("\u{201c}Done #4: Call mom\u{201d}"));
    assert!(after.doc()["criteria"][0]["id"]
        .as_str()
        .unwrap()
        .starts_with("ac-sha256-"));

    for (checks, code) in [
        (
            json!({"2: prints no task #9": [["result", "/exit_code", "=", 1]]}),
            "story-criterion-mismatch",
        ),
        (
            json!({"9": [["result", "/exit_code", "=", 0]]}),
            "unknown-criterion",
        ),
    ] {
        let doc = json!({"entry_path": "prompts/todo.prompt.md", "steps": [{"op": "main", "checks": checks}]});
        let res = compile_scenario(&doc, "tests/finish-task.json", sp, Some(SAMPLE_STORY));
        assert_eq!(res.refusal().map(|r| r.code()), Some(code));
    }
}

#[test]
fn short_scenarios_expand_seeds_macros_json_bigints_and_step_refs_and_refuse_cycles() {
    let story_line = "Order flow scores items, renders checkout controls, and rejects bad coupons.";
    let id = criterion_content_id(story_line, "user_stories/checkout.md");
    let raw = json!({
        "schema_version": "pdd.scenario.short.v1",
        "entry_path": "prompts/checkout.prompt.md",
        "seeds": {
            "base_state": {"score": 0, "paused": false, "rows": [[5, 5], [5, 4], [5, 3]], "drop_me": "gone"},
            "port_payload": {"schema": "v1", "turn": 1, "exact_token": "__BIGINT__"}
        },
        "initial_world": {
            "saved": {"$use": "base_state", "patch": {"drop_me": null, "score": 2}, "set": {"/rows/0": [4, 5]}},
            "external_ref": {"$seed": "contracts/shared-world.json"}
        },
        "simulation": {"telemetry.read": {"result": {"content": {"$json": {"$use": "port_payload", "patch": {"turn": 2}}}}}},
        "steps": [
            {"id": "price", "op": "step", "from": "base_state", "patch": {"drop_me": null}, "checks": {"1": [
                ["result", "/score", "=", 1],
                ["result", "/score", ">=", 1],
                ["result", "/rows", "len>=", 4],
                ["result", "/banner", "contains_all", ["Total", "1"]],
                ["calls", "telemetry.read", "<=", 1],
                ["calls", "ledger.rng.next", "=", 1],
                ["calls", "internal:scorer", "=", 1]
            ]}},
            {"id": "render-ui", "op": "step",
             "input": {"state": {"$step": "price#/next_state"}, "full_prev": {"$step": "price"}},
             "checks": {"1": [
                ["html_exists", "div#summary"],
                ["html_text", "span.total", "=", "1"],
                ["html_attr", "button[data-action=hold]", "aria-pressed", "=", "false"],
                ["html", "button", "labels_include", ["Pay", "Hold", "Cancel"]]
            ]}},
            {"id": "bad-coupon", "op": "step", "from": "price", "patch": {"coupon": "invalid"},
             "checks": {"1": [["error", "=", "bad-coupon"]]}}
        ]
    })
    .to_string()
    .replace("\"__BIGINT__\"", "9007199254740993");
    let story = format!("# Checkout\n\nAs a shopper, I want checkout totals.\n\n## Acceptance criteria\n\n1. {story_line}\n");
    let res = compile_scenario_text(
        &raw,
        "tests/checkout.json",
        Some("user_stories/checkout.md"),
        Some(&story),
    )
    .unwrap();
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    assert!(res.changed());
    let doc = res.doc();
    assert_eq!(doc["schema_version"], V1_SCENARIO_SCHEMA);
    assert!(doc.get("seeds").is_none() && doc.get("entry_path").is_none());
    let saved = &doc["initial_world"]["saved"];
    assert!(saved.get("drop_me").is_none());
    assert_eq!(saved["score"], 2);
    assert_eq!(saved["rows"][0], json!([4, 5]));
    assert_eq!(
        doc["initial_world"]["external_ref"],
        json!({"$seed": "contracts/shared-world.json"})
    );
    // $json keeps the exact 64-bit integer token inside the string.
    assert_eq!(
        doc["simulation"]["telemetry.read"]["result"]["content"],
        "{\"schema\":\"v1\",\"turn\":2,\"exact_token\":9007199254740993}"
    );
    assert!(res.text().contains("9007199254740993"));

    let price = &doc["steps"][0]["checks"];
    assert_eq!(
        price[1],
        json!({"criterion_id": id, "target": "result", "path": "/score", "op": "at_least", "value": 1, "measure": "value"})
    );
    assert_eq!(
        price[2],
        json!({"criterion_id": id, "target": "result", "path": "/rows", "op": "at_least", "value": 4, "measure": "length"})
    );
    assert_eq!(price[5]["path"], "/resources/checkout-telemetry-read");
    assert_eq!(price[6]["path"], "/resources/ledger-rng-next");
    assert_eq!(price[7]["path"], "/internal/scorer");
    let render = &doc["steps"][1];
    assert_eq!(
        render["input"]["state"],
        json!({"$step_result": {"step_id": "price", "path": "/next_state"}})
    );
    assert_eq!(
        render["input"]["full_prev"],
        json!({"$step_result": {"step_id": "price", "path": ""}})
    );
    assert_eq!(render["checks"].as_array().unwrap().len(), 7);
    let bad = &doc["steps"][2];
    assert_eq!(bad["expected_error"], "bad-coupon");
    assert_eq!(
        bad["checks"],
        json!([{"criterion_id": id, "target": "error", "path": "/code", "op": "equals", "value": "bad-coupon"}])
    );

    for (doc, code) in [
        (
            json!({"entry_path": "prompts/checkout.prompt.md", "seeds": {"a": {"$use": "b"}, "b": {"$use": "a"}},
                   "steps": [{"op": "step", "from": "a", "checks": {"1": [["result", "/ok", "=", true]]}}]}),
            "seed-cycle",
        ),
        (
            json!({"entry_path": "prompts/checkout.prompt.md",
                   "steps": [{"op": "step", "checks": {"1": [["result", "/ok", "approx_equals", true]]}}]}),
            "invalid-check",
        ),
    ] {
        assert_eq!(
            compile_scenario(&doc, "tests/checkout.json", None, None)
                .refusal()
                .map(|r| r.code()),
            Some(code)
        );
    }
}

#[test]
fn proto_keys_are_plain_data_and_shorthand_criterion_ids_bind_everywhere() {
    let raw = json!({
        "entry_path": "prompts/app.prompt.md",
        "seeds": {"base": {"ok": 1}},
        "criteria_scope": ["1", "2"],
        "check_exemptions": [{"criterion_id": "2: Second rule", "reason": "covered separately"}],
        "steps": [{
            "id": "s1", "op": "render",
            "input": {"$use": "base", "set": {"/__proto__/polluted": "yes"}, "patch": {"__proto__": {"extra": "safe"}}},
            "simulation_overrides": [{"operation": "clock.now", "criterion_id": "1", "returns": {"now": 1}}],
            "checks": {"1": [["html_text", "div#msg", "=", "Hi"]]}
        }]
    })
    .to_string();
    let res = compile_scenario_text(
        &raw,
        "tests/app.json",
        Some("user_stories/app.md"),
        Some("## Acceptance criteria\n\n1. First rule.\n2. Second rule.\n"),
    )
    .unwrap();
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    let first = criterion_content_id("First rule.", "user_stories/app.md");
    let second = criterion_content_id("Second rule.", "user_stories/app.md");
    let doc = res.doc();
    assert_eq!(doc["criteria_scope"], json!([first, second]));
    assert_eq!(doc["check_exemptions"][0]["criterion_id"], json!(second));
    assert_eq!(
        doc["steps"][0]["simulation_overrides"][0]["criterion_id"],
        json!(first)
    );
    assert_eq!(doc["steps"][0]["input"]["ok"], 1);
}

#[test]
fn explicit_ac1_with_numeric_check_keys_and_tuples_resolve_to_the_bound_id() {
    let text = "The echo returns \"hello\".";
    let id = criterion_content_id(text, "user_stories/echo.md");
    let input = json!({"customerName": "Sam"});
    let doc = json!({
        "entry_path": "prompts/place_order.prompt.md",
        "story_path": "user_stories/echo.md",
        "criteria": [{"id": id, "text": text}],
        "steps": [
            {"id": "s1", "op": "place_order", "input": input, "checks": {"1": ["result", "/totalCents", "=", 550]}},
            {"id": "s2", "op": "place_order", "input": input, "checks": [["1", "result", "/totalCents", "=", 550]]}
        ]
    });
    let res = compile_scenario(&doc, "tests/echo.json", Some("user_stories/echo.md"), None);
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    assert_eq!(
        res.doc()["steps"][0]["checks"][0]["criterion_id"],
        json!(id)
    );
    assert_eq!(
        res.doc()["steps"][1]["checks"][0]["criterion_id"],
        json!(id)
    );
}

// ---------------------------------------------------------------------------
// test/scenario-compile-patch-null.test.mjs
// ---------------------------------------------------------------------------

const GRANT_STORY: &str = "# Employee self-service grant read\n\nAs an employee, I want to read my own grant without delegation fields set.\n\n## Acceptance criteria\n\n1. Reading an employee grant returns the grant record when delegation fields are null.\n";
const GRANT_STORY_PATH: Option<&str> = Some("user_stories/P21-employee-self-service.md");

fn warning_rows(warnings: &[PatchNullWarning]) -> Vec<Value> {
    warnings
        .iter()
        .map(|w| {
            let v = serde_json::to_value(w).unwrap();
            json!([
                v["code"],
                v["step_id"],
                v["step"],
                v["field_path"],
                v["pointer"],
                v["exists_on_target"]
            ])
        })
        .collect()
}

#[test]
fn patch_null_warns_per_key_with_escaped_pointers_and_ignores_array_nulls() {
    let doc = json!({
        "schema_version": "pdd.scenario.short.v1",
        "entry_path": "prompts/grant.prompt.md",
        "seeds": {"base_input": {
            "top_nullable": "present",
            "actor": {"user_id": "emp-1", "delegation_id": "del-1", "delegator_id": "mgr-1"},
            "tags": ["initial"], "items": [{"note": "filled"}]
        }},
        "steps": [{
            "id": "finance-reads-grant", "op": "read_grant", "from": "base_input",
            "patch": {
                "top_nullable": null, "absent_key": null,
                "actor": {"delegation_id": null, "delegator_id": null},
                "a/b": {"c~d": null},
                "tags": [null, "kept"], "items": [{"note": null}]
            },
            "checks": {"1": [["result", "/ok", "=", true]]}
        }]
    });
    let res = compile_scenario(
        &doc,
        "tests/P21-employee-self-service.json",
        GRANT_STORY_PATH,
        Some(GRANT_STORY),
    );
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    let input = &res.doc()["steps"][0]["input"];
    assert!(input.get("top_nullable").is_none() && input.get("absent_key").is_none());
    assert_eq!(input["actor"], json!({"user_id": "emp-1"}));
    assert_eq!(input["tags"], json!([null, "kept"]));
    assert_eq!(input["items"], json!([{"note": null}]));
    let k = "patch-null-deletes-key";
    let s = "finance-reads-grant";
    assert_eq!(
        warning_rows(res.warnings()),
        [
            json!([k, s, 1, "top_nullable", "/top_nullable", true]),
            json!([k, s, 1, "absent_key", "/absent_key", false]),
            json!([k, s, 1, "actor.delegation_id", "/actor/delegation_id", true]),
            json!([k, s, 1, "actor.delegator_id", "/actor/delegator_id", true]),
            json!([k, s, 1, "a/b.c~d", "/a~1b/c~0d", false]),
        ]
    );
    let msg = |field: &str| {
        res.warnings()
            .iter()
            .find(|w| w.field_path() == field)
            .unwrap()
            .message()
            .to_string()
    };
    let delegation = msg("actor.delegation_id");
    assert!(delegation.starts_with(
        "Warning: tests/P21-employee-self-service.json step \"finance-reads-grant\":"
    ));
    assert!(delegation.contains("RFC 7396 Merge Patch"));
    assert!(delegation.contains("Use \"set\": { \"/actor/delegation_id\": null }"));
    assert!(msg("absent_key").contains("key is not on base"));
    assert!(msg("a/b.c~d").contains("Use \"set\": { \"/a~1b/c~0d\": null }"));
}

#[test]
fn patch_null_warns_for_world_seed_nested_from_and_macro_expanded_nulls() {
    let raw = json!({
        "schema_version": "pdd.scenario.short.v1",
        "entry_path": "prompts/grant.prompt.md",
        "seeds": {
            "base_world": {"active_session": {"token": "tok-1", "role": "employee"}, "owner": "emp-1"},
            "base_actor": {"user_id": "emp-1", "delegation_id": "del-1"},
            "guest_actor": {"user_id": "guest", "delegation_id": null},
            "derived_actor": {"$use": "base_actor", "patch": {"delegation_id": null}}
        },
        "initial_world": {"$use": "base_world", "patch": {"active_session": {"token": null}}},
        "steps": [
            {"id": "use-derived-1", "op": "read_grant", "from": "derived_actor", "checks": {"1": [["result", "/ok", "=", true]]}},
            {"id": "use-derived-2", "op": "read_grant", "from": "derived_actor", "checks": {"1": [["result", "/ok", "=", true]]}},
            {"id": "nested-from-in-input", "op": "read_grant", "input": {
                "primary": {"$from": "base_actor", "patch": {"delegation_id": null}},
                "secondary": {"$seed": "base_actor", "patch": {"delegation_id": null}}
            }, "checks": {"1": [["result", "/ok", "=", true]]}},
            {"id": "macro-expanded-null-in-patch", "op": "read_grant",
             "input": {"actor": {"user_id": "emp-1", "delegation_id": "del-1"}},
             "patch": {"actor": {"$use": "guest_actor"}},
             "checks": {"1": [["result", "/ok", "=", true]]}}
        ]
    })
    .to_string();
    let res = compile_scenario_text(
        &raw,
        "tests/nested-patches.json",
        GRANT_STORY_PATH,
        Some(GRANT_STORY),
    )
    .unwrap();
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    let all: Vec<Value> = res
        .warnings()
        .iter()
        .map(|w| serde_json::to_value(w).unwrap())
        .collect();
    let by_section = |section: &str| {
        all.iter()
            .filter(|w| w["section"] == section)
            .collect::<Vec<_>>()
    };

    let seed = by_section("seeds.derived_actor.patch");
    assert_eq!(seed.len(), 1, "seed warning appears once: {all:?}");
    assert_eq!(
        (&seed[0]["step_id"], &seed[0]["step"]),
        (&Value::Null, &Value::Null)
    );
    assert!(seed[0]["message"]
        .as_str()
        .unwrap()
        .starts_with("Warning: tests/nested-patches.json seeds.derived_actor:"));

    let world = by_section("initial_world.patch");
    assert_eq!(world.len(), 1);
    assert_eq!(world[0]["step_id"], Value::Null);
    assert_eq!(world[0]["pointer"], "/active_session/token");
    let world_msg = world[0]["message"].as_str().unwrap();
    assert!(world_msg.starts_with("Warning: tests/nested-patches.json initial_world:"));
    assert!(world_msg.contains("Use \"set\": { \"/active_session/token\": null }"));

    for (section, sub) in [
        ("steps[2].input.primary.patch", "primary"),
        ("steps[2].input.secondary.patch", "secondary"),
    ] {
        let found = by_section(section);
        assert_eq!(found.len(), 1, "{section}: {all:?}");
        assert_eq!(found[0]["step_id"], "nested-from-in-input");
        assert!(found[0]["message"]
            .as_str()
            .unwrap()
            .contains(&format!("step \"nested-from-in-input\" (input.{sub}):")));
    }

    let expanded = all
        .iter()
        .find(|w| w["step_id"] == "macro-expanded-null-in-patch")
        .expect("macro-expanded warning");
    assert_eq!(expanded["field_path"], "actor.delegation_id");
    assert_eq!(expanded["pointer"], "/actor/delegation_id");
    assert_eq!(expanded["exists_on_target"], true);
    assert!(res.doc()["steps"][3]["input"]["actor"]
        .get("delegation_id")
        .is_none());
}

#[test]
fn set_with_explicit_null_keeps_the_key_and_warns_nothing() {
    let doc = json!({
        "schema_version": "pdd.scenario.short.v1",
        "entry_path": "prompts/grant.prompt.md",
        "seeds": {
            "base_input": {"actor": {"user_id": "emp-1", "delegation_id": "del-1", "delegator_id": "mgr-1"}, "a/b": {"c~d": "old"}},
            "base_world": {"active_session": {"token": "tok-1"}}
        },
        "initial_world": {"$use": "base_world", "set": {"/active_session/token": null}},
        "steps": [{
            "id": "finance-reads-grant", "op": "read_grant", "from": "base_input",
            "patch": {"actor": {"user_id": "emp-2"}},
            "set": {"/actor/delegation_id": null, "/actor/delegator_id": null, "/a~1b/c~0d": null},
            "checks": {"1": [["result", "/ok", "=", true]]}
        }]
    });
    let res = compile_scenario(
        &doc,
        "tests/P22-clean-set.json",
        GRANT_STORY_PATH,
        Some(GRANT_STORY),
    );
    assert!(res.refusal().is_none(), "{:?}", res.refusal());
    assert!(res.changed());
    assert!(res.warnings().is_empty(), "{:?}", res.warnings());
    let out = res.doc();
    assert_eq!(
        out["initial_world"]["active_session"],
        json!({"token": null})
    );
    assert_eq!(
        out["steps"][0]["input"]["actor"],
        json!({"user_id": "emp-2", "delegation_id": null, "delegator_id": null})
    );
    assert_eq!(out["steps"][0]["input"]["a/b"], json!({"c~d": null}));
    let again = compile_scenario(
        out,
        "tests/P22-clean-set.json",
        GRANT_STORY_PATH,
        Some(GRANT_STORY),
    );
    assert!(!again.changed());
    assert!(again.warnings().is_empty());
}

// ---------------------------------------------------------------------------
// test/crlf-story-criteria.test.mjs
// ---------------------------------------------------------------------------

const STORY_NUMBERED_WITH_FLOW: &str = "# Greeter flow\n\n## Flow\n\n1. User opens terminal\n2. User runs greeter\n\n## Acceptance criteria  \t\n\n1. Prints hello on stdout\n   with trailing newline.\n2. Exits with code 0.\n\n## Notes\n\n1. Unrelated numbered note.\n";
const STORY_BULLETED: &str = "# Bulleted story\n\n## Acceptance\n\n- Returns 200 OK\n- Includes JSON body\n  with status field\n\n## Extra\n\n- Not a criterion\n";

fn line_ending_variants(text: &str) -> Vec<String> {
    let mixed: String = text
        .split('\n')
        .enumerate()
        .map(|(i, line)| {
            if i % 2 == 0 {
                format!("{line}\r\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect();
    vec![
        text.to_string(),
        text.replace('\n', "\r\n"),
        text.replace('\n', "\r"),
        mixed,
    ]
}

#[test]
fn acceptance_heading_and_criteria_parse_the_same_for_lf_crlf_cr_and_mixed_endings() {
    let mut yes = line_ending_variants(STORY_NUMBERED_WITH_FLOW);
    yes.extend(line_ending_variants(STORY_BULLETED).into_iter().take(3));
    yes.push("\u{feff}## Acceptance criteria\r\n\r\n1. Works.\r\n".to_string());
    for text in &yes {
        assert!(has_acceptance(text), "{text:?}");
    }
    for text in [
        "",
        "# Title\r\n\r\nNo criteria heading here.\r\n",
        "  ## Acceptance criteria\r\n\r\n1. Indented heading.\r\n",
        "See ## Acceptance criteria\r\n\r\n1. Inline heading.\r\n",
        "## Acceptance Criteria Notes\r\n\r\n1. Extra text on heading.\r\n",
    ] {
        assert!(!has_acceptance(text), "{text:?}");
    }

    let numbered = [
        "Prints hello on stdout with trailing newline.",
        "Exits with code 0.",
    ];
    for text in line_ending_variants(STORY_NUMBERED_WITH_FLOW) {
        assert_eq!(
            numbered_story_criteria(Some(&text), true),
            numbered,
            "{text:?}"
        );
        assert_eq!(
            numbered_story_criteria(Some(&text), false),
            numbered,
            "{text:?}"
        );
        assert_eq!(extract_story_criteria(Some(&text)), numbered, "{text:?}");
    }
    for text in line_ending_variants(STORY_BULLETED) {
        assert!(
            numbered_story_criteria(Some(&text), true).is_empty(),
            "{text:?}"
        );
        assert_eq!(
            extract_story_criteria(Some(&text)),
            ["Returns 200 OK", "Includes JSON body with status field"],
            "{text:?}"
        );
    }
}

#[test]
fn compile_and_bind_give_identical_output_for_lf_and_crlf_stories() {
    let short = serde_json::to_string_pretty(&json!({
        "story_path": "user_stories/greet.md",
        "entry_path": "prompts/greet.prompt.md",
        "steps": [{"id": "s1", "op": "cli", "input": {"argv": []}, "checks": {
            "1": ["result", "/stdout", "=", "hello\n"],
            "2": ["result", "/exit_code", "=", 0]
        }}]
    }))
    .unwrap();
    let sp = Some("user_stories/greet.md");
    let crlf = STORY_NUMBERED_WITH_FLOW.replace('\n', "\r\n");
    let lf_c = compile_scenario_text(
        &short,
        "tests/greet.json",
        sp,
        Some(STORY_NUMBERED_WITH_FLOW),
    )
    .unwrap();
    let crlf_c = compile_scenario_text(&short, "tests/greet.json", sp, Some(&crlf)).unwrap();
    assert!(lf_c.refusal().is_none() && crlf_c.refusal().is_none());
    assert_eq!(crlf_c.text(), lf_c.text());
    let texts: Vec<&str> = crlf_c.doc()["criteria"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["text"].as_str().unwrap())
        .collect();
    assert_eq!(
        texts,
        [
            "Prints hello on stdout with trailing newline.",
            "Exits with code 0."
        ]
    );

    let lf_b = bind_scenario_criteria_text(
        &short,
        "tests/greet.json",
        sp,
        Some(STORY_NUMBERED_WITH_FLOW),
    );
    let crlf_b = bind_scenario_criteria_text(&short, "tests/greet.json", sp, Some(&crlf));
    assert!(lf_b.refusal().is_none() && crlf_b.refusal().is_none());
    assert_eq!(crlf_b.text(), lf_b.text());
}

// ---------------------------------------------------------------------------
// Inline fake-binding scenarios (SQL, files, hash, service, decision, factory)
// ---------------------------------------------------------------------------

#[test]
fn fake_example_scenarios_compile_to_replayable_v1_checks() {
    let cases: [(&str, &str, &str); 6] = [
        (
            "database",
            "# database\n\n\
             As a developer testing a SQL lookup module, I want to query a seeded book table deterministically, so that I verify query results without opening a live database.\n\n\
             ## Acceptance criteria\n\n\
             1. Looking up book 1 returns Dune and leaves its stored row unchanged.\n",
            r#"{
  "entry_path": "prompts/fakes/database.prompt.md",
  "initial_world": {
    "database": {
      "schema": [
        "CREATE TABLE books (id INTEGER PRIMARY KEY, title TEXT NOT NULL)"
      ],
      "rows": {
        "books": [
          {
            "id": 1,
            "title": "Dune"
          }
        ]
      }
    }
  },
  "simulation": {
    "db.find": {
      "action": "sql.execute",
      "world_pointer": "/database",
      "statement": "SELECT title FROM books WHERE id = :id",
      "result_mode": "rows",
      "result_template": {
        "rows": []
      },
      "result_value_pointer": "/rows"
    }
  },
  "steps": [
    {
      "id": "seeded-book",
      "op": "findBook",
      "input": {
        "id": 1
      },
      "checks": {
        "1": [
          ["result", "/rows", "=", [{"title": "Dune"}]],
          ["world", "/database/rows/books", "=", [{"id": 1, "title": "Dune"}]]
        ]
      }
    }
  ]
}"#,
        ),
        (
            "files",
            "# files\n\n\
             As a developer testing a note reader module, I want to read a seeded UTF-8 file deterministically, so that file reads are verified without touching the host disk.\n\n\
             ## Acceptance criteria\n\n\
             1. Reading notes/hello.txt returns Hello followed by one newline.\n",
            r#"{
  "entry_path": "prompts/fakes/files.prompt.md",
  "initial_world": {
    "files": {
      "notes/hello.txt": {
        "content": "Hello\n",
        "is_symlink": false
      }
    }
  },
  "simulation": {
    "files.read": {
      "action": "blob.read",
      "world_pointer": "/files",
      "path_argument_pointer": "/path",
      "content_argument_pointer": null,
      "result_template": {
        "content": ""
      },
      "result_value_pointer": "/content"
    }
  },
  "steps": [
    {
      "id": "read-note",
      "op": "readNote",
      "input": {
        "path": "notes/hello.txt"
      },
      "checks": {
        "1": [
          ["result", "/content", "=", "Hello\n"]
        ]
      }
    }
  ]
}"#,
        ),
        (
            "hash",
            "# hash\n\n\
             As a developer testing a fingerprinting module, I want to hash exact UTF-8 input deterministically, so that the digest matches standard SHA-256 output.\n\n\
             ## Acceptance criteria\n\n\
             1. The fingerprint of \"abc\" returns its lowercase hexadecimal SHA-256 digest without modifying the input bytes.\n",
            r#"{
  "entry_path": "prompts/fakes/hash.prompt.md",
  "initial_world": {},
  "simulation": {
    "compute.hash_utf8": {
      "action": "compute",
      "result_template": {
        "value": null
      },
      "result_value_pointer": "/value"
    }
  },
  "steps": [
    {
      "id": "hash-abc",
      "op": "fingerprint",
      "input": {
        "text": "abc"
      },
      "checks": {
        "1": [
          ["result", "/value", "=", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"]
        ]
      }
    }
  ]
}"#,
        ),
        (
            "service",
            "# service\n\n\
             As a developer testing a service client wrapper, I want lookups to forward exact IDs to an injected callback deterministically, so that forwarding is verified without live network access.\n\n\
             ## Acceptance criteria\n\n\
             1. Looking up book-7 forwards that exact ID once and returns Available from the supplied reply.\n",
            r#"{
  "entry_path": "prompts/fakes/service.prompt.md",
  "initial_world": {
    "requests": []
  },
  "simulation": {
    "service.lookup": {
      "action": "port.write",
      "world_pointer": "/requests",
      "result_template": {
        "label": "Available"
      }
    }
  },
  "steps": [
    {
      "id": "lookup-book",
      "op": "lookup",
      "input": {
        "id": "book-7"
      },
      "checks": {
        "1": [
          ["result", "/label", "=", "Available"],
          ["world", "/requests", "=", [{"id": "book-7"}]]
        ]
      }
    }
  ]
}"#,
        ),
        (
            "decision",
            "# decision\n\n\
             As a developer testing a lookup decision module, I want to verify pure reply handling and service-backed lookups deterministically, so that no live network call is needed.\n\n\
             ## Acceptance criteria\n\n\
             1. A supplied unavailable reply shows Unavailable without a request; looking up book-7 requests it once and shows Available for an available reply.\n",
            r#"{
  "entry_path": "prompts/fakes/decision.prompt.md",
  "initial_world": {
    "requests": []
  },
  "simulation": {
    "service.lookup": {
      "action": "port.write",
      "world_pointer": "/requests",
      "result_template": {
        "available": true
      }
    }
  },
  "steps": [
    {
      "id": "pure-unavailable",
      "op": "decideReply",
      "input": {
        "reply": {
          "available": false
        }
      },
      "checks": {
        "1": [
          ["result", "/label", "=", "Unavailable"],
          ["world", "/requests", "=", []]
        ]
      }
    },
    {
      "id": "effect-available",
      "op": "doLookup",
      "input": {
        "id": "book-7"
      },
      "checks": {
        "1": [
          ["result", "/label", "=", "Available"],
          ["world", "/requests", "=", [{"id": "book-7"}]]
        ]
      }
    }
  ]
}"#,
        ),
        (
            "factory",
            "# factory\n\n\
             As a developer testing a stateful greeter factory, I want each created instance to keep its own prefix deterministically, so that greeting outputs are verified without external state.\n\n\
             ## Acceptance criteria\n\n\
             1. A greeter made with Hello followed by a space remembers it and greets Ada as Hello Ada.\n",
            r#"{
  "entry_path": "prompts/fakes/factory.prompt.md",
  "initial_world": {
    "instances": []
  },
  "simulation": {
    "instances.store": {
      "action": "collection.merge",
      "world_pointer": "/instances",
      "key_argument_pointer": "/handle",
      "value_argument_pointer": "/config",
      "item_key_pointer": "/handle",
      "item_value_pointer": "/config",
      "result_template": {
        "config": null
      },
      "result_value_pointer": "/config"
    },
    "instances.load": {
      "action": "collection.get",
      "world_pointer": "/instances",
      "key_argument_pointer": "/handle",
      "value_argument_pointer": null,
      "item_key_pointer": "/handle",
      "item_value_pointer": "/config",
      "result_template": {
        "config": null
      },
      "result_value_pointer": "/config"
    }
  },
  "steps": [
    {
      "id": "create",
      "op": "createGreeter",
      "input": {
        "prefix": "Hello "
      },
      "checks": {
        "1": [
          ["world", "/instances/0/config", "=", {"prefix": "Hello "}]
        ]
      }
    },
    {
      "id": "greet",
      "op": "greet",
      "input": {
        "handle": {
          "$step": "create#/handle"
        },
        "name": "Ada"
      },
      "checks": {
        "1": [
          ["result", "/text", "=", "Hello Ada"]
        ]
      }
    }
  ]
}"#,
        ),
    ];

    for (name, story, raw) in cases {
        let story_path = format!("user_stories/{name}.md");
        let res = compile_scenario_text(
            raw,
            &format!("tests/{name}.json"),
            Some(&story_path),
            Some(story),
        )
        .unwrap();
        assert!(res.refusal().is_none(), "{name}: {:?}", res.refusal());
        let doc = res.doc();
        assert_eq!(doc["schema_version"], V1_SCENARIO_SCHEMA, "{name}");
        assert_eq!(doc["story_path"], json!(story_path));
        let steps = doc["steps"].as_array().unwrap();
        assert!(!steps.is_empty());
        for step in steps {
            assert!(
                step["entry_path"]
                    .as_str()
                    .unwrap()
                    .starts_with("prompts/fakes/"),
                "{name}"
            );
            for check in step["checks"].as_array().unwrap() {
                assert_eq!(check["op"], "equals", "{name}");
                assert!(
                    ["result", "world"].contains(&check["target"].as_str().unwrap()),
                    "{name}"
                );
                assert!(
                    check["criterion_id"]
                        .as_str()
                        .unwrap()
                        .starts_with("ac-sha256-"),
                    "{name}"
                );
            }
        }
    }
}

#[test]
fn scoped_coverage_requires_an_exact_check_for_every_claim() {
    use pdd_core::discovery::preflight::{preflight_test_doc, PreflightCache};
    use pdd_core::workspace::WorkspacePolicy;
    use std::collections::{HashMap, HashSet};

    const STORY: &str = "user_stories/checkout.md";
    const PROMPT: &str = "prompts/checkout.prompt.md";
    let root = repo_with(&[
        (STORY, "# Checkout\n\n## Acceptance criteria\n\n1. Prints the receipt.\n2. Exits successfully.\n".into()),
        (PROMPT, "# Checkout\n\nPrint the receipt.\n".into()),
    ]);
    let visible: HashSet<String> = [STORY, PROMPT].into_iter().map(str::to_owned).collect();
    let mut cache = PreflightCache::default();
    let mut files = HashMap::new();
    for checked in 1..4 {
        for scoped in 1..4 {
            for exempted in 0..4 {
                let ids = |mask| {
                    (0..2)
                        .filter(move |index| mask & (1 << index) != 0)
                        .map(|index| format!("AC{}", index + 1))
                };
                let doc = json!({
                    "schema_version": "prompt-runtime.program-scenario.v1",
                    "story_path": STORY,
                    "criteria": ["AC1", "AC2"],
                    "criteria_scope": ids(scoped).collect::<Vec<_>>(),
                    "check_exemptions": ids(exempted).map(|id| json!({"criterion_id": id, "reason": "Verified manually."})).collect::<Vec<_>>(),
                    "initial_world": {},
                    "steps": [{
                        "step_id": "checkout", "entry_path": PROMPT, "operation": "run", "input": {},
                        "checks": ids(checked).map(|id| json!({
                            "criterion_id": id, "target": "result", "path": "/ok", "op": "equals", "value": true
                        })).collect::<Vec<_>>()
                    }]
                });
                let result = preflight_test_doc(
                    root.path(),
                    &visible,
                    &WorkspacePolicy::default(),
                    "tests/checkout.part1.json",
                    Some(STORY),
                    Some(&doc),
                    1,
                    None,
                    None,
                    true,
                    false,
                    &mut cache,
                    &mut files,
                );
                if scoped & !checked == 0 {
                    assert!(result.refusals.is_empty(), "{doc}: {:?}", result.refusals);
                    let coverage = result.coverage.unwrap();
                    assert_eq!(
                        coverage.unchecked(STORY).is_none(),
                        checked | exempted == 3,
                        "{doc}"
                    );
                } else {
                    assert_eq!(result.refusals[0].section(), "criteria_scope", "{doc}");
                    assert_eq!(result.refusals[0].code(), "unchecked-criteria", "{doc}");
                    assert!(result.coverage.is_none(), "{doc}");
                }
            }
        }
    }
}

//! Ports of JS lint tests (test/core/lint/*, test/svg-layout, test/screen-label-ownership.*,
//! test/story-quality-lint, test/ai-lint-engine) that exercise the pdd-lint public API.
//! CLI-level behavior lives in crates/pdd-cli/tests/js_port_lint_cli.rs.

use pdd_lint::ai_lint::{load_base_trusted_review_scope, verify_candidate_findings};
use pdd_lint::rules::config::{load_project_lint_config, load_project_lint_config_from_value};
use pdd_lint::rules::diff_spotlight::{
    analyze_diff_entries, find_conflict_markers, find_executable_only_markers, run_diff_spotlight,
    DiffSpotlightEntry,
};
use pdd_lint::rules::prompt_rules::{
    collect_markdown_integrity_findings, collect_prompt_dependency_findings_with_root,
};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest};
use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use pdd_lint::story::{is_lintable_story_path, lint_story};
use pdd_lint::ui::screen_compare::{evaluate_screen_comparison, ScreenPart, ScreenViewport};
use pdd_lint::ui::screen_design::BoundingBox;
use pdd_lint::ui::{lint_svg_layouts, SvgLayoutRequest};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(["-c", "user.name=Test", "-c", "user.email=test@example.com"])
        .args(args)
        .current_dir(root)
        .output()
        .expect("run git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write(root: &Path, rel: &str, body: &str) {
    let abs = root.join(rel);
    fs::create_dir_all(abs.parent().unwrap()).unwrap();
    fs::write(abs, body).unwrap();
}

fn init_repo(root: &Path, files: &[(&str, &str)]) {
    git(root, &["init", "-q", "-b", "main"]);
    for (rel, body) in files {
        write(root, rel, body);
    }
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "init"]);
}

fn project(
    root: &Path,
    trust_base_ref: Option<&str>,
    enforce: bool,
) -> pdd_lint::rules::ProjectLintResult {
    lint_repo_project(ProjectLintRequest {
        root,
        files: None,
        prompt_paths: None,
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: None,
        trust_base_ref,
        enforce_base_trust: enforce,
        require_full_story_criteria: false,
    })
}

// test/core/lint/test-inventory.test.mjs + tier0-structural-lint.test.mjs (diff-focus-only)
#[test]
fn conflict_and_focus_detectors_match_complete_blocks_and_executable_markers() {
    let conflict_cases: &[(&str, &str, usize)] = &[
        ("<<<<<<< HEAD\n=======\n>>>>>>> main\n", "src/conflict.mjs", 1),
        ("Title\n=======\nBody\n", "docs/guide.rst", 0),
        ("<<<<<<< HEAD\nconst a = 1;\n", "src/unclosed.mjs", 0),
        ("const a = 1;\n>>>>>>> main\n", "src/tail.mjs", 0),
        (
            "<<<<<<< HEAD\nconst a = 1;\n||||||| base\nconst a = 0;\n=======\nconst a = 2;\n>>>>>>> main\n",
            "src/diff3.mjs",
            1,
        ),
        (
            "# Prompt\n\n<<<<<<< HEAD\nRule A\n=======\nRule B\n>>>>>>> main\n",
            "prompts/a.prompt.md",
            1,
        ),
        (
            "# Doc\n\n```diff\n<<<<<<< HEAD\na\n=======\nb\n>>>>>>> main\n```\n",
            "docs/merge.md",
            0,
        ),
    ];
    for (src, path, want) in conflict_cases {
        assert_eq!(find_conflict_markers(src, path).len(), *want, "{path}");
    }

    let js = [
        "// it.only(\"commented out\")",
        "const sample = \"describe.only('in string')\";",
        "const re = /test\\.only\\(/;",
        "describe.only(\"focused suite\", () => {",
        "  it.only(\"focused test\", () => {});",
        "  fit(\"jasmine fit\", () => {});",
        "  fdescribe(\"jasmine fdescribe\", () => {});",
        "});",
    ]
    .join("\n");
    let hits: Vec<(usize, String)> = find_executable_only_markers(&js, "test/sample.test.mjs")
        .iter()
        .map(|h| (h.line(), h.marker().to_string()))
        .collect();
    assert_eq!(
        hits,
        vec![
            (4, "describe.only".to_string()),
            (5, "it.only".to_string()),
            (6, "fit".to_string()),
            (7, "fdescribe".to_string()),
        ]
    );
    let py = "# @pytest.mark.only\n@pytest.mark.only\ndef test_focused():\n    assert True\n";
    let py_hits = find_executable_only_markers(py, "tests/test_sample.py");
    assert_eq!(py_hits.len(), 1);
    assert_eq!(
        (py_hits[0].line(), py_hits[0].marker()),
        (2, "@pytest.mark.only")
    );
    for (src, path, want) in [
        (
            "it.only(\"fixture\", () => {});",
            "test/fixtures/sample.test.mjs",
            0,
        ),
        ("it.only(\"prod\", () => {});", "src/app.mjs", 0),
        ("const m = fit(x, y);\n", "test/model.test.js", 0),
        ("it 'works', focus: true do\nend\n", "spec/app_spec.rb", 1),
    ] {
        assert_eq!(
            find_executable_only_markers(src, path).len(),
            want,
            "{path}"
        );
    }

    let report = analyze_diff_entries(&[DiffSpotlightEntry {
        status: "M".into(),
        old_path: "test/sample.test.mjs".into(),
        new_path: "test/sample.test.mjs".into(),
        before: String::new(),
        after: "test.only(\"focused\", () => {});\n".into(),
        untracked: None,
    }]);
    assert!(!report.ok());
    assert_eq!(report.errors().len(), 1);
    assert_eq!(report.errors()[0].code(), "diff-focus-only");
    assert!(report.errors()[0].formatted().contains("[diff-focus-only]"));
}

// test/core/lint/test-inventory.test.mjs
#[test]
fn diff_spotlight_quiet_on_harness_edits_hard_fails_markers_and_rejects_bad_base() {
    let dir = tempdir().unwrap();
    let repo = dir.path();
    init_repo(
        repo,
        &[
            (
                "package.json",
                "{\"name\":\"demo\",\"scripts\":{\"test\":\"node --test\"}}\n",
            ),
            ("test/__snapshots__/app.snap", "snap v1\n"),
            ("src/a.mjs", "export const a = 1;\n"),
        ],
    );
    git(repo, &["checkout", "-q", "-b", "feature"]);
    write(repo, "test/__snapshots__/app.snap", "snap v2\n");
    write(
        repo,
        "package.json",
        "{\"name\":\"demo\",\"scripts\":{\"test\":\"node --test --concurrency=1\"}}\n",
    );
    let clean = run_diff_spotlight(repo, Some("main"), None);
    assert!(clean.ok(), "{:?}", clean.errors());

    write(
        repo,
        "src/conflict.mjs",
        "<<<<<<< HEAD\nconst a = 1;\n=======\nconst a = 2;\n>>>>>>> main\n",
    );
    write(
        repo,
        "test/focused.test.mjs",
        "it.only('focused', () => {});\n",
    );
    let failed = run_diff_spotlight(repo, Some("main"), None);
    assert!(!failed.ok());
    let codes: Vec<&str> = failed.errors().iter().map(|e| e.code()).collect();
    assert!(codes.contains(&"diff-conflict-marker"), "{codes:?}");
    assert!(codes.contains(&"diff-focus-only"), "{codes:?}");
    for e in failed.errors() {
        assert!(
            e.formatted().contains("Fix:") && e.formatted().contains("Rerun: `pdd lint --diff`"),
            "{}",
            e.formatted()
        );
    }

    let bad = run_diff_spotlight(repo, Some("refs/heads/does-not-exist"), None);
    assert!(!bad.ok());
    assert!(!bad.base_available());
    assert!(bad.invalid_explicit_base());
    assert!(bad
        .errors()
        .iter()
        .any(|e| e.code() == "diff-base-unavailable"));
}

#[test]
fn lint_diff_warns_on_changed_legacy_prompt_extension_and_stays_quiet_on_prompt_md_or_other_files()
{
    let dir = tempdir().unwrap();
    let repo = dir.path();
    init_repo(
        repo,
        &[
            ("prompts/legacy.prompt", "Legacy prompt text v1\n"),
            (
                "prompts/modern.prompt.md",
                "# Modern\n\nOwn `src/modern.rs`.\n\n## Dependencies\nNone.\n",
            ),
            ("src/other.rs", "pub fn x() -> i32 { 1 }\n"),
        ],
    );
    git(repo, &["checkout", "-q", "-b", "feature"]);

    // Modify a legacy *.prompt file: --diff must warn in both human and JSON modes.
    write(repo, "prompts/legacy.prompt", "Legacy prompt text v2\n");
    let words: Vec<String> = Vec::new();
    let mut text_out = String::new();
    let mut text_err = String::new();
    let req_text = LocalLintRequest {
        diff: Some(Some("main")),
        ..LocalLintRequest::new(repo, &words)
    };
    let code = run_local_lint_buffered(&req_text, &mut text_out, &mut text_err);
    assert_eq!(code, 0, "out={text_out} err={text_err}");
    assert!(
        text_out.contains("[diff-legacy-prompt]")
            && text_out.contains("prompts/legacy.prompt")
            && text_out.contains(".prompt.md"),
        "expected diff-legacy-prompt warning, got out={text_out} err={text_err}"
    );
    assert!(text_out.contains("1 warning"), "out={text_out}");

    let mut json_out = String::new();
    let mut json_err = String::new();
    let req_json = LocalLintRequest {
        json: true,
        diff: Some(Some("main")),
        ..LocalLintRequest::new(repo, &words)
    };
    let code_json = run_local_lint_buffered(&req_json, &mut json_out, &mut json_err);
    assert_eq!(code_json, 0, "out={json_out} err={json_err}");
    let doc: Value = serde_json::from_str(&json_out).expect("valid json");
    assert_eq!(doc["ok"], true);
    assert!(doc["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|w| w.as_str().unwrap_or("").contains("[diff-legacy-prompt]")));
    assert!(doc["findings"].as_array().unwrap().iter().any(|f| {
        f["code"] == "diff-legacy-prompt"
            && f["severity"] == "warn"
            && f["path"] == "prompts/legacy.prompt"
    }));

    // Revert legacy.prompt and edit modern.prompt.md + src/other.rs: zero legacy warnings.
    git(repo, &["checkout", "--", "prompts/legacy.prompt"]);
    write(
        repo,
        "prompts/modern.prompt.md",
        "# Modern\n\nOwn `src/modern.rs`. Updated.\n\n## Dependencies\nNone.\n",
    );
    write(repo, "src/other.rs", "pub fn x() -> i32 { 2 }\n");
    let mut clean_json = String::new();
    let mut clean_err = String::new();
    let clean_code = run_local_lint_buffered(&req_json, &mut clean_json, &mut clean_err);
    assert_eq!(clean_code, 0, "out={clean_json} err={clean_err}");
    let clean_doc: Value = serde_json::from_str(&clean_json).expect("valid json");
    assert!(
        !clean_doc["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "diff-legacy-prompt"),
        "modern.prompt.md and unrelated files must not trigger diff-legacy-prompt: {clean_doc}"
    );
}

fn svg_setup(prose: &str, svg: Option<&str>) -> tempfile::TempDir {
    let dir = tempdir().unwrap();
    let fixtures = repo_root().join("test/fixtures/svg-layout");
    for name in ["game.prompt.md", "game.ui.svg"] {
        fs::copy(fixtures.join(name), dir.path().join(name)).unwrap();
    }
    fs::write(dir.path().join("game.prompt.md"), prose).unwrap();
    if let Some(s) = svg {
        fs::write(dir.path().join("game.ui.svg"), s).unwrap();
    }
    dir
}

fn svg_warnings(root: &Path, files: &[&str]) -> Vec<String> {
    let files: Vec<String> = files.iter().map(|s| s.to_string()).collect();
    lint_svg_layouts(
        &SvgLayoutRequest {
            root,
            files: &files,
            prompt_paths: None,
            skip_missing_drawing: false,
        },
        None,
        None,
    )
}

const GAME: &[&str] = &["game.prompt.md", "game.ui.svg"];

// test/svg-layout.test.mjs
#[test]
fn svg_layout_links_viewbox_unsafe_content_comments_and_css() {
    let fixture_prose =
        fs::read_to_string(repo_root().join("test/fixtures/svg-layout/game.prompt.md")).unwrap();
    let d = svg_setup(&fixture_prose, None);
    assert_eq!(svg_warnings(d.path(), GAME), Vec::<String>::new());

    // Malformed, unknown entity, script and zero viewBox -> exactly one warning each.
    // (JS also warned on extreme/hairline viewBox ratios; Rust does not: recorded as a gap.)
    for svg in [
        "<svg><text>broken</svg>",
        "<svg><text>&unknown;</text></svg>",
        "<svg><script>alert(1)</script></svg>",
        "<svg viewBox=\"0 0 0 100\"><text>zero</text></svg>",
    ] {
        let d = svg_setup("![drawing](game.ui.svg)", Some(svg));
        let w = svg_warnings(d.path(), GAME);
        assert_eq!(w.len(), 1, "{svg}: {w:?}");
        assert!(
            w[0].contains("drawing:") || w[0].contains("viewBox:"),
            "{w:?}"
        );
    }

    // Missing, symlinked and escaping drawing links.
    let d = svg_setup("![drawing](game.ui.svg)", None);
    fs::remove_file(d.path().join("game.ui.svg")).unwrap();
    assert!(svg_warnings(d.path(), GAME)[0].contains("game.ui.svg: drawing:"));
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(
            repo_root().join("test/fixtures/svg-layout/game.ui.svg"),
            d.path().join("game.ui.svg"),
        )
        .unwrap();
        assert!(svg_warnings(d.path(), GAME)[0].contains("symlink"));
    }
    fs::write(
        d.path().join("game.prompt.md"),
        "![drawing](../escape.ui.svg)",
    )
    .unwrap();
    assert!(svg_warnings(d.path(), GAME)[0].contains("escapes repository"));

    // Inert DOCTYPE + PNG data URI pass; simple CSS selectors and shortcut reference links pass.
    // (JS also accepted combinators like `g .card > rect`; Rust warns: recorded as a gap.)
    let inkscape = "<!DOCTYPE svg PUBLIC \"-//W3C//DTD SVG 1.1//EN\" \"http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd\">\n<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 420 220\"><image href=\"data:image/png;base64,iVBORw0KGgo=\" width=\"16\" height=\"16\"/><rect width=\"420\" height=\"220\"/></svg>";
    let d = svg_setup("![drawing](game.ui.svg)", Some(inkscape));
    let w = svg_warnings(d.path(), GAME);
    assert!(w.is_empty(), "{w:?}");
    let d = svg_setup(
        "![view]\n[view]: game.ui.svg\nVisible",
        Some("<svg viewBox=\"0 0 200 100\"><style>.hidden { display:none } rect { fill: #fff }</style><text class=\"hidden\">SECRET</text><text>Visible</text></svg>"),
    );
    let w = svg_warnings(d.path(), GAME);
    assert!(w.is_empty(), "{w:?}");

    // Local fragment paint passes with CSS quotes; external resources warn.
    for resource in ["url(#paint)", "url('#paint')", "url(&quot;#paint&quot;)"] {
        let src = format!("<svg viewBox=\"0 0 200 100\"><defs><linearGradient id=\"paint\"><stop stop-color=\"red\"/></linearGradient></defs><rect fill=\"{resource}\"/></svg>");
        let d = svg_setup("![drawing](game.ui.svg)", Some(&src));
        assert!(svg_warnings(d.path(), GAME).is_empty(), "{resource}");
        fs::write(
            d.path().join("game.ui.svg"),
            src.replace("#paint\"", "https://example.test/paint.svg#paint\"")
                .replacen("'#paint'", "'https://example.test/paint.svg#paint'", 1)
                .replacen(
                    "&quot;#paint&quot;",
                    "&quot;https://example.test/paint.svg#paint&quot;",
                    1,
                )
                .replacen(
                    "url(#paint)",
                    "url(https://example.test/paint.svg#paint)",
                    1,
                ),
        )
        .unwrap();
        let w = svg_warnings(d.path(), GAME);
        assert!(
            w.iter().any(|x| x.contains("external SVG resources")),
            "{resource}: {w:?}"
        );
    }

    // Comments: valid ones ignored, malformed ones warn in drawing.
    let prose = "![drawing](game.ui.svg)\nVisible\n<!-- Missing -->";
    let d = svg_setup(prose, Some("<svg viewBox=\"0 0 100 50\"><!-- <script>unsafe only as active markup</script> --><text>Visible</text></svg>"));
    let w = svg_warnings(d.path(), GAME);
    assert!(w.is_empty(), "{w:?}");
    for comment in ["<!-- unterminated", "<!-- bad -- content -->"] {
        let d = svg_setup(
            prose,
            Some(&format!("<svg>{comment}<text>Visible</text></svg>")),
        );
        let w = svg_warnings(d.path(), GAME);
        assert_eq!(w.len(), 1, "{comment}: {w:?}");
        assert!(w[0].contains("drawing:"), "{w:?}");
    }
    let d = svg_setup(
        prose,
        Some("<svg><!-- harmless --><script>alert(1)</script></svg>"),
    );
    assert!(svg_warnings(d.path(), GAME)[0].contains("unsafe"));

    // Project lint: <!ENTITY> is an svg-unsafe-content error, link-style advice is not reported.
    let d = svg_setup("# UI\n\n![drawing](game.ui.svg)\n", Some("<!DOCTYPE svg [<!ENTITY x \"boom\">]><svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\"><text>&x;</text></svg>"));
    git(d.path(), &["init", "-q"]);
    git(d.path(), &["add", "-A"]);
    let res = project(d.path(), None, false);
    assert!(!res.ok());
    assert!(res
        .findings()
        .iter()
        .any(|f| f.code() == "svg-unsafe-content" && f.severity() == "error"));
}

// test/authoring-lint-parity.test.mjs: SVG layer must stay quiet on repos without drawings.
#[test]
fn svg_layout_has_zero_false_positives_on_port_prose_and_caller_links() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let files = [
        ("prompts/board2048.prompt.md", "# 2048 board\n\nOwn `src/board2048.mjs`. Expose `move({ direction })` returning `{ moved, saved }`.\n\n## Domain decisions\n\nCall injected port `storage.save({ board })` returning `{ ok }` after sliding tiles.\n"),
        ("prompts/native-adapter.prompt.md", "---\nkind: native-only\nreason: Binds OS process signals and stdio.\n---\n\n# Native adapter\n\nOwn `src/native-adapter.mjs`.\n"),
        ("prompts/board.prompt.md", "# Board screen\n\nOwn `src/board.mjs`.\n\n## Dependencies\n\nNone.\n\n## Caller navigation\n\nLaunched by [Native adapter](native-adapter.prompt.md).\n"),
        ("test/fixtures/broken/app-map.json", "{not valid json"),
    ];
    for (rel, body) in files {
        write(root, rel, body);
    }
    let names: Vec<&str> = files.iter().map(|(r, _)| *r).collect();
    assert!(svg_warnings(root, &names).is_empty());
}

fn part(
    kind: &str,
    value: &str,
    node: usize,
    ancestors: Vec<usize>,
    visible: bool,
    region: Option<&str>,
    rect: BoundingBox,
) -> ScreenPart {
    ScreenPart {
        kind: kind.into(),
        value: value.into(),
        node,
        ancestors,
        tokens: None,
        region: region.map(String::from),
        rect,
        visible,
    }
}

fn bbox(x: f64, y: f64, width: f64, height: f64) -> BoundingBox {
    BoundingBox {
        x,
        y,
        width,
        height,
    }
}

// test/screen-label-ownership.vectors.test.mjs
#[test]
fn screen_label_ownership_vectors_replay_against_rust_compare() {
    let path = repo_root().join("fixtures/native-cases/screen-label-ownership.json");
    let vectors: Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    let cases = vectors["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    for case in cases {
        let id = case["case_id"].as_str().unwrap();
        let input = &case["input"];
        let reply = &case["browser_reply"];
        let drawing = format!(
            "{}/{}",
            input["cwd"].as_str().unwrap(),
            input["drawingPath"].as_str().unwrap()
        );
        assert!(
            vectors["files"].get(&drawing).is_some(),
            "{id}: drawing {drawing} is declared"
        );
        let viewport: ScreenViewport = serde_json::from_value(reply["viewport"].clone()).unwrap();
        let reference: Vec<ScreenPart> =
            serde_json::from_value(reply["reference"].clone()).unwrap();
        let actual: Vec<ScreenPart> = serde_json::from_value(reply["actual"].clone()).unwrap();
        let report = evaluate_screen_comparison(
            input["drawingPath"].as_str().unwrap(),
            input["url"].as_str().unwrap(),
            viewport,
            &reference,
            &actual,
            None,
        );
        let result = serde_json::to_value(&report).unwrap();
        for check in case["checks"].as_array().unwrap() {
            assert_eq!(check["target"], "result", "{id}");
            let ptr = check["path"].as_str().unwrap();
            let got = result
                .pointer(ptr)
                .unwrap_or_else(|| panic!("{id}: missing {ptr}"));
            match check["op"].as_str().unwrap() {
                "equals" => assert_eq!(got, &check["value"], "{id} {ptr}"),
                "count" => assert_eq!(
                    got.as_array().unwrap().len() as u64,
                    check["value"].as_u64().unwrap(),
                    "{id} {ptr}"
                ),
                other => panic!("{id}: unsupported op {other}"),
            }
        }
    }
}

// test/screen-label-ownership.formal.test.mjs: 2 x 3^3 x 2 = 108 configurations.
#[test]
fn screen_label_ownership_formal_all_108_configurations() {
    let viewport = ScreenViewport {
        width: 400.0,
        height: 400.0,
    };
    let region_box = bbox(20.0, 20.0, 100.0, 80.0);
    let label_box = bbox(30.0, 45.0, 55.0, 20.0);
    let states = ["absent", "visible", "hidden"];
    let mut cases = 0;
    for owned in [true, false] {
        let reference = vec![
            part("id", "box", 1, vec![], true, None, region_box),
            part(
                "text",
                "READY",
                2,
                if owned { vec![1] } else { vec![] },
                true,
                owned.then_some("box"),
                label_box,
            ),
        ];
        for self_s in states {
            for nested in states {
                for outside in states {
                    for reverse in [false, true] {
                        let eligible: Vec<&str> = if owned {
                            vec![self_s, nested]
                        } else {
                            vec![self_s, nested, outside]
                        };
                        let expected = if eligible.contains(&"visible") {
                            "pass"
                        } else if eligible.contains(&"hidden") {
                            "hidden"
                        } else {
                            "missing"
                        };
                        let mut actual =
                            vec![part("id", "box", 10, vec![], true, None, region_box)];
                        for (state, node, anc) in [
                            (self_s, 10usize, vec![]),
                            (nested, 12, vec![11, 10]),
                            (outside, 13, vec![]),
                        ] {
                            if state != "absent" {
                                actual.push(part(
                                    "text",
                                    "READY",
                                    node,
                                    anc,
                                    state == "visible",
                                    None,
                                    label_box,
                                ));
                            }
                        }
                        if reverse {
                            actual.reverse();
                        }
                        let report = evaluate_screen_comparison(
                            "bounded.ui.svg",
                            "https://example.test/bounded",
                            viewport,
                            &reference,
                            &actual,
                            None,
                        );
                        let ctx = format!("owned={owned} self={self_s} nested={nested} outside={outside} reverse={reverse}");
                        assert_eq!(report.rows.len(), 2, "{ctx}");
                        assert_eq!(
                            (report.rows[0].kind.as_str(), report.rows[0].status.as_str()),
                            ("id", "pass"),
                            "{ctx}"
                        );
                        assert_eq!(report.rows[1].kind, "text", "{ctx}");
                        assert_eq!(report.rows[1].status, expected, "{ctx}");
                        assert_eq!(report.passed, expected == "pass", "{ctx}");
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 108);
}

// test/core/lint/lint-config.test.mjs
#[test]
fn project_lint_config_loads_rules_disable_notes_and_refuses_invalid() {
    let dir = tempdir().unwrap();
    fs::write(
        dir.path().join("pdd.json"),
        json!({"lint": {
            "commands": ["echo ignored"],
            "mutation_command": "echo ignored",
            "disable": ["prompt-dependency-cycle"],
            "rules": {"prompt-missing-title": "error"}
        }})
        .to_string(),
    )
    .unwrap();
    let cfg = load_project_lint_config(dir.path());
    assert!(cfg.is_configured());
    assert!(cfg.config_errors().is_empty());
    assert_eq!(
        cfg.rule_severities()
            .get("prompt-missing-title")
            .map(String::as_str),
        Some("error")
    );
    assert!(cfg.disabled_rules().contains("prompt-dependency-cycle"));
    for key in ["lint.commands", "lint.mutation_command"] {
        assert!(
            cfg.notes().iter().any(|n| n.contains(key)),
            "{key}: {:?}",
            cfg.notes()
        );
    }

    let bad = json!({"lint": {"rules": {"prompt-missing-title": "fatal"}}});
    let c = load_project_lint_config_from_value(&bad);
    assert!(c.is_configured());
    assert_eq!(c.config_errors().len(), 1, "{bad}");
    assert_eq!(c.config_errors()[0].code(), "lint-config-invalid");

    let bad_json = tempdir().unwrap();
    fs::write(bad_json.path().join("pdd.json"), "{ \"lint\": ").unwrap();
    let c = load_project_lint_config(bad_json.path());
    assert!(
        c.json_errors().iter().any(|e| e.code() == "invalid-json"),
        "{:?}",
        c.json_errors().iter().map(|e| e.code()).collect::<Vec<_>>()
    );

    #[cfg(unix)]
    {
        let outside = dir.path().join("outside.json");
        fs::write(&outside, "{\"lint\":{}}").unwrap();
        let sym = tempdir().unwrap();
        std::os::unix::fs::symlink(&outside, sym.path().join("pdd.json")).unwrap();
        let c = load_project_lint_config(sym.path());
        assert!(
            c.config_errors()
                .iter()
                .chain(c.json_errors())
                .any(|e| e.detail().contains("symlink")),
            "{:?}",
            c.config_errors()
                .iter()
                .chain(c.json_errors())
                .map(|e| e.detail())
                .collect::<Vec<_>>()
        );
    }
}

// test/story-quality-lint.test.mjs
#[test]
fn story_path_selection_and_story_lint_structural_rules() {
    for (path, want) in [
        ("user_stories/place-order.md", true),
        ("user_stories/journeys/J1-order.md", true),
        ("pdd/stories/place-order.md", true),
        ("examples/shop/user_stories/checkout.md", true),
        ("user_stories/PLAN.md", false),
        ("pdd/stories/PLAN.md", false),
        ("user_stories/plan.md", false),
        ("user_stories/README.md", false),
        ("docs/story-guide.md", false),
        ("../user_stories/escape.md", false),
        ("/abs/user_stories/escape.md", false),
    ] {
        assert_eq!(is_lintable_story_path(path), want, "{path}");
    }
    for name in ["place-order.md", "unknown-item.md"] {
        let text = fs::read_to_string(
            repo_root()
                .join("test/fixtures/harbor/user_stories")
                .join(name),
        )
        .unwrap();
        let res = lint_story(&text, &format!("user_stories/{name}"), true);
        assert!(res.ok(), "{name}: {:?}", res.problems());
    }
    let domain = "# Pin Apple Silicon model release and transition draft => published\n\nAs a release engineer on macOS (Apple Silicon), I want to verify commit `0123456789abcdef0123456789abcdef01234567` and opcode `0x38` AST bitmask output, so that model releases stay reproducible.\n\n## Acceptance criteria\n\n1. Running `release promote` transitions status `draft => published` and prints header byte `0x38`.\n2. Output displays pinned revision and exits with code 0.\n\n```text\nstatus: draft => published\n```\n";
    assert!(lint_story(domain, "user_stories/release-promote.md", true).ok());
    let mut trailing = String::from("# Export report\n\nAs an analyst, I want a CSV download, so that I can open it.\n\n## Acceptance criteria\n\n1. Clicking Export downloads `report.csv`.\n2. Empty months download a header-only file.\n");
    trailing.push_str(&"\n".repeat(40));
    assert!(lint_story(&trailing, "user_stories/export-report.md", true).ok());

    let missing = lint_story(
        "# Update profile\n\nAs an account holder, I want profile saves, so that settings persist.",
        "user_stories/missing-ac.md",
        true,
    );
    assert!(!missing.ok());
    let codes: Vec<&str> = missing.problems().iter().map(|p| p.code()).collect();
    assert_eq!(codes, vec!["story-missing-criteria"]);
    assert_eq!(missing.problems()[0].line(), 1);
    let empty = lint_story(
        "# Export receipt\n\nAs a shop owner, I want a receipt PDF.\n\n## Acceptance criteria\n\n## Rules to check\n\n- Totals match line items.\n",
        "user_stories/empty-ac.md",
        true,
    );
    assert!(empty
        .problems()
        .iter()
        .any(|p| p.code() == "story-missing-criteria"));
}

// test/story-quality-lint.test.mjs: prompts/test/** is refused.
#[test]
fn test_prompt_paths_are_recognised() {
    use pdd_core::ownership::is_test_prompt_path;
    for bad in [
        "prompts/test/calc.prompt.md",
        "prompts/tests/unit/calc.prompt.md",
        "prompts/__tests__/calc.prompt.md",
        "test/calc.prompt.md",
        "tests/calc.prompt.md",
        "__tests__/calc.prompt.md",
        "prompts/calc.test.prompt.md",
        "prompts/calc.spec.prompt.md",
    ] {
        assert!(is_test_prompt_path(bad), "{bad}");
    }
    for ok in [
        "prompts/bound.prompt.md",
        "prompts/cli/test-selection.prompt.md",
        "prompts/cli/compiled-test.prompt.md",
        "test/fixtures/harbor/prompts/place_order.prompt.md",
        "../prompts/test/escape.prompt.md",
        "test/calc.test.mjs",
    ] {
        assert!(!is_test_prompt_path(ok), "{ok}");
    }
}

// test/core/lint/tier0-structural-lint.test.mjs (Improvements 2 and 3)
#[test]
fn markdown_integrity_and_exact_case_relative_links() {
    let fence = collect_markdown_integrity_findings(
        "# Broken fence\n\n```json\n{ \"ok\": true",
        "prompts/cut.prompt.md",
    );
    assert_eq!(fence.len(), 1);
    assert_eq!(
        (
            fence[0].code(),
            fence[0].default_severity(),
            fence[0].line()
        ),
        ("truncated-markdown-fence", "error", 3)
    );
    let table = "# Truncated table\n\n| Operation | Input | Output |\n| --- | --- | --- |\n| create | `{ id }` | `{ ok: true }` |\n| delete | `{ id }` | O";
    let t = collect_markdown_integrity_findings(table, "prompts/cut-table.prompt.md");
    assert_eq!(t.len(), 1);
    assert_eq!(
        (t[0].code(), t[0].default_severity(), t[0].line()),
        ("truncated-markdown-table", "warn", 6)
    );
    assert!(collect_markdown_integrity_findings(
        &format!("{table}\n\n## Dependencies\nNone.\n"),
        "p.prompt.md"
    )
    .is_empty());
    let valid = "# Valid table\n\n| Operation | Pattern | Result |\n| --- | --- | --- |\n| match | `a \\| b` | `true` |\n\n```markdown\n| Ignored | Inside |\n| --- | --- |\n| cut\n```\n\n## Dependencies\nNone.";
    assert!(collect_markdown_integrity_findings(valid, "p.prompt.md").is_empty());

    let dir = tempdir().unwrap();
    let root = dir.path();
    let main = "# Main\n\nSee [valid guide](../docs/Guide.md#intro) and [wrong case](../docs/guide.md) and [missing](../docs/ghost.md).\nInline code `[ignored](../docs/no-such-inline.md)` and:\nUse `foo [also ignored](../docs/no-such-multiline.md)\nbar` safely.\n<!-- [comment ignored](../docs/no-such-comment.md) -->\n```markdown\n[fenced ignored](../docs/no-such-fence.md)\n```\n\n## Dependencies\n- [helper exact](Helper.prompt.md)\n- [helper wrong case](helper.prompt.md)\n";
    init_repo(
        root,
        &[
            ("docs/Guide.md", "# Guide\n"),
            (
                "prompts/Helper.prompt.md",
                "# Helper\n\n## Dependencies\nNone.\n",
            ),
            ("prompts/main.prompt.md", main),
        ],
    );
    let visible: Vec<String> = [
        "docs/Guide.md",
        "prompts/Helper.prompt.md",
        "prompts/main.prompt.md",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let findings = collect_prompt_dependency_findings_with_root(
        &["prompts/main.prompt.md".to_string()],
        &visible,
        |p| fs::read_to_string(root.join(p)).ok(),
        Some(root),
    );
    let deps: Vec<_> = findings
        .iter()
        .filter(|f| f.code() == "broken-dependency-link")
        .collect();
    assert_eq!(
        deps.len(),
        1,
        "{:?}",
        findings.iter().map(|f| f.detail()).collect::<Vec<_>>()
    );
    assert!(
        deps[0]
            .detail()
            .contains("actual path on disk is \"prompts/Helper.prompt.md\""),
        "{}",
        deps[0].detail()
    );
    let rels: Vec<_> = findings
        .iter()
        .filter(|f| f.code() == "broken-relative-link")
        .collect();
    assert_eq!(
        rels.len(),
        2,
        "{:?}",
        rels.iter().map(|f| f.detail()).collect::<Vec<_>>()
    );
    assert!(rels.iter().any(|f| f.detail().contains("docs/guide.md")
        && f.detail()
            .contains("actual path on disk is \"docs/Guide.md\"")));
    assert!(rels.iter().any(|f| f.detail().contains("docs/ghost.md")));
    assert!(!findings.iter().any(|f| f.detail().contains("no-such-")));
}

// test/ai-lint-engine.test.mjs + agnostic-matrix Matrix 5 / Matrix 7
#[test]
fn ai_lint_cache_precedence_review_scope_and_candidate_verification() {
    use pdd_lint::ai_lint::verify::resolve_ai_lint_cache_dir;
    use std::collections::BTreeMap;
    let env = |pairs: &[(&str, &str)]| -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    };
    for (pairs, want) in [
        (
            vec![
                ("PDD_CACHE_DIR", "/tmp/c1"),
                ("XDG_CACHE_HOME", "/tmp/x"),
                ("PDD_STATE_DIR", "/tmp/s"),
                ("HOME", "/tmp/h"),
            ],
            "/tmp/c1/lint",
        ),
        (
            vec![
                ("XDG_CACHE_HOME", "/tmp/x"),
                ("PDD_STATE_DIR", "/tmp/s"),
                ("HOME", "/tmp/h"),
            ],
            "/tmp/x/pdd/lint",
        ),
        (
            vec![("PDD_STATE_DIR", "/tmp/s"), ("HOME", "/tmp/h")],
            "/tmp/s/cache/lint",
        ),
        (vec![("HOME", "/tmp/h")], "/tmp/h/.cache/pdd/lint"),
    ] {
        assert_eq!(
            resolve_ai_lint_cache_dir(&env(&pairs)),
            Some(PathBuf::from(want))
        );
    }

    // Review scope comes from the merge-base pdd.json, never from working-tree edits.
    // Rust reads `lint.ai.review_scope` (JS read `review.scope`).
    let dir = tempdir().unwrap();
    let repo = dir.path();
    init_repo(
        repo,
        &[
            ("pdd.json", "{\"lint\":{\"ai\":{\"review_scope\":{\"include\":[\"prompts/core/**\"],\"exclude\":[\"prompts/core/skip.prompt.md\"]}}}}\n"),
            ("prompts/core/a.prompt.md", "# Core A\n\nRule A.\n\n## Dependencies\n\nNone.\n"),
        ],
    );
    git(repo, &["checkout", "-q", "-b", "feat/tamper"]);
    write(
        repo,
        "pdd.json",
        "{\"lint\":{\"ai\":{\"review_scope\":{\"include\":[\"prompts/other/**\"]}}}}\n",
    );
    let scope = load_base_trusted_review_scope(repo, Some("main")).expect("merge-base scope");
    assert_eq!(scope.include, vec!["prompts/core/**".to_string()]);
    assert_eq!(
        scope.exclude,
        vec!["prompts/core/skip.prompt.md".to_string()]
    );
    assert!(load_base_trusted_review_scope(repo, Some("nonexistent-branch-ref")).is_none());

    // cross_file == file is dropped; preserved ids never shift.
    write(
        repo,
        "prompts/app.prompt.md",
        "# App\n\nRule A: reject empty names.\nRule B: reject negative counts.\n",
    );
    let same = verify_candidate_findings(
        repo,
        &[
            json!({"checklist": "trace", "severity": "medium", "file": "prompts/app.prompt.md", "line": 3, "quote": "Rule A: reject empty names.", "cross_file": "prompts/app.prompt.md", "cross_file_line": 4, "cross_file_quote": "Rule B: reject negative counts.", "message": "Same file.", "suggestion": "Fix."}),
        ],
        None,
        false,
    );
    assert_eq!(same.quote_verified, 0);
    assert_eq!(same.dropped[0].reason, "same_cross_file");
    let kept = verify_candidate_findings(
        repo,
        &[
            json!({"id": "C1", "checklist": "contract", "severity": "high", "file": "prompts/app.prompt.md", "line": 3, "quote": "NO LONGER ON DISK", "message": "Stale.", "suggestion": "Fix."}),
            json!({"id": "C2", "checklist": "contract", "severity": "high", "file": "prompts/app.prompt.md", "line": 4, "quote": "Rule B: reject negative counts.", "message": "Real.", "suggestion": "Fix."}),
        ],
        None,
        true,
    );
    assert_eq!(kept.verified.len(), 1);
    assert_eq!(kept.verified[0].id, "C2");
}

#[test]
fn local_lint_combines_validated_checks_and_exemptions_by_story_criterion() {
    use pdd_lint::runner::{run_local_lint, LocalLintRequest};

    let root = tempdir().unwrap();
    init_repo(root.path(), &[
        ("user_stories/checkout.md", "# Checkout\n\nAs a shopper, I want an order receipt.\n\n## Acceptance criteria\n\n1. Prints the receipt.\n2. Returns the total.\n3. Sends the receipt.\n"),
        ("prompts/checkout.prompt.md", "# Checkout\n\nProduce an order receipt.\n"),
    ]);
    let first = json!({
        "entry_path": "prompts/checkout.prompt.md",
        "criteria_scope": ["AC1"],
        "steps": [{"id": "receipt", "op": "run", "input": {},
                   "checks": {"1": [["result", "/receipt", "=", "Order accepted"]]}}]
    });
    let mut second = json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": "user_stories/checkout.md",
        "criteria": [{"id": "total", "text": "Returns the total."}, {"id": "send", "text": "Sends the receipt."}],
        "criteria_scope": ["total"],
        "check_exemptions": [{"criterion_id": "send", "reason": "Verified against the receipt service."}],
        "initial_world": {},
        "steps": [{"step_id": "total", "entry_path": "prompts/checkout.prompt.md", "operation": "run", "input": {},
                   "checks": [{"criterion_id": "total", "target": "result", "path": "/total", "op": "equals", "value": 12}]}]
    });
    write(root.path(), "tests/checkout.part1.json", &first.to_string());
    let request = LocalLintRequest::new(root.path(), &[]);
    write(
        root.path(),
        "tests/checkout.part2.json",
        &second.to_string(),
    );
    assert_eq!(run_local_lint(&request), 0);

    for exemption in [
        json!([{"criterion_id": "send", "reason": " "}]),
        json!([{"criterion_id": "unknown", "reason": "Verified manually."}]),
        json!([]),
    ] {
        second["check_exemptions"] = exemption;
        write(
            root.path(),
            "tests/checkout.part2.json",
            &second.to_string(),
        );
        assert_eq!(run_local_lint(&request), 1, "{second}");
    }
}

#[test]
fn misplaced_test_prompt_reports_the_declaration_location() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_repo(
        root,
        &[
            ("prompts/billing.prompt.md", "# Billing\n"),
            (
                "tests/test_billing.py",
                "# See prompts/billing.prompt.md for details.\n\n# Prompt: prompts/billing.prompt.md\n",
            ),
            (
                "tests/test_receipts.py",
                "# Receipts\r\n# Generated from prompts/billing.prompt.md\r\n",
            ),
            ("tests/test_totals.py", "# Totals\n"),
            (
                "pdd-bindings.json",
                r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"tests/test_totals.py","prompt":"prompts/billing.prompt.md"},{"module":"tests/test_billing.py","prompt":"prompts/billing.prompt.md"}]}"#,
            ),
        ],
    );
    let result = project(root, None, false);
    assert!(result.ok(), "{:?}", result.errors());
    let findings: Vec<_> = result
        .findings()
        .iter()
        .filter(|f| f.code() == "misplaced-test-prompt")
        .map(|f| (f.path(), f.line(), f.severity(), f.message()))
        .collect();
    assert_eq!(findings.len(), 3, "{findings:?}");
    for (path, line, test) in [
        ("tests/test_billing.py", 3, "tests/test_billing.py"),
        ("tests/test_receipts.py", 2, "tests/test_receipts.py"),
        ("pdd-bindings.json", 1, "tests/test_totals.py"),
    ] {
        let &(_, _, severity, message) = findings
            .iter()
            .find(|&&(p, l, _, _)| (p, l) == (path, line))
            .unwrap_or_else(|| panic!("missing {path}:{line} in {findings:?}"));
        assert_eq!(severity, "warn");
        assert!(message.contains(test), "{message}");
        assert!(message.contains("prompts/billing.prompt.md"), "{message}");
    }

    for (scope, expected, line) in [
        ("prompts/billing.prompt.md", "tests/test_billing.py", 3),
        ("tests/test_billing.py", "tests/test_billing.py", 3),
        ("tests/test_totals.py", "pdd-bindings.json", 1),
        ("pdd-bindings.json", "pdd-bindings.json", 1),
    ] {
        let receipt = lint_json(root, &[scope.to_string()], 0);
        assert!(
            receipt["findings"].as_array().unwrap().iter().any(|f| {
                f["code"] == "misplaced-test-prompt" && f["path"] == expected && f["line"] == line
            }),
            "{scope}: {receipt}"
        );
    }
}

fn lint_json(root: &Path, paths: &[String], expected_exit: i32) -> Value {
    let mut request = pdd_lint::runner::LocalLintRequest::new(root, paths);
    request.json = true;
    let mut out = String::new();
    let mut err = String::new();
    let exit = pdd_lint::runner::run_local_lint_buffered(&request, &mut out, &mut err);
    assert_eq!(exit, expected_exit, "{out} {err}");
    let receipt: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(receipt["exit_code"], expected_exit);
    receipt
}

#[test]
fn lint_ignore_paths_and_deny_policy_grid() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    const CURRENT: &str = "tests/test_billing.py";
    const LEGACY: &str = "legacy/tests/test_old.py";
    const BOUND: &str = "v1/tests/test_totals.py";
    let header = "# Billing\n\n# Prompt: prompts/billing.prompt.md\n";
    init_repo(
        root,
        &[
            ("prompts/billing.prompt.md", "# Billing\n"),
            (CURRENT, header),
            (LEGACY, header),
            (BOUND, "# Totals\n"),
            (
                "pdd-bindings.json",
                r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"v1/tests/test_totals.py","prompt":"prompts/billing.prompt.md"}]}"#,
            ),
        ],
    );
    for ignore in [false, true] {
        for deny in [false, true] {
            let mut lint = json!({"future_option": true});
            if ignore {
                lint["ignore_paths"] = json!(["legacy/**/test_ol?.py", "v1/tests/*.py"]);
            }
            if deny {
                lint["deny"] = json!(["misplaced-test-prompt"]);
            }
            write(root, "pdd.json", &json!({"lint": lint}).to_string());

            let receipt = lint_json(root, &[], i32::from(deny));
            let findings = receipt["findings"].as_array().unwrap();
            let mut paths: Vec<_> = findings
                .iter()
                .map(|f| {
                    assert_eq!(f["code"], "misplaced-test-prompt", "{lint}: {f}");
                    assert_eq!(f["severity"], if deny { "error" } else { "warn" });
                    f["path"].as_str().unwrap()
                })
                .collect();
            paths.sort_unstable();
            let expected = if ignore {
                vec![CURRENT]
            } else {
                vec![LEGACY, "pdd-bindings.json", CURRENT]
            };
            assert_eq!(paths, expected, "{lint}");
            assert_eq!(
                receipt["problems"].as_array().unwrap().len(),
                if deny { expected.len() } else { 0 }
            );
            assert_eq!(
                receipt["warnings"].as_array().unwrap().len(),
                if deny { 0 } else { expected.len() }
            );
        }
    }

    for rule in [
        json!({"rules": {"misplaced-test-prompt": "off"}}),
        json!({"disable": ["misplaced-test-prompt"]}),
    ] {
        let mut lint = rule;
        lint["deny"] = json!(["misplaced-test-prompt"]);
        write(root, "pdd.json", &json!({"lint": lint}).to_string());
        assert_eq!(lint_json(root, &[], 0)["findings"], json!([]));
    }

    write(
        root,
        "pdd.json",
        &json!({"lint": {
            "ignore_paths": ["legacy/**", "v1/tests/**"],
            "deny": ["misplaced-test-prompt"]
        }})
        .to_string(),
    );
    assert_eq!(
        lint_json(root, &[LEGACY.to_string(), BOUND.to_string()], 0)["findings"],
        json!([])
    );
}

#[test]
fn ignored_prompt_remains_available_for_resolution_and_prose_uses_prompt_path() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_repo(
        root,
        &[
            (
                "prompts/billing.prompt.md",
                "# Billing\n\nOwns `tests/test_receipts.py`.\n",
            ),
            ("prompts/totals.test.prompt.md", "# Totals\n"),
            ("tests/test_receipts.py", "# Receipts\n"),
            (
                "tests/test_totals.py",
                "# Prompt: prompts/totals.test.prompt.md\n",
            ),
            (
                "tests/test_billing.py",
                "# Prompt: prompts/billing.prompt.md\n",
            ),
        ],
    );
    let baseline = lint_json(root, &[], 0);
    let findings = baseline["findings"].as_array().unwrap();
    for (path, mentioned) in [
        ("prompts/billing.prompt.md", "tests/test_receipts.py"),
        (
            "prompts/totals.test.prompt.md",
            "prompts/totals.test.prompt.md",
        ),
    ] {
        assert!(
            findings.iter().any(|f| f["path"] == path
                && f["line"] == 1
                && f["code"] == "misplaced-test-prompt"
                && f["message"].as_str().unwrap().contains(mentioned)),
            "{baseline}"
        );
    }

    write(
        root,
        "pdd.json",
        r#"{"lint":{"ignore_paths":["prompts/**"]}}"#,
    );
    let receipt = lint_json(root, &[], 0);
    let findings = receipt["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 2, "{receipt}");
    for path in ["tests/test_billing.py", "tests/test_totals.py"] {
        assert!(
            findings.iter().any(|f| f["path"] == path
                && f["line"] == 1
                && f["code"] == "misplaced-test-prompt"),
            "{receipt}"
        );
    }
    let scoped = lint_json(root, &["tests/test_totals.py".to_string()], 0);
    assert_eq!(scoped["findings"][0]["path"], "tests/test_totals.py");
    assert_eq!(scoped["findings"][0]["code"], "misplaced-test-prompt");
}

#[test]
fn lint_path_policy_rejects_malformed_arrays_and_keeps_config_diagnostics() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_repo(root, &[("pdd.json", "{}")]);
    for (key, value) in [
        ("ignore_paths", json!("**")),
        ("ignore_paths", json!(["**", null])),
        ("ignore_paths", json!(["../tests/**"])),
        ("deny", json!(null)),
        ("deny", json!(["misplaced-test-prompt", 1])),
        ("deny", json!(["invalid rule id"])),
    ] {
        let mut lint = json!({"ignore_paths": ["pdd.json"], "future_option": true});
        lint[key] = value;
        write(root, "pdd.json", &json!({"lint": lint}).to_string());
        let receipt = lint_json(root, &[], 1);
        let findings = receipt["findings"].as_array().unwrap();
        assert_eq!(findings.len(), 1, "{receipt}");
        assert_eq!(findings[0]["path"], "pdd.json");
        assert_eq!(findings[0]["code"], "lint-config-invalid");
        assert!(findings[0]["message"].as_str().unwrap().contains(key));
    }
    write(root, "pdd.json", r#"{"lint":{"ignore_paths":["**"]"#);
    let receipt = lint_json(root, &[], 1);
    assert!(
        receipt["findings"].as_array().unwrap().iter().any(|f| {
            f["path"] == "pdd.json" && f["code"] == "invalid-json" && f["severity"] == "error"
        }),
        "{receipt}"
    );
}

#[test]
fn proof_lint_retains_base_ignores_and_denials_and_accepts_stronger_denials() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let header = "# Prompt: prompts/billing.prompt.md\n";
    init_repo(
        root,
        &[
            (
                "pdd.json",
                r#"{"lint":{"ignore_paths":["legacy/**"],"deny":["misplaced-test-prompt"]}}"#,
            ),
            ("prompts/billing.prompt.md", "# Billing\n"),
            ("prompts/empty.prompt.md", "Empty\n"),
            ("legacy/tests/test_old.py", header),
            ("tests/test_billing.py", header),
        ],
    );
    git(root, &["checkout", "-q", "-b", "topic"]);
    write(
        root,
        "pdd.json",
        r#"{"lint":{"ignore_paths":["tests/**"],"deny":["prompt-missing-title"]}}"#,
    );

    let trusted = project(root, Some("main"), true);
    assert_eq!(
        trusted.untrusted_config_overrides(),
        ["lint.ignore_paths:tests/**"]
    );
    assert!(trusted
        .findings()
        .iter()
        .any(|f| f.code() == "lint-config-untrusted"));
    let ownership: Vec<_> = trusted
        .findings()
        .iter()
        .filter(|f| f.code() == "misplaced-test-prompt")
        .map(|f| (f.path(), f.severity()))
        .collect();
    assert_eq!(ownership, [("tests/test_billing.py", "error")]);
    assert!(trusted.findings().iter().any(|f| {
        f.path() == "prompts/empty.prompt.md"
            && f.code() == "prompt-missing-title"
            && f.severity() == "error"
    }));
}

#[test]
fn bindings_json_syntax_is_an_error_finding_but_a_wrong_schema_is_not() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    init_repo(
        root,
        &[
            ("pdd-bindings.json", "{not-json"),
            ("src/a.mjs", "export {};\n"),
        ],
    );
    let broken = project(root, None, false);
    let rows: Vec<(&str, &str)> = broken
        .findings()
        .iter()
        .filter(|f| f.path() == "pdd-bindings.json")
        .map(|f| (f.code(), f.severity()))
        .collect();
    assert!(rows.contains(&("invalid-json", "error")), "{rows:?}");

    // A valid JSON document with an unsupported schema is tolerated by lint.
    write(
        root,
        "pdd-bindings.json",
        r#"{"schema_version":"pdd.bindings.v2","modules":[]}"#,
    );
    let unsupported = project(root, None, false);
    assert!(
        !unsupported
            .findings()
            .iter()
            .any(|f| f.path() == "pdd-bindings.json" && f.code() == "invalid-json"),
        "{:?}",
        unsupported.findings()
    );
}

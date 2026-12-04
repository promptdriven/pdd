//! Formal verification & vector replay tests for SVG layout controls,
//! screen design checks, and headless Chrome CDP screen comparison.
//! Ports `test/svg-layout-controls.vectors.test.mjs`, `test/svg-layout-controls.formal.test.mjs`,
//! `test/screen-design-check.vectors.test.mjs`, `test/screen-design-check.formal.test.mjs`,
//! and `test/screen-compare.test.mjs`.

use pdd_lint::ui::screen_compare::{
    compare_parts, evaluate_screen_comparison, format_screen_comparison, run_screen_compare,
    validate_screen_url, validate_svg_drawing, ScreenPart, ScreenViewport,
};
use pdd_lint::ui::screen_design::{
    evaluate_screen_look, lint_screen_design, AppMapDesignInput, BoundingBox, LookBox,
    PromptDesignInput, ScreenDef, ScreenLookSnapshot, StylesheetInput,
};
use pdd_lint::ui::{collect_svg_layout_findings, lint_svg_layouts, SvgLayoutRequest};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use tempfile::tempdir;

#[test]
fn svg_layout_reports_hosted_allowlist_refusals_at_the_feature_line() {
    let repo = tempdir().unwrap();
    let files = ["game.prompt.md".to_string(), "game.ui.svg".to_string()];
    fs::write(
        repo.path().join(&files[0]),
        "# Game\n\n## Appearance\n\n![Drawing](game.ui.svg)\n",
    )
    .unwrap();
    let request = SvgLayoutRequest {
        root: repo.path(),
        files: &files,
        prompt_paths: None,
        skip_missing_drawing: false,
    };
    let cases: Vec<serde_json::Value> = serde_json::from_str(include_str!(
        "../../../test/fixtures/svg-appearance-cases.json"
    ))
    .unwrap();
    let mut failures = Vec::new();
    for case in cases {
        let declaration = case["declaration"].as_str().unwrap_or_default();
        let svg = case["svg"].as_str().unwrap_or_default();
        let source =
            format!("{declaration}<svg xmlns=\"http://www.w3.org/2000/svg\">\n  {svg}\n</svg>\n");
        fs::write(repo.path().join(&files[1]), source).unwrap();
        let findings = collect_svg_layout_findings(&request, None, None);
        let actual: Vec<_> = findings
            .into_iter()
            .map(|finding| finding.into_parts())
            .collect();
        if let Some(feature) = case["feature"].as_str() {
            let line = case["line"].as_u64().unwrap() as usize;
            if !matches!(actual.as_slice(), [(path, row, _, code, _, severity, detail, _)]
                if path == &files[1] && *row == line && code == "svg-unsafe-content"
                    && severity == "error" && detail.contains(feature))
            {
                failures.push(format!("{feature} on line {line}: {actual:?}"));
            }
        } else {
            assert!(actual.is_empty(), "valid SVG: {actual:?}");
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn svg_layout_0157_validates_xml_and_viewbox_without_legacy_control_regex() {
    let tmp = tempdir().unwrap();
    let prompt_file = "prompts/screen.prompt.md";
    let valid_svg = "views/screen.ui.svg";
    let missing_vb_svg = "views/no_viewbox.ui.svg";
    let malformed_svg = "views/broken.ui.svg";
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("views")).unwrap();

    fs::write(
        tmp.path().join(prompt_file),
        "# Screen\n\n## Appearance\n\n![Screen](../views/screen.ui.svg)\n\nUse buttons with label \"Start\".\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join(valid_svg),
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 480 100\"><rect width=\"100\" height=\"40\"/></svg>",
    )
    .unwrap();
    fs::write(
        tmp.path().join(missing_vb_svg),
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 -10 100\"><rect width=\"100\" height=\"40\"/></svg>",
    )
    .unwrap();
    fs::write(
        tmp.path().join(malformed_svg),
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\"><g></svg>",
    )
    .unwrap();

    let ok_files = vec![prompt_file.to_string(), valid_svg.to_string()];
    let ok_warnings = lint_svg_layouts(
        &SvgLayoutRequest {
            root: tmp.path(),
            files: &ok_files,
            prompt_paths: None,
            skip_missing_drawing: false,
        },
        None,
        None,
    );
    assert!(
        ok_warnings.is_empty(),
        "expected 0 warnings for valid SVG, got: {ok_warnings:?}"
    );

    let bad_prompt = "prompts/broken_screens.prompt.md";
    fs::write(
        tmp.path().join(bad_prompt),
        "# Broken\n\n## Appearance\n\n<img src=\"../views/no_viewbox.ui.svg\">\n`../views/broken.ui.svg`\n",
    )
    .unwrap();
    let bad_files = vec![
        bad_prompt.to_string(),
        missing_vb_svg.to_string(),
        malformed_svg.to_string(),
    ];
    let bad_warnings = lint_svg_layouts(
        &SvgLayoutRequest {
            root: tmp.path(),
            files: &bad_files,
            prompt_paths: None,
            skip_missing_drawing: false,
        },
        None,
        None,
    );
    assert!(
        bad_warnings
            .iter()
            .any(|w| w.contains("views/no_viewbox.ui.svg") && w.contains("viewBox")),
        "missing viewBox warning expected, got: {bad_warnings:?}"
    );
    assert!(
        bad_warnings
            .iter()
            .any(|w| w.contains("views/broken.ui.svg")),
        "malformed XML warning expected, got: {bad_warnings:?}"
    );

    fs::write(
        tmp.path().join(bad_prompt),
        "# Notes\n\nProgress is 10%.\n\n<!-- ordinary -- comment -->\n",
    )
    .unwrap();
    assert!(lint_svg_layouts(
        &SvgLayoutRequest {
            root: tmp.path(),
            files: &bad_files,
            prompt_paths: None,
            skip_missing_drawing: false,
        },
        None,
        None,
    )
    .is_empty());
}

#[test]
fn formal_screen_design_check_rules_1_2_3_and_active_states() {
    // Rule 1: 64 configurations
    let mut checked = 0usize;
    for source in ["mockup", "operation"] {
        for format in ["svg", "html"] {
            for top_sheets in [vec![], vec!["styles/app.css".to_string()]] {
                for screen_sheets in [vec![], vec!["styles/screen.css".to_string()]] {
                    for drawings in [
                        vec![],
                        vec!["prompts/views/ledger__stacked.ui.svg".to_string()],
                    ] {
                        for has_class in [false, true] {
                            let warnings = lint_screen_design(
                                &[AppMapDesignInput {
                                    path: "app-map.json".to_string(),
                                    stylesheets: top_sheets.clone(),
                                    screens: vec![ScreenDef {
                                        id: "screen-one".to_string(),
                                        prompt_path: "prompts/screen.prompt.md".to_string(),
                                        source: source.to_string(),
                                        format: format.to_string(),
                                        stylesheets: screen_sheets.clone(),
                                    }],
                                }],
                                &[
                                    StylesheetInput {
                                        path: "styles/app.css".to_string(),
                                        content: Some(".card { background: #1e293b; }".to_string()),
                                        error: None,
                                    },
                                    StylesheetInput {
                                        path: "styles/screen.css".to_string(),
                                        content: Some(".btn { background: #0284c7; }".to_string()),
                                        error: None,
                                    },
                                ],
                                &[PromptDesignInput {
                                    path: "prompts/screen.prompt.md".to_string(),
                                    prose: if has_class {
                                        "Render `.card` and `.btn`.".to_string()
                                    } else {
                                        "Render screen-one.".to_string()
                                    },
                                    drawings: drawings.clone(),
                                }],
                            );
                            let missing = warnings
                                .iter()
                                .any(|w| w.contains("with no stylesheet in \"stylesheets\""));
                            if source == "mockup" || drawings.is_empty() {
                                assert!(!missing);
                                assert!(warnings.is_empty());
                            } else if source == "operation"
                                && format == "html"
                                && top_sheets.is_empty()
                                && screen_sheets.is_empty()
                            {
                                assert!(missing);
                            } else {
                                assert!(!missing);
                            }
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 64);

    // Rule 2: Without --look, evaluate_screen_comparison never emits look rows (64 configs)
    let viewport = ScreenViewport {
        width: 400.0,
        height: 400.0,
    };
    let reference = vec![
        ScreenPart {
            kind: "id".to_string(),
            value: "card-a".to_string(),
            node: 1,
            ancestors: vec![],
            tokens: None,
            region: None,
            rect: BoundingBox {
                x: 20.0,
                y: 20.0,
                width: 360.0,
                height: 80.0,
            },
            visible: true,
        },
        ScreenPart {
            kind: "id".to_string(),
            value: "card-b".to_string(),
            node: 2,
            ancestors: vec![],
            tokens: None,
            region: None,
            rect: BoundingBox {
                x: 20.0,
                y: 120.0,
                width: 360.0,
                height: 80.0,
            },
            visible: true,
        },
        ScreenPart {
            kind: "text".to_string(),
            value: "READY".to_string(),
            node: 3,
            ancestors: vec![1],
            tokens: None,
            region: Some("card-a".to_string()),
            rect: BoundingBox {
                x: 40.0,
                y: 45.0,
                width: 60.0,
                height: 20.0,
            },
            visible: true,
        },
    ];
    let mut rule2_checked = 0usize;
    for collapsed in [false, true] {
        for zero_gap in [false, true] {
            for label_visible in [true, false] {
                let card_a = if collapsed {
                    BoundingBox {
                        x: 195.0,
                        y: 53.0,
                        width: 10.0,
                        height: 14.0,
                    }
                } else {
                    BoundingBox {
                        x: 20.0,
                        y: 20.0,
                        width: 360.0,
                        height: 80.0,
                    }
                };
                let card_b = if zero_gap {
                    BoundingBox {
                        x: 20.0,
                        y: 100.0,
                        width: 360.0,
                        height: 60.0,
                    }
                } else {
                    BoundingBox {
                        x: 20.0,
                        y: 120.0,
                        width: 360.0,
                        height: 80.0,
                    }
                };
                let actual = vec![
                    ScreenPart {
                        kind: "id".to_string(),
                        value: "card-a".to_string(),
                        node: 10,
                        ancestors: vec![],
                        tokens: None,
                        region: None,
                        rect: card_a,
                        visible: true,
                    },
                    ScreenPart {
                        kind: "id".to_string(),
                        value: "card-b".to_string(),
                        node: 11,
                        ancestors: vec![],
                        tokens: None,
                        region: None,
                        rect: card_b,
                        visible: true,
                    },
                    ScreenPart {
                        kind: "text".to_string(),
                        value: "READY".to_string(),
                        node: 12,
                        ancestors: vec![10],
                        tokens: None,
                        region: None,
                        rect: BoundingBox {
                            x: 40.0,
                            y: 45.0,
                            width: 60.0,
                            height: 20.0,
                        },
                        visible: label_visible,
                    },
                ];
                let report = evaluate_screen_comparison(
                    "board.ui.svg",
                    "https://example.test/screen",
                    viewport,
                    &reference,
                    &actual,
                    None,
                );
                assert!(!report
                    .rows
                    .iter()
                    .any(|r| r.kind == "look" || r.status == "look"));
                assert_eq!(report.passed, label_visible);
                rule2_checked += 1;
            }
        }
    }
    assert_eq!(rule2_checked, 8);

    // Rule 3: Collapsed boxes against 320x320 always fail --look (50 configs + 22 thin strips = 72)
    let ref_look = ScreenLookSnapshot {
        canvas_color: Some([15.0, 23.0, 42.0]),
        boxes: vec![LookBox {
            id: "board".to_string(),
            rect: BoundingBox {
                x: 40.0,
                y: 40.0,
                width: 320.0,
                height: 320.0,
            },
            visible: true,
            painted: true,
            fill: Some([30.0, 41.0, 59.0]),
            stroke: Some([56.0, 189.0, 248.0]),
            active_state: false,
            state: None,
            classes: vec![],
            attributes: HashMap::new(),
        }],
    };
    let mut rule3_checked = 0usize;
    for width in [320.0, 147.0, 64.0, 14.0, 1.0] {
        for height in [320.0, 147.0, 64.0, 14.0, 1.0] {
            for painted in [true, false] {
                let x = 200.0 - width / 2.0;
                let y = 200.0 - height / 2.0;
                let act_look = ScreenLookSnapshot {
                    canvas_color: Some([15.0, 23.0, 42.0]),
                    boxes: vec![LookBox {
                        id: "board".to_string(),
                        rect: BoundingBox {
                            x,
                            y,
                            width,
                            height,
                        },
                        visible: true,
                        painted,
                        fill: if painted {
                            Some([30.0, 41.0, 59.0])
                        } else {
                            None
                        },
                        stroke: if painted {
                            Some([56.0, 189.0, 248.0])
                        } else {
                            None
                        },
                        active_state: false,
                        state: None,
                        classes: vec![],
                        attributes: HashMap::new(),
                    }],
                };
                let report = evaluate_screen_look(&ref_look, &act_look);
                let collapsed = width < 148.0 || height < 148.0;
                if collapsed || !painted {
                    assert!(!report.passed);
                } else {
                    assert!(report.passed);
                }
                rule3_checked += 1;
            }
        }
    }
    assert_eq!(rule3_checked, 50);

    // Active/selected CSS states skip fill mismatch while inactive/unpainted still fail.
    let nav_ref = ScreenLookSnapshot {
        canvas_color: Some([15.0, 23.0, 42.0]),
        boxes: vec![LookBox {
            id: "nav-tab".to_string(),
            rect: BoundingBox {
                x: 20.0,
                y: 20.0,
                width: 120.0,
                height: 40.0,
            },
            visible: true,
            painted: true,
            fill: Some([30.0, 41.0, 59.0]),
            stroke: Some([51.0, 65.0, 85.0]),
            active_state: false,
            state: None,
            classes: vec![],
            attributes: HashMap::new(),
        }],
    };
    let mut act_box = LookBox {
        id: "nav-tab".to_string(),
        rect: BoundingBox {
            x: 20.0,
            y: 20.0,
            width: 120.0,
            height: 40.0,
        },
        visible: true,
        painted: true,
        fill: Some([37.0, 99.0, 235.0]),
        stroke: Some([51.0, 65.0, 85.0]),
        active_state: false,
        state: None,
        classes: vec![],
        attributes: HashMap::new(),
    };
    assert!(
        !evaluate_screen_look(
            &nav_ref,
            &ScreenLookSnapshot {
                canvas_color: Some([15.0, 23.0, 42.0]),
                boxes: vec![act_box.clone()]
            }
        )
        .passed
    );

    act_box
        .attributes
        .insert("aria-current".to_string(), "page".to_string());
    assert!(
        evaluate_screen_look(
            &nav_ref,
            &ScreenLookSnapshot {
                canvas_color: Some([15.0, 23.0, 42.0]),
                boxes: vec![act_box.clone()]
            }
        )
        .passed
    );

    // Unpainted active box MUST still fail!
    act_box.painted = false;
    act_box.fill = None;
    assert!(
        !evaluate_screen_look(
            &nav_ref,
            &ScreenLookSnapshot {
                canvas_color: Some([15.0, 23.0, 42.0]),
                boxes: vec![act_box]
            }
        )
        .passed
    );
}

#[test]
fn screen_compare_validation_parts_order_and_live_cdp_pipe() {
    // URL & SVG safety checks
    assert!(validate_screen_url("https://example.test/app").is_ok());
    assert!(validate_screen_url("file:///etc/passwd").is_err());
    assert!(validate_screen_url("https://user:pass@example.test/").is_err());

    let safe_svg = r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 200"><rect id="a" x="10" y="10" width="100" height="40"/><text x="20" y="35">Hello</text></svg>"#;
    let vp = validate_svg_drawing(safe_svg).expect("valid svg");
    assert_eq!(vp.width, 400.0);
    assert_eq!(vp.height, 200.0);

    for bad_svg in [
        "",
        "<!DOCTYPE svg><svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"/>",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"><script>alert(1)</script></svg>",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"><rect onclick=\"x()\"/></svg>",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\"><style>@import url(https://evil.test/a.css);</style></svg>",
    ] {
        assert!(validate_svg_drawing(bad_svg).is_err(), "expected err for {bad_svg}");
    }

    // Order inversion detection
    let ref_parts = vec![
        ScreenPart {
            kind: "id".to_string(),
            value: "left".to_string(),
            node: 1,
            ancestors: vec![],
            tokens: None,
            region: None,
            rect: BoundingBox {
                x: 10.0,
                y: 10.0,
                width: 100.0,
                height: 40.0,
            },
            visible: true,
        },
        ScreenPart {
            kind: "id".to_string(),
            value: "right".to_string(),
            node: 2,
            ancestors: vec![],
            tokens: None,
            region: None,
            rect: BoundingBox {
                x: 200.0,
                y: 10.0,
                width: 100.0,
                height: 40.0,
            },
            visible: true,
        },
    ];
    let swapped = vec![
        ScreenPart {
            rect: BoundingBox {
                x: 200.0,
                y: 10.0,
                width: 100.0,
                height: 40.0,
            },
            ..ref_parts[0].clone()
        },
        ScreenPart {
            rect: BoundingBox {
                x: 10.0,
                y: 10.0,
                width: 100.0,
                height: 40.0,
            },
            ..ref_parts[1].clone()
        },
    ];
    let rows = compare_parts(&ref_parts, &swapped, vp);
    assert!(rows
        .iter()
        .all(|r| r.status == "region" || r.status == "order"));

    // End-to-end real POSIX fd 3/4 CDP pipe protocol test with a fake Chromium script
    let tmp = tempdir().unwrap();
    let svg_path = tmp.path().join("demo.ui.svg");
    fs::write(&svg_path, safe_svg).unwrap();
    let fake_chrome = tmp.path().join("fake-chrome");
    fs::write(
        &fake_chrome,
        r#"#!/usr/bin/env python3
import os, sys, json
r = os.fdopen(3, 'rb', buffering=0)
w = os.fdopen(4, 'wb', buffering=0)
buf = b''
parts = [
  {"kind": "id", "value": "a", "node": 1, "ancestors": [], "box": {"x": 10, "y": 10, "width": 100, "height": 40}, "visible": True},
  {"kind": "text", "value": "Hello", "node": 2, "ancestors": [1], "box": {"x": 20, "y": 20, "width": 40, "height": 16}, "visible": True},
]
while True:
    chunk = r.read(4096)
    if not chunk:
        break
    buf += chunk
    while b'\x00' in buf:
        raw, buf = buf.split(b'\x00', 1)
        msg = json.loads(raw.decode('utf-8'))
        mid = msg['id']
        method = msg['method']
        if method == 'Target.createTarget':
            res = {'targetId': 't1'}
        elif method == 'Target.attachToTarget':
            res = {'sessionId': 's1'}
        elif method == 'Page.getFrameTree':
            res = {'frameTree': {'frame': {'id': 'frame-main'}}}
        elif method == 'Page.navigate':
            w.write((json.dumps({'method': 'Network.responseReceived', 'params': {'type': 'Document', 'frameId': 'frame-main', 'response': {'status': 200}}}) + '\x00').encode())
            w.write((json.dumps({'method': 'Page.loadEventFired', 'params': {}}) + '\x00').encode())
            res = {'frameId': 'frame-main'}
        elif method == 'Runtime.evaluate':
            expr = msg.get('params', {}).get('expression', '')
            if 'prepareReference' in expr:
                res = {'result': {'value': {'viewport': {'width': 400, 'height': 200}}}}
            elif expr == 'document.fonts.ready':
                res = {'result': {'value': None}}
            else:
                res = {'result': {'value': {'parts': parts, 'look': {'canvasColor': None, 'boxes': []}}}}
        elif method == 'Browser.close':
            w.write((json.dumps({'id': mid, 'result': {}}) + '\x00').encode())
            sys.exit(0)
        else:
            res = {}
        w.write((json.dumps({'id': mid, 'result': res}) + '\x00').encode())
"#,
    )
    .unwrap();
    let mut perms = fs::metadata(&fake_chrome).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&fake_chrome, perms).unwrap();

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_CHROME_PATH".to_string(),
        fake_chrome.to_string_lossy().into_owned(),
    );
    let report = run_screen_compare(
        "http://127.0.0.1:8080/",
        "demo.ui.svg",
        false,
        tmp.path(),
        &env,
    )
    .expect("CDP pipe run succeeded");
    assert!(report.passed);
    assert_eq!(report.exit_code, 0);
    assert_eq!(report.rows.len(), 2);
    let md = format_screen_comparison(&report);
    assert!(md.contains("Screen vs drawing: PASS (2 of 2 parts pass)."));
}

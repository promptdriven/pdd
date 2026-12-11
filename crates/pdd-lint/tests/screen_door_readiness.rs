//! Unit and mock-CDP pipe tests for the `0.1.54` Screen Door Readiness Protocol
//! (`crates/pdd-lint/src/ui/screen_compare.rs`).

use pdd_lint::ui::screen_compare::{
    decode_snapshot_parts, evaluate_screen_comparison, format_screen_comparison, not_ready_message,
    parse_not_ready_payload, run_screen_compare, validate_svg_drawing, BoundingBox, LookBox,
    ScreenCompareReport, ScreenLookSnapshot, ScreenPart, ScreenViewport,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use tempfile::tempdir;

const SAMPLE_SVG: &str = r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><g id="score"><rect x="20" y="20" width="120" height="80" fill="silver"/><text x="30" y="50">SCORE</text><text x="30" y="75">0</text></g><g id="ready"><rect x="20" y="280" width="350" height="45" fill="silver"/><text x="30" y="307">READY</text></g></svg>"#;

fn json_top_level_keys(serialized: &str) -> Vec<String> {
    // Parse raw JSON object keys in exact serialization order using a tiny scanner
    // (serde_json::Map defaults to BTreeMap which sorts alphabetically).
    let mut keys = Vec::new();
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escape = false;
    let mut cur_str = String::new();
    let mut awaiting_colon = false;
    let mut last_top_str: Option<String> = None;

    for ch in serialized.chars() {
        if in_str {
            if escape {
                cur_str.push(ch);
                escape = false;
            } else if ch == '\\' {
                escape = true;
            } else if ch == '"' {
                in_str = false;
                if depth == 1 {
                    last_top_str = Some(cur_str.clone());
                    awaiting_colon = true;
                }
                cur_str.clear();
            } else {
                cur_str.push(ch);
            }
            continue;
        }
        if awaiting_colon {
            if ch.is_whitespace() {
                continue;
            }
            if ch == ':' {
                if let Some(k) = last_top_str.take() {
                    keys.push(k);
                }
            }
            awaiting_colon = false;
        }
        match ch {
            '"' => {
                in_str = true;
                cur_str.clear();
            }
            '{' | '[' => depth += 1,
            '}' | ']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    keys
}

fn write_mock_chrome(dir: &Path, name: &str, body: &str) -> BTreeMap<String, String> {
    let script = dir.join(name);
    fs::write(&script, body).expect("write mock chrome");
    let mut perms = fs::metadata(&script).expect("meta").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script, perms).expect("chmod");
    let mut env = BTreeMap::new();
    env.insert(
        "PDD_CHROME_PATH".to_string(),
        script.to_string_lossy().into_owned(),
    );
    env
}

#[test]
fn report_json_key_order_matches_0154_for_pass_mismatch_look_and_not_ready() {
    let vp = ScreenViewport {
        width: 400.0,
        height: 400.0,
    };
    let part = ScreenPart {
        kind: "id".to_string(),
        value: "score".to_string(),
        node: 1,
        ancestors: vec![],
        tokens: Some(vec![]),
        region: None,
        rect: BoundingBox {
            x: 20.0,
            y: 20.0,
            width: 120.0,
            height: 80.0,
        },
        visible: true,
    };

    // 1. Ordinary pass -> exact key order ['drawing', 'url', 'viewport', 'rows', 'passed', 'exit_code']
    let pass_report = evaluate_screen_comparison(
        "/tmp/screen.ui.svg",
        "http://127.0.0.1:8080/",
        vp,
        std::slice::from_ref(&part),
        std::slice::from_ref(&part),
        None,
    );
    assert!(pass_report.passed);
    assert_eq!(pass_report.exit_code, 0);
    let pass_json = serde_json::to_string(&pass_report).unwrap();
    assert_eq!(
        json_top_level_keys(&pass_json),
        vec!["drawing", "url", "viewport", "rows", "passed", "exit_code"]
    );

    // 2. Ordinary mismatch -> exit_code 1, exact same key order
    let fail_report = evaluate_screen_comparison(
        "/tmp/screen.ui.svg",
        "http://127.0.0.1:8080/",
        vp,
        std::slice::from_ref(&part),
        &[],
        None,
    );
    assert!(!fail_report.passed);
    assert_eq!(fail_report.exit_code, 1);
    let fail_json = serde_json::to_string(&fail_report).unwrap();
    assert_eq!(
        json_top_level_keys(&fail_json),
        vec!["drawing", "url", "viewport", "rows", "passed", "exit_code"]
    );

    // 3. Look report -> includes 'look': true before 'rows'
    let snap = ScreenLookSnapshot {
        canvas_color: Some([255.0, 255.0, 255.0]),
        boxes: vec![LookBox {
            id: "score".to_string(),
            rect: part.rect,
            visible: true,
            painted: true,
            fill: Some([192.0, 192.0, 192.0]),
            stroke: None,
            active_state: false,
            state: None,
            classes: vec![],
            attributes: HashMap::new(),
        }],
    };
    let look_report = evaluate_screen_comparison(
        "/tmp/screen.ui.svg",
        "http://127.0.0.1:8080/",
        vp,
        std::slice::from_ref(&part),
        std::slice::from_ref(&part),
        Some((&snap, &snap)),
    );
    assert!(look_report.look);
    assert_eq!(look_report.exit_code, 0);
    let look_json = serde_json::to_string(&look_report).unwrap();
    assert_eq!(
        json_top_level_keys(&look_json),
        vec![
            "drawing",
            "url",
            "viewport",
            "look",
            "rows",
            "passed",
            "exit_code"
        ]
    );

    // 4. Not-ready report -> exact key order ['drawing', 'url', 'outcome', 'code', 'state', 'reason', 'message', 'exit_code']
    let nr = ScreenCompareReport::not_ready(
        "/tmp/screen.ui.svg",
        "http://127.0.0.1:8080/",
        "not-open",
        "not-open",
        not_ready_message("not-open"),
    );
    assert_eq!(nr.exit_code, 6);
    assert!(!nr.passed);
    assert!(nr.is_not_ready());
    let nr_json = serde_json::to_string(&nr).unwrap();
    assert_eq!(
        json_top_level_keys(&nr_json),
        vec![
            "drawing",
            "url",
            "outcome",
            "code",
            "state",
            "reason",
            "message",
            "exit_code"
        ]
    );
    let nr_val: Value = serde_json::from_str(&nr_json).unwrap();
    assert_eq!(nr_val["outcome"], json!("not-ready"));
    assert_eq!(nr_val["code"], json!("screen-not-ready"));
    assert_eq!(nr_val["state"], json!("not-open"));
    assert_eq!(nr_val["reason"], json!("not-open"));
    assert_eq!(nr_val["exit_code"], json!(6));

    // Text formatting for not-ready must have NO table or 'Screen vs drawing' header
    let nr_text = format_screen_comparison(&nr);
    assert!(nr_text.starts_with("Screen not ready (not-open; not-open):"));
    assert!(nr_text.contains("Deliberately open"));
    assert!(nr_text.contains("AI calls"));
    assert!(!nr_text.contains("| Part"));
    assert!(!nr_text.contains("Screen vs drawing"));
}

#[test]
fn decode_snapshot_parts_handles_mixed_integer_nodes_and_string_tokens() {
    let raw = json!([
        {
            "kind": "id",
            "value": "score",
            "node": 2,
            "ancestors": [1, 0],
            "region": null,
            "visible": true,
            "box": { "x": 20, "y": 20, "width": 120, "height": 80 },
            "tokens": ["text:0", "text:1"]
        },
        {
            "kind": "text",
            "value": "SCORE",
            "node": "text:0",
            "ancestors": [3, 2, 1, 0],
            "region": "score",
            "visible": true,
            "box": { "x": 30, "y": 35, "width": 50, "height": 18 },
            "tokens": ["text:0"]
        },
        {
            "kind": "text",
            "value": "SAVE",
            "node": 4,
            "ancestors": [2, 1, 0],
            "region": "score",
            "visible": true,
            "box": { "x": 30, "y": 60, "width": 40, "height": 18 },
            "tokens": ["control:4"]
        }
    ]);
    let parts = decode_snapshot_parts(&raw);
    assert_eq!(parts.len(), 3);
    assert_eq!(parts[0].node, 2);
    assert!(
        parts[1].node > 4,
        "string text node must not collide with element indices"
    );
    assert_eq!(parts[1].ancestors, vec![3, 2, 1, 0]);
    assert_eq!(parts[1].tokens.as_deref(), Some(&[parts[1].node][..]));
    assert_eq!(parts[0].tokens.as_ref().unwrap()[0], parts[1].node);
    assert_ne!(parts[2].tokens.as_ref().unwrap()[0], parts[1].node);
}

#[test]
fn parse_not_ready_payload_covers_all_protocol_reasons() {
    for (state, reason, needle) in [
        ("not-open", "not-open", "Deliberately open"),
        ("loading", "timeout", "10-second ready wait"),
        (
            "unknown",
            "viewer-update-required",
            "supported readiness protocol",
        ),
        (
            "ready",
            "surface-unavailable",
            "single accessible app surface",
        ),
        ("error", "state-read-failed", "state could not be read"),
        ("error", "render-failed", "could not render"),
        ("error", "action-unknown", "read-only reconciliation"),
    ] {
        let payload = json!({ "notReady": { "state": state, "reason": reason } });
        let report = parse_not_ready_payload(&payload, "/a.ui.svg", "http://127.0.0.1/")
            .expect("notReady report");
        assert_eq!(report.exit_code, 6);
        assert_eq!(report.state.as_deref(), Some(state));
        assert_eq!(report.reason.as_deref(), Some(reason));
        assert!(
            report.message.as_deref().unwrap_or("").contains(needle),
            "reason={reason} msg={:?}",
            report.message
        );
    }
    assert!(
        parse_not_ready_payload(&json!({ "parts": [] }), "/a.ui.svg", "http://127.0.0.1/")
            .is_none()
    );
}

#[test]
fn cdp_pipe_handles_http_errors_connection_errors_not_ready_and_unsupported_effects() {
    let tmp = tempdir().unwrap();
    let drawing = tmp.path().join("screen.ui.svg");
    fs::write(&drawing, SAMPLE_SVG).unwrap();

    let common_prefix = r#"#!/usr/bin/env python3
import os, sys, json
r = os.fdopen(3, 'rb', buffering=0)
w = os.fdopen(4, 'wb', buffering=0)
buf = b''
ref_parts = [
  {"kind": "id", "value": "score", "node": 1, "ancestors": [], "region": None, "box": {"x": 20, "y": 20, "width": 120, "height": 80}, "visible": True, "tokens": ["text:0"]},
  {"kind": "text", "value": "SCORE", "node": 2, "ancestors": [1], "region": "score", "box": {"x": 30, "y": 35, "width": 50, "height": 18}, "visible": True, "tokens": ["text:0"]},
]
"#;

    // 1. HTTP 503 MUST fail with exit 5 and HTTP 503 message (never exit 0!)
    let env_503 = write_mock_chrome(
        tmp.path(),
        "chrome-503",
        &format!(
            r#"{common_prefix}
while True:
    chunk = r.read(4096)
    if not chunk: break
    buf += chunk
    while b'\x00' in buf:
        raw, buf = buf.split(b'\x00', 1)
        msg = json.loads(raw.decode())
        mid, method = msg['id'], msg['method']
        if method == 'Target.createTarget': res = {{'targetId': 't1'}}
        elif method == 'Target.attachToTarget': res = {{'sessionId': 's1'}}
        elif method == 'Page.getFrameTree': res = {{'frameTree': {{'frame': {{'id': 'f1'}}}}}}
        elif method == 'Page.navigate':
            w.write((json.dumps({{'method': 'Network.responseReceived', 'params': {{'type': 'Document', 'frameId': 'f1', 'response': {{'status': 503}}}}}}) + '\x00').encode())
            w.write((json.dumps({{'method': 'Page.loadEventFired', 'params': {{}}}}) + '\x00').encode())
            res = {{'frameId': 'f1'}}
        elif method == 'Runtime.evaluate':
            expr = msg['params']['expression']
            if 'prepareReference' in expr: res = {{'result': {{'value': {{'viewport': {{'width': 400, 'height': 400}}}}}}}}
            elif expr == 'document.fonts.ready': res = {{'result': {{'value': None}}}}
            else: res = {{'result': {{'value': {{'parts': ref_parts}}}}}}
        elif method == 'Browser.close':
            w.write((json.dumps({{'id': mid, 'result': {{}}}}) + '\x00').encode())
            sys.exit(0)
        else: res = {{}}
        w.write((json.dumps({{'id': mid, 'result': res}}) + '\x00').encode())
"#
        ),
    );
    let err_503 = run_screen_compare(
        "http://127.0.0.1:9999/",
        "screen.ui.svg",
        false,
        tmp.path(),
        &env_503,
    )
    .expect_err("HTTP 503 must return Err");
    assert_eq!(err_503.exit_code, 5);
    assert!(err_503.message.contains("HTTP 503"), "{}", err_503.message);

    // 2. Connection refused -> exit 5
    let env_conn = write_mock_chrome(
        tmp.path(),
        "chrome-conn",
        &format!(
            r#"{common_prefix}
while True:
    chunk = r.read(4096)
    if not chunk: break
    buf += chunk
    while b'\x00' in buf:
        raw, buf = buf.split(b'\x00', 1)
        msg = json.loads(raw.decode())
        mid, method = msg['id'], msg['method']
        if method == 'Target.createTarget': res = {{'targetId': 't1'}}
        elif method == 'Target.attachToTarget': res = {{'sessionId': 's1'}}
        elif method == 'Page.getFrameTree': res = {{'frameTree': {{'frame': {{'id': 'f1'}}}}}}
        elif method == 'Page.navigate': res = {{'errorText': 'net::ERR_CONNECTION_REFUSED'}}
        elif method == 'Runtime.evaluate':
            expr = msg['params']['expression']
            if 'prepareReference' in expr: res = {{'result': {{'value': {{'viewport': {{'width': 400, 'height': 400}}}}}}}}
            elif expr == 'document.fonts.ready': res = {{'result': {{'value': None}}}}
            else: res = {{'result': {{'value': {{'parts': ref_parts}}}}}}
        elif method == 'Browser.close':
            w.write((json.dumps({{'id': mid, 'result': {{}}}}) + '\x00').encode())
            sys.exit(0)
        else: res = {{}}
        w.write((json.dumps({{'id': mid, 'result': res}}) + '\x00').encode())
"#
        ),
    );
    let err_conn = run_screen_compare(
        "http://127.0.0.1:1/",
        "screen.ui.svg",
        false,
        tmp.path(),
        &env_conn,
    )
    .expect_err("connection error must return Err");
    assert_eq!(err_conn.exit_code, 5);
    assert!(err_conn.message.contains("ERR_CONNECTION_REFUSED"));

    // 3. Door not-ready (action-unknown) -> Ok(report) with exit_code == 6 and exact JSON shape
    let env_nr = write_mock_chrome(
        tmp.path(),
        "chrome-not-ready",
        &format!(
            r#"{common_prefix}
while True:
    chunk = r.read(4096)
    if not chunk: break
    buf += chunk
    while b'\x00' in buf:
        raw, buf = buf.split(b'\x00', 1)
        msg = json.loads(raw.decode())
        mid, method = msg['id'], msg['method']
        if method == 'Target.createTarget': res = {{'targetId': 't1'}}
        elif method == 'Target.attachToTarget': res = {{'sessionId': 's1'}}
        elif method == 'Page.getFrameTree': res = {{'frameTree': {{'frame': {{'id': 'f1'}}}}}}
        elif method == 'Page.navigate':
            w.write((json.dumps({{'method': 'Network.responseReceived', 'params': {{'type': 'Document', 'frameId': 'f1', 'response': {{'status': 200}}}}}}) + '\x00').encode())
            w.write((json.dumps({{'method': 'Page.loadEventFired', 'params': {{}}}}) + '\x00').encode())
            res = {{'frameId': 'f1'}}
        elif method == 'Runtime.evaluate':
            expr = msg['params']['expression']
            if 'prepareReference' in expr: res = {{'result': {{'value': {{'viewport': {{'width': 400, 'height': 400}}}}}}}}
            elif expr == 'document.fonts.ready': res = {{'result': {{'value': None}}}}
            elif 'capturePage' in expr: res = {{'result': {{'value': {{'notReady': {{'state': 'error', 'reason': 'action-unknown'}}}}}}}}
            else: res = {{'result': {{'value': {{'parts': ref_parts}}}}}}
        elif method == 'Browser.close':
            w.write((json.dumps({{'id': mid, 'result': {{}}}}) + '\x00').encode())
            sys.exit(0)
        else: res = {{}}
        w.write((json.dumps({{'id': mid, 'result': res}}) + '\x00').encode())
"#
        ),
    );
    let nr_report = run_screen_compare(
        "http://127.0.0.1:8080/",
        "screen.ui.svg",
        false,
        tmp.path(),
        &env_nr,
    )
    .expect("notReady returns Ok(report) with exit_code 6");
    assert_eq!(nr_report.exit_code, 6);
    assert_eq!(nr_report.outcome.as_deref(), Some("not-ready"));
    assert_eq!(nr_report.code.as_deref(), Some("screen-not-ready"));
    assert_eq!(nr_report.state.as_deref(), Some("error"));
    assert_eq!(nr_report.reason.as_deref(), Some("action-unknown"));

    // 4. Unsupported CSS effect error -> exit 5 with exact 0.1.54 message
    let env_eff = write_mock_chrome(
        tmp.path(),
        "chrome-effect",
        &format!(
            r#"{common_prefix}
while True:
    chunk = r.read(4096)
    if not chunk: break
    buf += chunk
    while b'\x00' in buf:
        raw, buf = buf.split(b'\x00', 1)
        msg = json.loads(raw.decode())
        mid, method = msg['id'], msg['method']
        if method == 'Target.createTarget': res = {{'targetId': 't1'}}
        elif method == 'Target.attachToTarget': res = {{'sessionId': 's1'}}
        elif method == 'Page.getFrameTree': res = {{'frameTree': {{'frame': {{'id': 'f1'}}}}}}
        elif method == 'Page.navigate':
            w.write((json.dumps({{'method': 'Network.responseReceived', 'params': {{'type': 'Document', 'frameId': 'f1', 'response': {{'status': 200}}}}}}) + '\x00').encode())
            w.write((json.dumps({{'method': 'Page.loadEventFired', 'params': {{}}}}) + '\x00').encode())
            res = {{'frameId': 'f1'}}
        elif method == 'Runtime.evaluate':
            expr = msg['params']['expression']
            if 'prepareReference' in expr: res = {{'result': {{'value': {{'viewport': {{'width': 400, 'height': 400}}}}}}}}
            elif expr == 'document.fonts.ready': res = {{'result': {{'value': None}}}}
            elif 'capturePage' in expr: res = {{'result': {{'value': {{'error': 'Unsupported applied clip-path, clip, mask or filter; visible parts cannot be established.'}}}}}}
            else: res = {{'result': {{'value': {{'parts': ref_parts}}}}}}
        elif method == 'Browser.close':
            w.write((json.dumps({{'id': mid, 'result': {{}}}}) + '\x00').encode())
            sys.exit(0)
        else: res = {{}}
        w.write((json.dumps({{'id': mid, 'result': res}}) + '\x00').encode())
"#
        ),
    );
    let err_eff = run_screen_compare(
        "http://127.0.0.1:8080/",
        "screen.ui.svg",
        false,
        tmp.path(),
        &env_eff,
    )
    .expect_err("unsupported effect must return Err");
    assert_eq!(err_eff.exit_code, 5);
    assert_eq!(
        err_eff.message,
        "Screen comparison: Unsupported applied clip-path, clip, mask or filter; visible parts cannot be established."
    );

    // 5. Missing Chrome executable -> exit 5
    let mut env_no_chrome = BTreeMap::new();
    env_no_chrome.insert("PDD_CHROME_PATH".to_string(), "/no-chrome".to_string());
    let err_no_chrome = run_screen_compare(
        "http://127.0.0.1:8080/",
        "screen.ui.svg",
        false,
        tmp.path(),
        &env_no_chrome,
    )
    .expect_err("missing chrome must exit 5");
    assert_eq!(err_no_chrome.exit_code, 5);

    // 6. Malformed drawing -> exit 2 before launching browser
    fs::write(tmp.path().join("bad.ui.svg"), "<svg>").unwrap();
    let err_bad_svg = run_screen_compare(
        "http://127.0.0.1:8080/",
        "bad.ui.svg",
        false,
        tmp.path(),
        &env_nr,
    )
    .expect_err("bad svg must exit 2");
    assert_eq!(err_bad_svg.exit_code, 2);

    // 7. --look mode deserializes camelCase canvasColor & activeState cleanly
    let env_look = write_mock_chrome(
        tmp.path(),
        "chrome-look",
        &format!(
            r#"{common_prefix}
ref_look = {{'canvasColor': [255, 255, 255], 'boxes': [{{'id': 'score', 'box': {{'x': 20, 'y': 20, 'width': 120, 'height': 80}}, 'fill': [192, 192, 192], 'stroke': None}}]}}
act_look = {{'canvasColor': [255, 255, 255], 'boxes': [{{'id': 'score', 'visible': True, 'painted': True, 'box': {{'x': 20, 'y': 20, 'width': 120, 'height': 80}}, 'fill': [37, 99, 235], 'stroke': None, 'activeState': True}}]}}
while True:
    chunk = r.read(4096)
    if not chunk: break
    buf += chunk
    while b'\x00' in buf:
        raw, buf = buf.split(b'\x00', 1)
        msg = json.loads(raw.decode())
        mid, method = msg['id'], msg['method']
        if method == 'Target.createTarget': res = {{'targetId': 't1'}}
        elif method == 'Target.attachToTarget': res = {{'sessionId': 's1'}}
        elif method == 'Page.getFrameTree': res = {{'frameTree': {{'frame': {{'id': 'f1'}}}}}}
        elif method == 'Page.navigate':
            w.write((json.dumps({{'method': 'Network.responseReceived', 'params': {{'type': 'Document', 'frameId': 'f1', 'response': {{'status': 200}}}}}}) + '\x00').encode())
            w.write((json.dumps({{'method': 'Page.loadEventFired', 'params': {{}}}}) + '\x00').encode())
            res = {{'frameId': 'f1'}}
        elif method == 'Runtime.evaluate':
            expr = msg['params']['expression']
            if 'prepareReference' in expr: res = {{'result': {{'value': {{'viewport': {{'width': 400, 'height': 400}}}}}}}}
            elif expr == 'document.fonts.ready': res = {{'result': {{'value': None}}}}
            elif 'capturePage' in expr: res = {{'result': {{'value': {{'parts': ref_parts, 'look': act_look}}}}}}
            else: res = {{'result': {{'value': {{'parts': ref_parts, 'look': ref_look}}}}}}
        elif method == 'Browser.close':
            w.write((json.dumps({{'id': mid, 'result': {{}}}}) + '\x00').encode())
            sys.exit(0)
        else: res = {{}}
        w.write((json.dumps({{'id': mid, 'result': res}}) + '\x00').encode())
"#
        ),
    );
    let look_report = run_screen_compare(
        "http://127.0.0.1:8080/",
        "screen.ui.svg",
        true,
        tmp.path(),
        &env_look,
    )
    .expect("look run succeeded");
    assert!(look_report.passed, "rows={:?}", look_report.rows);
    assert!(look_report.look);
    assert_eq!(look_report.exit_code, 0);
    assert!(look_report.rows.iter().any(|r| r.kind == "look"));
}

#[test]
fn validate_svg_drawing_allows_local_use_and_data_image_and_rejects_external_or_svg_data() {
    let valid_use = r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 240 120"><defs><symbol id="icon-ok"><path d="M0 0 L10 10"/></symbol></defs><use href="#icon-ok" x="10" y="10" width="24" height="24"/></svg>"##;
    let vp = validate_svg_drawing(valid_use).expect("local <use href=\"#icon-ok\"> must pass");
    assert_eq!(vp.width, 240.0);
    assert_eq!(vp.height, 120.0);

    let valid_xlink_use = r##"<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 240 120"><defs><symbol id="icon-ok"><path d="M0 0 L10 10"/></symbol></defs><use xlink:href="#icon-ok" x="10" y="10"/></svg>"##;
    assert!(
        validate_svg_drawing(valid_xlink_use).is_ok(),
        "local <use xlink:href=\"#icon-ok\"> must pass"
    );

    for ok_image in [
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><image href="data:image/png;base64,iVBORw0KGgo=" width="24" height="24"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><image href="data:image/jpeg;base64,/9j/4AAQ" width="24" height="24"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><image href="data:image/webp;base64,UklGRh4=" width="24" height="24"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 120 120"><image xlink:href="data:image/png;base64,iVBORw0KGgo=" width="24" height="24"/></svg>"#,
    ] {
        assert!(
            validate_svg_drawing(ok_image).is_ok(),
            "safe inline raster <image> must pass: {ok_image}"
        );
    }

    for bad_svg in [
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><use href="https://evil.example/a.svg#x"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 120 120"><use xlink:href="https://evil.example/a.svg#x"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><use href="other.svg#x"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><use href="javascript:alert(1)"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><use href="data:image/png;base64,iVBORw0KGgo="/></svg>"#,
        r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><use href="#"/></svg>"##,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><image href="https://evil.example/a.png"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 120 120"><image xlink:href="https://evil.example/a.png"/></svg>"#,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><image href="data:image/svg+xml;base64,PHN2Zz4="/></svg>"#,
        r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><image href="#icon-ok"/></svg>"##,
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><image src="data:image/png;base64,iVBORw0KGgo="/></svg>"#,
    ] {
        let err = validate_svg_drawing(bad_svg)
            .expect_err(&format!("unsafe SVG must be rejected: {bad_svg}"));
        assert_eq!(err.exit_code, 2, "expected usage exit 2 for {bad_svg}");
    }
}

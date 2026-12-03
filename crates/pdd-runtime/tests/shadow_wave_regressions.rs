use pdd_runtime::check::outcome::selected_compatibility_for_test;
use serde_json::json;

#[test]
fn selected_compatibility_recognizes_supported_state_as_matched() {
    let answer = json!({
        "result": {
            "capabilities": [
                {
                    "path": "tests/demo.json",
                    "report": {
                        "verdict": "supported",
                        "complete": true
                    }
                }
            ]
        }
    });
    let compat = selected_compatibility_for_test(&answer, "tests/demo.json");
    assert!(compat.get("reported").unwrap().is_object());
    assert_eq!(
        compat.get("state").and_then(|v| v.as_str()),
        Some("supported")
    );
    assert_eq!(
        compat.get("association").and_then(|v| v.as_str()),
        Some("matched")
    );
    assert!(compat.get("issue").unwrap().is_null());
}

#[test]
fn selected_compatibility_attaches_client_advice_to_operations_and_row() {
    use pdd_runtime::check::outcome::{client_advice_for_test, selected_compatibility_for_test};
    let answer = json!({
        "state": "passed",
        "result": {
            "capabilities": [
                {
                    "path": "tests/demo.json",
                    "report": {
                        "verdict": "supported",
                        "complete": true,
                        "operations": [
                            {"operation": "op1", "verdict": "supported", "reason_code": "supported"}
                        ]
                    }
                }
            ]
        }
    });
    let compat = selected_compatibility_for_test(&answer, "tests/demo.json");
    let op_adv = &compat["reported"]["operations"][0]["client_advice"];
    assert_eq!(op_adv["owner"], "application author");
    let row_adv = client_advice_for_test(&answer, "tests/demo.json");
    assert_eq!(row_adv["owner"], "application author");
}

#[test]
fn wire_123_splits_clause_table_part_only_above_60kb_and_exposes_large_post_threshold() {
    use pdd_runtime::client::archive::{
        build_multipart_request, INLINE_REQUEST_CLAUSE_SPLIT_BYTES,
    };
    use pdd_runtime::client::LARGE_POST_BYTES;

    assert_eq!(INLINE_REQUEST_CLAUSE_SPLIT_BYTES, 60_000);
    assert_eq!(LARGE_POST_BYTES, 256 * 1024);

    // Small payload stays inline inside request.json
    let small_req = json!({
        "requestId": "req-small",
        "clause_table": [{"id": "c1", "text": "short clause"}]
    });
    let (_ct_small, body_small) = build_multipart_request(&small_req, b"tar-bytes");
    let small_str = String::from_utf8_lossy(&body_small);
    assert!(!small_str.contains("name=\"clause_table\""));
    assert!(small_str.contains("\"clause_table\""));

    // Large payload (> 60_000 bytes) splits clause_table into its own multipart part
    let big_clauses: Vec<_> = (0..700)
        .map(|i| {
            json!({
                "id": format!("cl-sha256-{i:016x}"),
                "path": "prompts/large.prompt.md",
                "line": i + 1,
                "text": "This clause text is padded so the serialized request body exceeds 60000 bytes."
            })
        })
        .collect();
    let large_req = json!({
        "requestId": "req-large",
        "clause_table": big_clauses,
    });
    let (_ct_large, body_large) = build_multipart_request(&large_req, b"tar-bytes");
    let large_str = String::from_utf8_lossy(&body_large);
    assert!(large_str.contains("name=\"clause_table\"; filename=\"clause_table.json\""));
    let req_part = large_str
        .split("name=\"clause_table\"")
        .next()
        .expect("request part");
    assert!(
        !req_part.contains("\"clause_table\""),
        "request.json must omit clause_table when split"
    );
    assert!(req_part.contains("\"req-large\""));
}

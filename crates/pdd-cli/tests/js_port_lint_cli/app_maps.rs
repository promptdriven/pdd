use super::{has_finding, price_repo, scenario};
use serde_json::{json, Value};

#[test]
fn full_v1_app_maps_in_workspace_and_scoped_lint() {
    let s = price_repo();
    let story = "user_stories/price.md";
    let test = "tests/price.json";
    let mut doc = scenario(
        story,
        "prompts/price.prompt.md",
        "price",
        "Passing 2 items prints 200 cents and exits with code 0.",
    );
    s.write(
        "maps/shop.json",
        r#"{"screens":[{"prompt_path":"prompts/price.prompt.md"}]}"#,
    );
    let check = |doc: &Value, expected: Option<&str>| {
        s.write_json(test, doc);
        for args in [
            &["lint", "--json"][..],
            &["lint", "--json", story],
            &["lint", "--json", test],
        ] {
            let out = s.run(args);
            assert_eq!(out.code, i32::from(expected.is_some()), "{args:?}: {out:?}");
            if let Some(code) = expected {
                assert!(has_finding(&out.json(), code, test), "{args:?}: {out:?}");
            }
        }
    };
    check(&doc, None);
    doc["app_maps"] = json!(["maps/shop.json"]);
    check(&doc, None);
    doc["app_maps"] = json!([]);
    check(&doc, None);
    for bad in [
        json!(null),
        json!("maps/shop.json"),
        json!([1]),
        json!(["maps/shop.json", "maps/shop.json"]),
        json!(["missing.json", "../escape"]),
        json!([""]),
        json!(["./x"]),
        json!(["x//y"]),
        json!(["/x"]),
        json!(["C:x"]),
        json!(["a\\b"]),
        json!(["a\nb"]),
    ] {
        doc["app_maps"] = bad;
        check(&doc, Some("invalid-app-maps"));
    }
    doc["app_maps"] = json!(["maps/shop.json", "missing.json"]);
    check(&doc, Some("source-unavailable"));
    doc["app_maps"] = json!(["maps/shop.json"]);
    doc["unexpected"] = json!(true);
    check(&doc, Some("invalid-document"));
    check(
        &json!({"entry_path":"prompts/price.prompt.md","app_maps":[],"steps":[{"id":"s","op":"price","input":{},"checks":{"price":[["result","/ok","=",true]]}}]}),
        Some("invalid-document"),
    );
}

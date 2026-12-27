// Prompt: prompts/cli/code-space-jit-router.prompt.md

use pdd_core::code_jit::State;
use pdd_runtime::code_jit::*;
use serde_json::{json, Value};
use std::collections::HashMap;

#[test]
fn approved_routing_and_world_scenarios() {
    let mut checks = 0;
    for raw in [
        include_str!("../../../test/runtime/code-space-jit-routing.json"),
        include_str!("../../../test/runtime/code-space-jit-routing.guards.json"),
        include_str!("../../../test/runtime/code-space-jit-routing.mixed.json"),
        include_str!("../../../test/runtime/code-space-jit-routing.builds.json"),
    ] {
        let scenario: Value = serde_json::from_str(raw).unwrap();
        let mut prior = HashMap::<String, Value>::new();
        for step in scenario["steps"].as_array().unwrap() {
            let mut input = step["input"].clone();
            for v in input.as_object_mut().unwrap().values_mut() {
                if let Some(reference) = v["$step"].as_str() {
                    let (id, path) = reference.split_once('#').unwrap();
                    *v = prior[id].pointer(path).unwrap().clone();
                }
            }
            let result = match step["op"].as_str().unwrap() {
                "route_session_turn" => {
                    let state = if input["state"] == "unknown" {
                        State::MissingOrUnknown
                    } else {
                        serde_json::from_value(input["state"].clone()).unwrap()
                    };
                    json!(route_session_turn(
                        state,
                        &serde_json::from_value(input).unwrap()
                    ))
                }
                "advance_session_turn" => {
                    json!(advance_session_turn(serde_json::from_value(input).unwrap()))
                }
                "plan_build" => {
                    let mut req: BuildRequest = serde_json::from_value(input.clone()).unwrap();
                    if input["state"] == "unknown" {
                        req.state = State::MissingOrUnknown;
                    }
                    json!(plan_build(&req))
                }
                "summarize_session_accounting" => json!(summarize_session_accounting(
                    input["local_turns"].as_u64().unwrap(),
                    input["hosted_turns"].as_u64().unwrap(),
                    input["hosted_ai_calls"].as_u64()
                )),
                op => panic!("{op}"),
            };
            for group in step["checks"].as_object().unwrap().values() {
                for check in group.as_array().unwrap() {
                    assert_eq!(check[0], "result");
                    assert_eq!(check[2], "=");
                    assert_eq!(
                        result.pointer(check[1].as_str().unwrap()),
                        Some(&check[3]),
                        "{} {check}",
                        step["id"]
                    );
                    checks += 1;
                }
            }
            prior.insert(step["id"].as_str().unwrap().into(), result);
        }
    }
    assert!(checks > 100);
}

#[test]
fn only_a_known_return_at_the_pinned_revision_can_commit() {
    for actual in 0..8 {
        for expected in 0..8 {
            for effect in [false, true] {
                for outcome in ["unknown", "domain_error", "returned"] {
                    let step = json!({"world":{"n":1},"next_world":{"n":2},"world_revision":actual,"expected_world_revision":expected,"side_effect_started":effect,"outcome":outcome});
                    let a = advance_session_turn(serde_json::from_value(step).unwrap());
                    let commit = actual == expected && outcome == "returned";
                    assert_eq!(a.world_revision, actual + u64::from(commit));
                    assert_eq!(a.world["n"], if commit { 2 } else { 1 });
                    assert!(!a.retry_allowed && !a.fallback_allowed);
                    assert_eq!(a.accepted, actual == expected && outcome != "unknown");
                    if effect && outcome == "unknown" {
                        assert_eq!(a.error_code, Some("uncertain-effect"))
                    }
                }
            }
        }
    }
}

#[test]
fn browser_open_policy_respects_flags_env_and_headless_linux() {
    use std::collections::BTreeMap;
    let with_display = BTreeMap::from([("DISPLAY".to_string(), ":0".to_string())]);
    assert!(should_open_browser(false, Some(&with_display)));
    assert!(!should_open_browser(true, Some(&with_display)));

    let no_browser = BTreeMap::from([
        ("DISPLAY".to_string(), ":0".to_string()),
        ("PDD_NO_BROWSER".to_string(), "1".to_string()),
    ]);
    assert!(!should_open_browser(false, Some(&no_browser)));

    #[cfg(all(unix, not(target_os = "macos")))]
    {
        let headless = BTreeMap::new();
        assert!(!should_open_browser(false, Some(&headless)));
        let wayland = BTreeMap::from([("WAYLAND_DISPLAY".to_string(), "wayland-0".to_string())]);
        assert!(should_open_browser(false, Some(&wayland)));
    }
}
